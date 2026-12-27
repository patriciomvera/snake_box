import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s31937 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 774704901707366428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8412634141893413404744) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497435301) (lf 8781559983183671934988) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1400971) (lf 196619) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8412724189696705167388) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9150621005030519259220) (lf 16040845519) (lf 16040845519)) (node (lf 15906480301) (lf 972878685319921696) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 1053954472319729740) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 6125012661583527231496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200232120) (lf 8191327237512327004198) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 4228112411) (lf 1053936877918584856) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1035933474257109050) (lf 6644359235) (lf 6644359235)) (node (lf 1810637) (lf 7305793433487435923464) (lf 1810637) (lf 1810637)) (lf 3408169))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 8264961085922410414108) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 123158724870216) (lf 119310502109321) (lf 119310502109321)) (node (lf 127008828350631) (lf 828755799991205910) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 864785690750566444) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 9150612004428334268512) (lf 5839167571) (lf 5839167571)) (node (lf 1958065) (lf 7010510435711887654948) (lf 1958065) (lf 1958065))) (node (node (lf 118209782210711) (lf 1035945571368353878) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178115550791936065562) (lf 7527136373262611120182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 855785096081817648) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 900825483422728216) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1026938369496236090) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 5682272791614206427148) (lf 123710025162911) (lf 123710025162911)) (lf 3359035))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 129204361732267) (lf 7527136358968959959068) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249124504285601153092) (lf 9150539935839179931724) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500738633) (lf 6493992588950267789338) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 8486367059599694495788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262711230532) (lf 74774643277832) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1859795) (lf 101166076461092) (lf 1859795) (lf 1859795))) (node (node (lf 32437539397651) (lf 1053968765970890854) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732417495893667069982) (lf 8486421108292781178934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136903762043081) (lf 7969741112153366380552) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 972886383511928902) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454609) (lf 13422362648) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 8412616123096857378880) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 7969732107153134878732) (lf 15101305049) (lf 15101305049)) (lf 3195205))) (node (node (node (lf 1677795333) (lf 94567328481304) (lf 1677795333) (lf 1677795333)) (node (lf 90673421238059478307651596) (lf 7822338307344378200092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 126457528238156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 828752502127362080) (lf 1941613) (lf 1941613))) (node (node (lf 1187981) (lf 963880280480464968) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 112161729380396) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 7231754255613330292744) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 8781442903887011250214) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020038606860) (lf 954848888546885656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 141300197744825) (lf 9150593966940080570422) (lf 141300197744825) (lf 141300197744825)) (node (lf 14161633435) (lf 792708308187611144) (lf 14161633435) (lf 14161633435)) (node (lf 3490073) (lf 891820485338775620) (lf 3490073) (lf 3490073))) (node (node (lf 12013854883) (lf 1035945568885194776) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 116561118134336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 7305703363693911605260) (lf 15369789603) (lf 15369789603)) (lf 3539277)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 7822194192156302082076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 112163608428616) (lf 57730333745221) (lf 57730333745221)) (node (lf 1062975421309026468) (lf 8191048005539336503318) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 42333143965709) (lf 1116978478555529244) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243499) (lf 125354795368476) (lf 4228243499) (lf 4228243499)) (node (lf 1843407) (lf 136353669906516) (lf 1843407) (lf 1843407)) (node (lf 13503516619794991923246) (lf 855771897110446112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286277) (lf 963886877550231636) (lf 1286277) (lf 1286277)) (node (lf 9076653869361651826838) (lf 126455380754476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8191047997842755108872) (lf 1777753) (lf 1777753)) (node (lf 1007709) (lf 7010555475006696325162) (lf 1007709) (lf 1007709))) (node (node (lf 6375858207) (lf 954863182198259736) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1008916274136809530) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 882780300735184904) (lf 15101304989) (lf 15101304989)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 7046832165) (lf 864776894657544220) (lf 7046832165) (lf 7046832165)) (node (lf 12175202411205714526218) (lf 125357748158536) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846534) (lf 972878684648833046) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253963) (lf 918834388602028086) (lf 253963) (lf 253963)) (node (lf 3288719405) (lf 963864884029112364) (lf 3288719405) (lf 3288719405)) (node (lf 14295916739) (lf 9150639026026098540640) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 747687705076613156) (lf 1007735) (lf 1007735))) (node (node (lf 963870386419851398) (lf 14362001419) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 8412580088802280210486) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865689) (lf 7231862342004387381256) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 855780693203468336) (lf 3195139) (lf 3195139))) (node (node (lf 35736342700049) (lf 1008911876090232856) (lf 35736342700049) (lf 35736342700049)) (node (lf 112713432342723) (lf 15033172026) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018337) (lf 675616916899020812) (lf 53332690018337) (lf 53332690018337)) (lf 3522875))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438154) (lf 8412580074508629049372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738507) (lf 117661435084876) (lf 14832738507) (lf 14832738507)) (node (lf 1925227) (lf 8781397861293667696666) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 475147) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 7822320301741961707564) (lf 1499315) (lf 1499315)) (node (lf 14295916741) (lf 747674511809495052) (lf 14295916741) (lf 14295916741)) (node (lf 991349) (lf 972867686445547556) (lf 991349) (lf 991349))) (node (node (lf 10404224882845061103626) (lf 15436177510) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565935550638) (lf 8265096208204882935862) (lf 105565935550638) (lf 105565935550638)) (node (lf 136904298930377) (lf 6494019600652427411464) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 111063023288394) (lf 3162383) (lf 3162383))) (node (node (lf 8265006124671624773776) (lf 1026932871938015256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7822338331541218279556) (lf 109964048269376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101272225) (lf 7010510422517748121612) (lf 15101272225) (lf 15101272225)) (lf 3260743))) (node (node (node (lf 79174032212100) (lf 109960491499544) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 8633995046589074866204) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 828753601639006240) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 1035937874786959432) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 9150539918246993887276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215052822) (lf 630578721601978376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117028512710705334) (lf 909828290939273254) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572230797) (lf 1035913683047514136) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695649) (lf 125356540198966) (lf 141300197695649) (lf 141300197695649)) (node (lf 120960373571738) (lf 891813890416492552) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277083) (lf 1071964470836527172) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1026943867054456856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8412724209487914467392) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 909828289194442764) (lf 15772442819) (lf 15772442819)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 8486276978811053899804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098123534404) (lf 9150539933640156676168) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61029942616103) (lf 6125057705276382412822) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 94567328596012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 819749694074175532) (lf 11879702699) (lf 11879702699)) (node (lf 1843405) (lf 9150611998930776129622) (lf 1843405) (lf 1843405)) (node (lf 16040943823) (lf 7969885240535582031904) (lf 16040943823) (lf 16040943823))) (node (node (lf 30238247673875) (lf 1035944471588290644) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184567) (lf 864791188308705334) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 828750301493461000) (lf 48934106603545) (lf 48934106603545)) (node (lf 761917) (lf 792726999885283370) (lf 761917) (lf 761917))) (node (node (lf 14966595743) (lf 12214255640) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1053954470104891450) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 1333122666856742920) (lf 963856087936090140) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 129206375243971) (lf 9150639012831959007304) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108016365720617126) (lf 8191210135125922136086) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187979) (lf 963870384875814966) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 1116987273641410604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 126459138850916) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 7969759141945038684196) (lf 1007699) (lf 1007699))) (node (node (lf 48929945346057) (lf 1035951068926492768) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426767385) (lf 738665112659066888) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 972874283515314224) (lf 3547567) (lf 3547567))) (node (node (lf 87046200935750735069642768) (lf 12885426200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 1117019159478976570) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401323098144) (lf 6272586616372495335436) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3375425))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288167125515646877738) (lf 8781442897289941483546) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 101166210834470) (lf 14832804037) (lf 14832804037)) (node (lf 8121147495) (lf 7305676356389798494246) (lf 8121147495) (lf 8121147495))) (node (node (lf 711654513434574986) (lf 16644104312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015575691422) (lf 116560447045686) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117012018962530504) (lf 7453250292487068925960) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293455) (lf 130854232637544) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 963886874261880856) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 8412634137495366893632) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 6494019602851450667020) (lf 6913040483) (lf 6913040483)) (lf 3490121))) (node (node (node (lf 109960827576454) (lf 123154362794008) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739076749) (lf 8412670146501176623132) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 117661971955796) (lf 1695943) (lf 1695943)) (node (lf 15906726117) (lf 6494019613846566944800) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570224147) (lf 13422878792) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 9150548925446248644652) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 7010438362724686807048) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14832345229) (lf 864785690750451736) (lf 14832345229) (lf 14832345229)) (node (lf 1153027620231053472) (lf 128655075131446) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510321741) (lf 101164197412872) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 8781650087062056714310) (lf 3490077) (lf 3490077))) (node (node (lf 6778298373) (lf 15033171992) (lf 6778298373) (lf 6778298373)) (node (lf 7896134315035445444742) (lf 123158187999296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162520133) (lf 7305766414088694906892) (lf 59930162520133) (lf 59930162520133)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7084369465202851627036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270279) (lf 9150548940839411433544) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 828753600967917590) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 1646737) (lf 9150639020528540401750) (lf 1646737) (lf 1646737)) (node (lf 1958125) (lf 999887085186564128) (lf 1958125) (lf 1958125))) (node (node (lf 84023517438318590189256710) (lf 14227767307) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115739) (lf 1026920777309962294) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882121) (lf 7969714090555602108424) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 855777394668585002) (lf 1941725) (lf 1941725))) (node (node (lf 12819095703) (lf 123151745237016) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 1053958868151468090) (lf 55530236715075) (lf 55530236715075)) (node (lf 1576312102153994270) (lf 8191327221019652587528) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 1053928081825677340) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 8265096220299510841420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274597) (lf 891795196571336726) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 7822284272944942678060) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 9150639029324633423974) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 7969786163542802956324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330573015638421454856) (lf 1035953267949748324) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738356211743) (lf 7822338321638029361206) (lf 35738356211743) (lf 35738356211743)) (node (lf 119311441764553) (lf 828753600028393480) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 972881985465417790) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 1008916274136809496) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490649) (lf 7969687071156861091852) (lf 141302345490649) (lf 141302345490649)) (lf 3506497))) (node (node (node (lf 1237127) (lf 126452897726475) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738445) (lf 9150611993433217990732) (lf 14832738445) (lf 14832738445)) (node (lf 1071986469458690250) (lf 7453340374375221149722) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288604689) (lf 12885426187) (lf 3288604689) (lf 3288604689)) (node (lf 1515685) (lf 8412634126500250615852) (lf 1515685) (lf 1515685)) (node (lf 52232775720983) (lf 6051162634893771505672) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 7010555472807673069606) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521677) (lf 819740897712504856) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047702560) (lf 9150548930943806783542) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832787659) (lf 7010555456314998652936) (lf 14832787659) (lf 14832787659)) (node (lf 3227927) (lf 891817186803892286) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 1117009263874179096) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 7896161332227578953792) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181492323) (lf 7969759128750899150860) (lf 7181492323) (lf 7181492323)) (lf 3293515))) (node (node (node (lf 352267) (lf 126453166161944) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 8265105201110486532124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 1941709) (lf 855785095008075808) (lf 1941709) (lf 1941709))) (node (node (lf 1466515) (lf 963882479503720524) (lf 1466515) (lf 1466515)) (node (lf 135802102669463) (lf 8634085127377715462188) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 7969669054559328321544) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477912) (lf 882796793409601574) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 2214846487) (lf 963864884028997656) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 954868679756480570) (lf 5033730115) (lf 5033730115)) (node (lf 6241755165) (lf 7453340364479616499720) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 1071978764487688286) (lf 3244321) (lf 3244321))) (node (node (lf 11611185285) (lf 15435874328) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 128655746220096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 7453376395475658784780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342681))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8486421118188385828936) (lf 57730333745223) (lf 57730333745223)) (node (lf 129757741859012) (lf 972854492306014220) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1663115) (lf 819740903148535836) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 8486511165991677591580) (lf 4228259887) (lf 4228259887)) (node (lf 13893214409) (lf 126458065109076) (lf 13893214409) (lf 13893214409)) (node (lf 1957999) (lf 999900283084193824) (lf 1957999) (lf 1957999))) (node (node (lf 1286291) (lf 1117004867103031372) (lf 1286291) (lf 1286291)) (node (lf 9076653869361651925158) (lf 125355869110316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 7010456377123196321800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007723) (lf 972868785957175334) (lf 1007723) (lf 1007723))) (node (node (lf 6375596059) (lf 1116987273641295896) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 1810589) (lf 7453367386077380771848) (lf 1810589) (lf 1810589)) (lf 3457321))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 7046832167) (lf 8412535038512355262492) (lf 7046832167) (lf 7046832167)) (node (lf 14564270217) (lf 8486529204579442917448) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941383) (lf 792716004769005590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980976582794) (lf 100064886734902) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 900814488306401324) (lf 16040583343) (lf 16040583343)) (node (lf 12470386349580669698066) (lf 125359358771296) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 1941681) (lf 7305658340891777351716) (lf 1941681) (lf 1941681))) (node (node (lf 819742003734659206) (lf 1117010364392734806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575931) (lf 7822284278442500816950) (lf 4362575931) (lf 4362575931)) (node (lf 53332287332377) (lf 6493992579054663139336) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105569) (lf 972878686393663536) (lf 2105569) (lf 2105569))) (node (node (lf 35736342732825) (lf 918839882200645656) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 1117010363385823290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 6051207673089068548108) (lf 14967038111) (lf 14967038111)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 7822284264148849655836) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939107644646129676) (lf 116561923440716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121032805) (lf 8781388854094412939290) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433735) (lf 12214255627) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 9150449846254446313516) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 74775045931016) (lf 14564368595) (lf 14564368595)) (node (lf 1859763) (lf 7231979450987862016036) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 1117019160485757030) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 9150503894947532996662) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622493385) (lf 8191102041038283653128) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 999907981276201030) (lf 3244301) (lf 3244301))) (node (node (lf 864779649745649808) (lf 954875276826345496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 8486403099391829803072) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 738667311682322444) (lf 123709890961569) (lf 123709890961569)) (lf 3162439))) (node (node (node (lf 1677860873) (lf 105562176487448) (lf 1677860873) (lf 1677860873)) (node (lf 90673421238057828838834188) (lf 8265060165114212745244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 9150639015030982262860) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 7969732118148251156512) (lf 7315742821) (lf 7315742821))) (node (node (lf 10805715081) (lf 1008916276754251848) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 7896161321232462676012) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 7305541231908302716936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 855785095410728998) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020239958028) (lf 963856087935844376) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 106115691323553) (lf 123157516910646) (lf 106115691323553) (lf 106115691323553)) (node (lf 122060556353738) (lf 8781442887394336833544) (lf 122060556353738) (lf 122060556353738)) (node (lf 3522841) (lf 8191327254005001420868) (lf 3522841) (lf 3522841))) (node (node (lf 15235080355) (lf 1053959967663112216) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 7453277316283856453644) (lf 15772475619) (lf 15772475619)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 7895981168451274506268) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166948361) (lf 7896161336625625464904) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757741613220) (lf 828750302432985110) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 42333143932933) (lf 1116978478823964700) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243495) (lf 126454307012636) (lf 4228243495) (lf 4228243495)) (node (lf 15101173961) (lf 8412724221582542372950) (lf 15101173961) (lf 15101173961)) (node (lf 1648378493627121710) (lf 7305793446681575456800) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1745053) (lf 1008922874092453972) (lf 1745053) (lf 1745053)) (node (lf 9076653868811560468630) (lf 9150638997438796218412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 6051252706886319079432) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007677) (lf 7305703380186586021930) (lf 1007677) (lf 1007677))) (node (node (lf 10805829787) (lf 963870381587218456) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 13422362682) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 8781532959386884407304) (lf 14832804045) (lf 14832804045)) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 900805692213379100) (lf 7046733833) (lf 7046733833)) (node (lf 99740291179273090748661770) (lf 8634112164368642523208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720846502) (lf 999900282413105174) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647179) (lf 918834388870463542) (lf 647179) (lf 647179)) (node (lf 4362477613) (lf 1026915279751823404) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 128657893703776) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 8781397866791225835556) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 14362435670) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 8486367065097252634678) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769417) (lf 7453223270889304653832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 882802290967740464) (lf 3326211) (lf 3326211))) (node (node (lf 53328528744465) (lf 1026926274868150296) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111478853827) (lf 1053967664244621370) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457348696) (lf 8781325796003048243212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 8486367050803601473564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980237) (lf 8412724216084984234060) (lf 13758980237) (lf 13758980237)) (node (lf 59930564976683) (lf 828755800259641370) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 1138746) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 8412616112101741101100) (lf 1466531) (lf 1466531)) (node (lf 121510599237829) (lf 747674512212148236) (lf 121510599237829) (lf 121510599237829)) (node (lf 958565) (lf 1071946878650482724) (lf 958565) (lf 958565))) (node (node (lf 10671595675) (lf 1117021359777448042) (lf 10671595675) (lf 10671595675)) (node (lf 105565935550622) (lf 8412670160794827784246) (lf 105565935550622) (lf 105565935550622)) (node (lf 9150593986187843240136) (lf 828755799051681800) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3211535) (lf 999917876880851032) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079184) (lf 1053954470104891416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 7822338327135587500096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821409) (lf 7453232280287582666764) (lf 17248821409) (lf 17248821409)) (lf 3293511))) (node (node (node (lf 900799099506311300) (lf 112159514787864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 9150503880653881835548) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 7969741125347505913888) (lf 7315693613) (lf 7315693613))) (node (node (lf 1319057) (lf 1117002667811340360) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 116559775957036) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 5682272789415183171592) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 972878685722574886) (lf 2039929) (lf 2039929))) (node (node (lf 10805813389) (lf 1053928081825431576) (lf 10805813389) (lf 10805813389)) (node (lf 141300197630113) (lf 9150620988537844842550) (lf 141300197630113) (lf 141300197630113)) (node (lf 122059885199514) (lf 909828288926007304) (lf 122059885199514) (lf 122059885199514)) (node (lf 3375389) (lf 8191327255104513048646) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 8486511185782886891584) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 972878683977744396) (lf 15772442787) (lf 15772442787)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532535098123517960) (lf 116561655005256) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 57731273252903) (lf 6272631657866327261206) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 900814492534374444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 7084369473998944649260) (lf 11879702695) (lf 11879702695)) (node (lf 1679505) (lf 125358687682646) (lf 1679505) (lf 1679505)) (node (lf 16040943791) (lf 891800694129475616) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650343447) (lf 1117009264881107028) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688377) (lf 918834384642457654) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 7010483398720960593928) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020074998952721350716) (lf 972878685991010346) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10671579287) (lf 105557411708952) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1117004865827602490) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 891787499989942280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3539315) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667527831560) (lf 1008892084880883740) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15772262603) (lf 128656283091016) (lf 15772262603) (lf 15772262603)) (node (lf 9076870067985174806694) (lf 7305793441184017317910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 11543199788) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 9150639028225121796196) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 765702103586127908) (lf 811091) (lf 811091))) (node (node (lf 48930482233353) (lf 1117015862219309152) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244527) (lf 8486403093894271664182) (lf 35738356244527) (lf 35738356244527)) (node (lf 103971162662587912732344344) (lf 8781388844198808289288) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 1071953475720249392) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919820304) (lf 918844280247222296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 15435874362) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321437) (lf 6493947545257412608012) (lf 15101321437) (lf 15101321437)) (lf 3408193))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738501) (lf 123158993305676) (lf 14832738501) (lf 14832738501)) (node (lf 109412288176132714901618730) (lf 909828290133966874) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 3288473613) (lf 3288473613)) (node (lf 12416606373) (lf 109962706092076) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573217476) (lf 101166479220778) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147479) (lf 765703203097755686) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 16643981323) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570696) (lf 7969759126551875895304) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326223) (lf 7305793463174249873470) (lf 3326223) (lf 3326223))) (node (node (lf 6644097059) (lf 1008922871206674456) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 8486421113790339317824) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (lf 3162443))) (node (node (node (lf 1138699) (lf 123154631229464) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 8486457122796149047324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827023) (lf 8412724220483030745172) (lf 1827023) (lf 1827023)) (node (lf 15906726093) (lf 7969759139746015428640) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570256915) (lf 13422362635) (lf 5570256915) (lf 5570256915)) (node (lf 135802505339063) (lf 117659287601196) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 7231799291609604079624) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988130267224) (lf 7969849215037097885734) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 990879889489084556) (lf 900814488306286616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027619828400288) (lf 136351656640566) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510321693) (lf 1071957875511640072) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 972888577166475338) (lf 3522845) (lf 3522845))) (node (node (lf 11611185315) (lf 1117018059967332376) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 8486529200181396406336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531981545509) (lf 7453340366678639755276) (lf 55531981545509) (lf 55531981545509)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 7527091322972686172188) (lf 3288653861) (lf 3288653861)) (node (lf 13490512009) (lf 117661166649416) (lf 13490512009) (lf 13490512009)) (node (lf 108203214755541699262988326) (lf 7305658333195195957270) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552966797) (lf 1026915282369413164) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 8633895976193365557292) (lf 12819226795) (lf 12819226795)) (node (lf 1843345) (lf 128657222615126) (lf 1843345) (lf 1843345)) (node (lf 16040960177) (lf 6272640672762163413028) (lf 16040960177) (lf 16040960177))) (node (node (lf 84023517546408279848181766) (lf 1008923973335646294) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1116992771199549494) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106505241) (lf 8191075019440519381000) (lf 48934106505241) (lf 48934106505241)) (node (lf 17181802716) (lf 8781541985277836836906) (lf 17181802716) (lf 17181802716))) (node (node (lf 14966579351) (lf 125351036928024) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1117009263874179130) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 972852293282758664) (lf 15101321431) (lf 15101321431)) (lf 3408183))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 1116978477548388380) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 972859989864153110) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 1035927979182309430) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 7896071249239915102252) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 128658296356966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 792723701350400036) (lf 2023651) (lf 2023651))) (node (node (lf 1261056276323049480) (lf 1117018061242564708) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 34638576148527) (lf 7896125297933001785398) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043093) (lf 7010510420318724866056) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260681) (lf 104465953521726) (lf 3260681) (lf 3260681))) (node (node (lf 106113677893777) (lf 1026930672914726936) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025179297) (lf 828750301761896460) (lf 123710025179297) (lf 123710025179297)) (lf 3522881))) (node (node (node (lf 1368199) (lf 136348770959367) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 8486403079600620503068) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 125358016593996) (lf 15906480269) (lf 15906480269)) (node (lf 1071986469458690218) (lf 8191210137324945391642) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9731940489) (lf 918844284206678088) (lf 9731940489) (lf 9731940489)) (node (lf 12349489316) (lf 8486421102795223040044) (lf 12349489316) (lf 12349489316)) (node (lf 48934106488855) (lf 6272523563778688778248) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7305703377987562766374) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799962124) (lf 85765799510040) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1441187618913386528) (lf 117659958689846) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832787611) (lf 7231916385199915925512) (lf 14832787611) (lf 14832787611)) (node (lf 3277079) (lf 972881980096708670) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 14227767320) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 8265096213702441074752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 765688909446594572) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 614411) (lf 128652189450264) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 8412679153700431380508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 1941677) (lf 882806692772347936) (lf 1941677) (lf 1941677))) (node (node (lf 1728659) (lf 1008918476045942860) (lf 1728659) (lf 1728659)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 8191029983444245594120) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200477880) (lf 7969885243834116915238) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4228128799) (lf 1008900880973791256) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 963875879145439290) (lf 5570601027) (lf 5570601027)) (node (lf 12839366271999003951132) (lf 7969849198544423469064) (lf 12839366271999003951132) (lf 12839366271999003951132)) (lf 3277089)) (node (node (lf 15369347237) (lf 15704342552) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 8191246158425383026700) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178845))))) (node (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 3691372583) (lf 7379472334386467536924) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 8633995070778330677320) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757741858980) (lf 8781650055176219508748) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1155085) (lf 900805696441352220) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8634085118581622439964) (lf 7449485359) (lf 7449485359)) (node (lf 1695949) (lf 9150639019429028773972) (lf 1695949) (lf 1695949)) (node (lf 61030076833871) (lf 101165808025632) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295474323) (lf 13690830859) (lf 14295474323) (lf 14295474323)) (node (lf 9076653869361651925142) (lf 8634112148975479734316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 7305604282303086018568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 1071947978162110502) (lf 1007675) (lf 1007675))) (node (node (lf 4228112407) (lf 11543085080) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 12885426234) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 7969876220142187741192) (lf 15101305045) (lf 15101305045)) (lf 3522857))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 8486322014807327686684) (lf 7046750217) (lf 7046750217)) (node (lf 972888033719779464) (lf 8634103157169387765832) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143297191) (lf 855785094336987158) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 864791193073483830) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 918828887084318764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 9150621011627589025888) (lf 14430150867) (lf 14430150867)) (node (lf 2105521) (lf 7453232293481722200100) (lf 2105521) (lf 2105521))) (node (node (lf 963857191810515078) (lf 1117010364661170262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124077) (lf 7896071254737473241142) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 828752500516749320) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105537) (lf 101166881767472) (lf 2105537) (lf 2105537))) (node (node (lf 53328528777241) (lf 954868679756480536) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 14362001466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926440472734) (lf 6124994649384040972300) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 7896071240443822080028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285601103884) (lf 8265105227498765598796) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7047258185) (lf 6494001596149522546714) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695879) (lf 136348770959418) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 105564659515436) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 720652914045222924) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 7969849213937586257956) (lf 1728691) (lf 1728691))) (node (node (lf 10404098780955983101962) (lf 1117019160754192486) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372703) (lf 112162400469046) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930389) (lf 747672311913824264) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 108864000032838) (lf 3260685) (lf 3260685))) (node (node (lf 1008894837821505680) (lf 963882476215304216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182341) (lf 8633977051981774651456) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101304993) (lf 6494001588452941152268) (lf 15101304993) (lf 15101304993)) (lf 3211591))) (node (node (node (lf 4899151881) (lf 105557411430411) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238059478307602444) (lf 8412634117704157593628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 128656551526476) (lf 6375989323) (lf 6375989323)) (node (lf 7315742797) (lf 738678306798600224) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456905) (lf 1008916277022687304) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 7453115184498247565320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 882806693175001126) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805813403) (lf 1008892084880637976) (lf 10805813403) (lf 10805813403)) (node (lf 106115288670369) (lf 8634103147273783115830) (lf 106115288670369) (lf 106115288670369)) (node (lf 122060556353690) (lf 855785093397463048) (lf 122060556353690) (lf 122060556353690)) (node (lf 3162395) (lf 972885278631592004) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 1117010363385823256) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 8412679173491640680512) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007363) (lf 7969786150348663422988) (lf 15504007363) (lf 15504007363)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 8264916049926136627228) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 8265096218100487585864) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8191075027137100775446) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 10469212171) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 128653330300956) (lf 7449468967) (lf 7449468967)) (node (lf 1679561) (lf 9150593984532266614870) (lf 1679561) (lf 1679561)) (node (lf 1648378493358686254) (lf 7969876233336327274528) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1745029) (lf 1026937272333533268) (lf 1745029) (lf 1745029)) (node (lf 12953526455) (lf 128654404042796) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 6125039683181291503624) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 7453277332776530870314) (lf 893021) (lf 893021))) (node (node (lf 10805829783) (lf 1026920777309929496) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 954875276826345530) (lf 14161600707) (lf 14161600707)) (node (lf 14832803997) (lf 7453376393276635529224) (lf 14832803997) (lf 14832803997)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 918820090991296540) (lf 7046832137) (lf 7046832137)) (node (lf 12175328513094792527882) (lf 9150620998433449492552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071983720075411622) (lf 101165136936982) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 954863185621057590) (lf 647199) (lf 647199)) (node (lf 3288702993) (lf 1035922479140782124) (lf 3288702993) (lf 3288702993)) (node (lf 1761491) (lf 136354475212896) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 6494019616045590200356) (lf 974931) (lf 974931))) (node (node (lf 18143619768329) (lf 1026943869671735392) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094009373) (lf 105565330604086) (lf 4094009373) (lf 4094009373)) (node (lf 53332287234073) (lf 7969732104954111623176) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1035933474257109016) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517664) (lf 6051225687487578062860) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 8633941003393546321948) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871749) (lf 8486511192379956658252) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 7010528444612839030810) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 900825483422728203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 8486403088396713525292) (lf 1466515) (lf 1466515)) (node (lf 14832836821) (lf 972865488294707232) (lf 14832836821) (lf 14832836821)) (node (lf 958549) (lf 6494019617145101828134) (lf 958549) (lf 958549))) (node (node (lf 10537361555) (lf 15704342539) (lf 10537361555) (lf 10537361555)) (node (lf 105565935485086) (lf 8486457137089800208438) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008925627905638600) (lf 7010528434717234380808) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244303) (lf 118759604682840) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453062800) (lf 1117004865827602456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670170696942895236) (lf 7896125303430559924288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191840) (lf 8191102043237306908684) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342663))) (node (node (node (lf 900799099506311300) (lf 116557561364504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 112160655638556) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8486466160781729382484) (lf 7449862223) (lf 7449862223)) (node (lf 7315497005) (lf 8191102054232423186464) (lf 7315497005) (lf 7315497005))) (node (node (lf 1450129) (lf 1117002668079775816) (lf 1450129) (lf 1450129)) (node (lf 101717107957911) (lf 8265105209906579554348) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 6272568599774962565128) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 999900283486847014) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832378013) (lf 1116978477548142616) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231119024) (lf 126456051843126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810525) (lf 972878683709308936) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 972886378143219782) (lf 3391773) (lf 3391773))) (node (node (lf 6778298403) (lf 1053965465221333016) (lf 6778298403) (lf 6778298403)) (node (lf 127008023044291) (lf 8634085138372831739968) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 101164465848332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 94568469331996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 8265105225299742343240) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 738672809240461334) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 900814488306286603) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 7527091331768779194412) (lf 12819243183) (lf 12819243183)) (node (lf 1843401) (lf 9150621006130030886998) (lf 1843401) (lf 1843401)) (node (lf 16040911023) (lf 8191327234213792120864) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 1117009265149542484) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 954863182198292534) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 7231844327605877866504) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105581) (lf 101166479114282) (lf 2105581) (lf 2105581))) (node (node (lf 12819095707) (lf 112155286781976) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 13690830906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1576312652513787934) (lf 8781541966586139164680) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1026906483658801180) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 136352864600136) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 882787997316579350) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 7379562415175108132908) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 128658162139236) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 828759099465662500) (lf 811059) (lf 811059))) (node (node (lf 1261056276323049494) (lf 15033491552) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 35738356244511) (lf 8633977046484216512566) (lf 35738356244511) (lf 35738356244511)) (node (lf 103972048137830297584074776) (lf 6272640657369000624136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178761) (lf 882809992917844030) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919787536) (lf 954873077803057176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747322053) (lf 15704342586) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212065) (lf 7305604284502109274124) (lf 123710025212065) (lf 123710025212065)) (lf 3440961))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 8486529206778466173004) (lf 15906480325) (lf 15906480325)) (node (lf 130307900137643) (lf 972878684917268506) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 1116998270033264704) (lf 2214731785) (lf 2214731785)) (node (lf 1515699) (lf 7822338316140471222316) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 5534653800828964536328) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8781415882289246978086) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 8412679167994082541622) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117015867454554312) (lf 8191120055436793167880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162391) (lf 882809987549134910) (lf 3162391) (lf 3162391))) (node (node (lf 87650737709102135901454371) (lf 1026937269984591896) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687899719) (lf 9150503900445091135552) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806339) (lf 7010528436916257636364) (lf 6778806339) (lf 6778806339)) (lf 3195211))) (node (node (node (lf 106507) (lf 125353386082328) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 9150539909450900865052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1958095) (lf 8486511196778003169364) (lf 1958095) (lf 1958095)) (node (lf 15906726061) (lf 828759099197227040) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237139) (lf 954875280248963148) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 7305586267904576503816) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 855775195645329446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 918828887084204056) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 900825483422728250) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 7231979435594699227144) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 999917871512141912) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 15301640216) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 125357211287616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 855760901994168332) (lf 57731139018789) (lf 57731139018789)) (lf 3178841)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 7822239228152575868956) (lf 2617548809) (lf 2617548809)) (node (lf 14564270277) (lf 8486511190180933402696) (lf 14564270277) (lf 14564270277)) (node (lf 131407143526599) (lf 7969741119849947774998) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 1008919579920498832) (lf 136353804124246) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2105583) (lf 6494001601647080685604) (lf 2105583) (lf 2105583))) (node (node (lf 84023517546408279781031942) (lf 1026938371845161046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558541550665770) (lf 12214288438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 720650714149552136) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105593) (lf 909820590197129258) (lf 2105593) (lf 2105593))) (node (node (lf 14966841503) (lf 136347495383064) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 14227767354) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321423) (lf 999873891047030792) (lf 15101321423) (lf 15101321423)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 10469457948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 8486457149184428113996) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032807) (lf 999881587628425238) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 8265006130714777223212) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 136354877866086) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023635) (lf 8781442902787499622436) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 8265060179407863906358) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622509769) (lf 7231871349203642138632) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326217) (lf 891820490707484740) (lf 3326217) (lf 3326217))) (node (node (lf 123705863938193) (lf 1035937872303685656) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853765) (lf 7896107289032050409536) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821471) (lf 7453205258689818394636) (lf 17248821471) (lf 17248821471)) (lf 3547567))) (node (node (node (lf 1630343) (lf 85770966892568) (lf 1630343) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 9150485866255372320796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 8634112166567665778764) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 972862188887408666) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715085) (lf 918844280247222283) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8633995055385167888428) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 6493884492663606050824) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 7969786164642314584102) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164998020239958042) (lf 864776894657298456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115691389105) (lf 8412724203990356328502) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832722075) (lf 7305703361494888349704) (lf 14832722075) (lf 14832722075)) (node (lf 3408153) (lf 7969885260326791331908) (lf 3408153) (lf 3408153))) (node (node (lf 15235063971) (lf 1008923970718318616) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8486457142587358347328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 7010555458514021908492) (lf 15772459235) (lf 15772459235)) (lf 3391821))) (node (node (node (lf 1155211) (lf 136348502523928) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9150548916650155622428) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9150611997831264501844) (lf 14966972615) (lf 14966972615)) (node (lf 15906676941) (lf 891813892027105312) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 1026932874287022156) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 675614717875765256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315055288) (lf 8191246172719034187814) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375612447) (lf 1026915279751708696) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1008911876090232890) (lf 5033746499) (lf 5033746499)) (node (lf 1843421) (lf 8191210127429340741640) (lf 1843421) (lf 1843421)) (lf 3359011)) (node (node (lf 125905692565637) (lf 16643981336) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 7822338331533634011208) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304034852) (lf 8781541968785162420236) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162463))))) (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 6912663591) (lf 7527046286976412385308) (lf 6912663591) (lf 6912663591)) (node (lf 57729259986953) (lf 9150503904843137646664) (lf 57729259986953) (lf 57729259986953)) (node (lf 125909249589412) (lf 7010456384819777716246) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 24740957921293) (lf 963856091224653852) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 123155772080156) (lf 3154468903) (lf 3154468903)) (node (lf 1695945) (lf 128657088397396) (lf 1695945) (lf 1695945)) (node (lf 61030076833839) (lf 1071957877122252832) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1745043) (lf 13691347020) (lf 1745043) (lf 1745043)) (node (lf 9076626847213796245654) (lf 9150620983040286703660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7453178234893030866952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007725) (lf 828759099868315690) (lf 1007725) (lf 1007725))) (node (node (lf 6375596055) (lf 900819985864507416) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 963880277192015930) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 8191237149027105013768) (lf 15101305037) (lf 15101305037)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 100066027552796) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 891813891356016662) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 864791193341919286) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 954857684640153644) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 126458870415456) (lf 1745107) (lf 1745107)) (node (lf 140753462198448) (lf 7969741127546529169444) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 963870385950048390) (lf 14362402902) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 8265006136212335362102) (lf 4094124061) (lf 4094124061)) (node (lf 48933972287513) (lf 7010501413119470108680) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 7969849220534656024624) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293661) (lf 963875879145439256) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115941660810297348) (lf 1053965465221333050) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 9150548943038434689100) (lf 13758980293) (lf 13758980293)) (node (lf 8121032777) (lf 828753601236353050) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433759) (lf 1105978) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 7527172396562072010796) (lf 3959840787) (lf 3959840787)) (node (lf 14832804051) (lf 720652914447876108) (lf 14832804051) (lf 14832804051)) (node (lf 135255098540210) (lf 855774096133701668) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10404224882845128286218) (lf 15435874315) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 864796144030826654) (lf 7896161326730020814902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136903762026697) (lf 8781397851398063046664) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 1071965575314260038) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079196) (lf 1008918473160097816) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821465) (lf 828753600296828940) (lf 17248821465) (lf 17248821465)) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 8486421093999130017820) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 7315742765) (lf 6494001599448057430048) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187977) (lf 1026930675263766600) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578646) (lf 8634031084182186917932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 8190984947447971807240) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 891813892429758502) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361549) (lf 1026906483658555416) (lf 10537361549) (lf 10537361549)) (node (lf 141300197695665) (lf 9150611981338590085174) (lf 141300197695665) (lf 141300197695665)) (node (lf 122060556288154) (lf 882806691161735176) (lf 122060556288154) (lf 122060556288154)) (node (lf 3195163) (lf 999906876395864132) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 14362001432) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 117660629778496) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007331) (lf 792710507210866700) (lf 15504007331) (lf 15504007331)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 8412490002516081475612) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 8486457146985404858440) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616135) (lf 720658410730946582) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 10470121500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 136349911810076) (lf 7449600047) (lf 7449600047)) (node (lf 13758963857) (lf 123159664394326) (lf 13758963857) (lf 13758963857)) (node (lf 16040943847) (lf 882793494874718240) (lf 16040943847) (lf 16040943847))) (node (node (lf 116558702723204) (lf 1026937272601968724) (lf 116558702723204) (lf 116558702723204)) (node (lf 16711622839) (lf 136350985551916) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 6493974564656153624584) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 7969786166841337839658) (lf 892989) (lf 892989))) (node (node (lf 12819112095) (lf 1116992771199516696) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1035940071326974010) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 7969885227341442498568) (lf 14832738461) (lf 14832738461)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 1333122667527847972) (lf 954848888547131420) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13758980291) (lf 126457259802696) (lf 13758980291) (lf 13758980291)) (node (lf 1108012517094375590) (lf 1071957876451164182) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81605370723245044590002182) (lf 954863185889493046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 1053936877918699564) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 9150621013826612281444) (lf 14430134467) (lf 14430134467)) (node (lf 1007715) (lf 7010528450110397169700) (lf 1007715) (lf 1007715))) (node (node (lf 48930482233367) (lf 1035951068658057312) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 66526963769369) (lf 8191093033839028895752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 891809490222497840) (lf 3514795) (lf 3514795))) (node (node (lf 87045020344130017658339344) (lf 1053947873035026456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 15301640250) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315872) (lf 6125012663782550487052) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3350935))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8634085144969901506636) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609002) (lf 765696606027989018) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1140957193) (lf 963875882433953856) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8633977040986658373676) (lf 12282388643) (lf 12282388643)) (node (lf 14564368581) (lf 87969185464352) (lf 14564368581) (lf 14564368581)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 16643981319) (lf 10671579283) (lf 10671579283)) (node (lf 864796144030826654) (lf 9150539923744552026166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454570708) (lf 7305676339897124077576) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 122058139566174) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 13690830872) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 8265060184905422045248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 747674510937079820) (lf 1859683) (lf 1859683)) (lf 3457353))) (node (node (node (lf 109960357789828) (lf 117656804573208) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 9150548947436481200212) (lf 1695947) (lf 1695947)) (node (lf 1941739) (lf 747685506053357600) (lf 1941739) (lf 1941739))) (node (node (lf 1812127763) (lf 13422362631) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 8412679162496524402732) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 828744803935240200) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264583272) (lf 101166210678822) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506840682637) (lf 10469212184) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 9150639002936354357302) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321749) (lf 999900281473581064) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 999907975907491910) (lf 3440925) (lf 3440925))) (node (node (lf 6778363941) (lf 1117015860944044056) (lf 6778363941) (lf 6778363941)) (node (lf 127008023109831) (lf 9150593972437638709312) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 7231979437793722482700) (lf 1876069) (lf 1876069)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 819740897981153308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 8412679177889687191624) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214782563847118798918) (lf 6272640665065582018582) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 900814492802809900) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 7822239236948668891180) (lf 16040468655) (lf 16040468655)) (node (lf 15101141137) (lf 126458199326806) (lf 15101141137) (lf 15101141137)) (node (lf 1076488969238724782) (lf 972865487422292000) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 14228185172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115755) (lf 963870381587251254) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287348761) (lf 7305631303900850290696) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105565) (lf 7231979454286396899370) (lf 2105565) (lf 2105565))) (node (node (lf 14966579355) (lf 116553870163992) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1008922871206674490) (lf 1613893) (lf 1613893)) (node (lf 12913153249393488019486) (lf 8191264170624869285896) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 1035913683047759900) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 7896161338824648720460) (lf 15772246211) (lf 15772246211)) (node (lf 57731273498697) (lf 7969885235038023893014) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 7527136367765052981292) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 136354743648356) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7010555471708161441828) (lf 679987) (lf 679987))) (node (node (lf 1261056275853262856) (lf 15033171979) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356211759) (lf 109963377180726) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622509781) (lf 6494001586253917896712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 891817192172601406) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910173) (lf 963880277192015896) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840344261) (lf 16643981370) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321433) (lf 7453178237092054122508) (lf 15101321433) (lf 15101321433)) (lf 3473729))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 33538124898317) (lf 8265042150715703230492) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758931085) (lf 8634103159368411021388) (lf 13758931085) (lf 13758931085)) (node (lf 131407411765419) (lf 101165405372442) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 12886007872) (lf 3288473609) (lf 3288473609)) (node (lf 1466533) (lf 8265060173910305767468) (lf 1466533) (lf 1466533)) (node (lf 52232775721031) (lf 5682227753418909384712) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 828759099599880230) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521691) (lf 774704900767711256) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047702576) (lf 8486466144289054965814) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967087307) (lf 828759097586614280) (lf 14967087307) (lf 14967087307)) (node (lf 3211543) (lf 7969885257028256448574) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 1035944469373550616) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 112163071557696) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778806307) (lf 7453250294686092181516) (lf 6778806307) (lf 6778806307)) (lf 3260747))) (node (node (node (lf 221195) (lf 126452897726488) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 116558702215196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 9150593983432754987092) (lf 13893198023) (lf 13893198023)) (node (lf 1941733) (lf 792721502327144480) (lf 1941733) (lf 1941733))) (node (node (lf 1269907) (lf 954875280517398604) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 8486511174787770613804) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 7453160220494521352200) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956054201) (lf 7305793449980110340134) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214846491) (lf 954857684640038936) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 918839882200645690) (lf 4765294659) (lf 4765294659)) (node (lf 6241820701) (lf 7305766411889671651336) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 1071975465952804952) (lf 3211553) (lf 3211553))) (node (node (lf 15369281699) (lf 1117019159478976536) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 126456722931776) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 8781505939988143390732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 7896026204447548293148) (lf 7046750245) (lf 7046750245)) (node (lf 13490495625) (lf 9150593976835685220424) (lf 13490495625) (lf 13490495625)) (node (lf 131407143526567) (lf 8191102048734865047574) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 100067101294636) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 17248936113) (lf 828753601907441700) (lf 17248936113) (lf 17248936113))) (node (node (lf 118209782145171) (lf 1035945571099918422) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665754) (lf 7379562420672666271798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 6125057697579801018376) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 972870984980430890) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627843104918) (lf 475160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 1008923970718318650) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162959) (lf 1071931485487693832) (lf 123710025162959) (lf 123710025162959)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 7379562406379015110684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458639373) (lf 8634031101774372962380) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274569) (lf 6272631660065350516762) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8412580083304722071596) (lf 12953460881) (lf 12953460881)) (node (lf 12544308438262509879364) (lf 136355146301546) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 855785095276511268) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 15301959780) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 8412634131997808754742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 972885284000301124) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454621) (lf 1117002666804314136) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 8265042170506912530496) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321377) (lf 7010501415318493364236) (lf 15101321377) (lf 15101321377)) (lf 3178821))) (node (node (node (lf 1122313) (lf 94560952975371) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 109961632350236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 9150621000632472748108) (lf 130305886822541) (lf 130305886822541)) (node (lf 1062978719843958954) (lf 6125057710773940551712) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456909) (lf 954873077803057163) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 9150503889449974857772) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 7010393326728413020168) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130775) (lf 792724800862027814) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 900805692213133336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115691389089) (lf 8486511180285328752694) (lf 106115691389089) (lf 106115691389089)) (node (lf 14966939803) (lf 7969786148149640167432) (lf 14966939803) (lf 14966939803)) (node (lf 3424537) (lf 8191246189211708604484) (lf 3424537) (lf 3424537))) (node (node (lf 11476983971) (lf 1026938369496236056) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 9150539929242110165056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789635) (lf 7231916387398939181068) (lf 15369789635) (lf 15369789635)) (lf 3490125))) (node (node (node (lf 1269899) (lf 1105944) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 117658213859356) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 125358553464916) (lf 16040714439) (lf 16040714439)) (node (lf 15906676909) (lf 909828290536620064) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 1026932874555457612) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8634103141776224976940) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 8781325793804024987656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708208312) (lf 891803992664358950) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2080595991) (lf 1035922479140667416) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 1026926274868150330) (lf 5570617411) (lf 5570617411)) (node (lf 1810645) (lf 855758702970912776) (lf 1810645) (lf 1810645)) (lf 3309863)) (node (node (lf 15369281669) (lf 6715389547731715719196) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 8265060189303468556360) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909316706469) (lf 7969903243938975268876) (lf 125909316706469) (lf 125909316706469)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p31937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae22bdc7fb0af5128e3f184a283ab1df40ea400b8e56002a831c05b20c53fee36f8ffa9f9f02047e740a580fa0292050c07d0141084602d82108873020c21c421980b6086210ac05b0429084e02d8212842f016c10b424d81020932122c0810489091e0408246849302041244f9781023e5a125c08104950fce02e83f282470164091412980b204a2095c059025501c602b8070813f01f404f409d80fa0272051c07d0145049e02c8126824b0164092406d80ae01b20a8c07f02a10fd602e83f487ef01741fb43f180ba0fc285ac6dd1fdd3ee61c58fb89eff016c7bf50b385464132858c67d0e3542be09981b0a15b17a4015479390561e4a855c7271f1542a62a086df0df1417607a805920ba048a853c5c9038d3a9616c8ea4a14b06442dd81c4a14716fc0e343f980ba0fe2850c5a5213f12b42b4509d8cea09da3d6c8010f59426e38b836c8fb71ebc3ed4765908a1d9284cc027079d425e03f8197211940a602b9028a12b0634066509383ae0802848c3e90a053e660408f98a03b0a7434b474f81ba4072057c74f015d410601c805720813ebe01e8faea11f03b423880cca11b03b4845c4730199412e02e904aa1130c6c465508780b240a2842c5bb0a0541fe3e1873491471ef43dd835a8e9702bc3e3874a906b0df483f47d58f8a1f1e42387d48e9b020414880cc8e930af40664003815e1d243a68845106a1cd43e3806700060f6a3a8c2e11145024e01680928d1b02bc3a88801104e1a32819d033011d1d4e3a980aea107133c2aa5081809e04b408c507f8c9a10b2417c749015d1dfe426882f0d711d1e3a3877ea0fb0cc44cf5015809e00c420680668f5720943d54729801602bc80a8728a01f01640c6900e8f1320043c450198102406283dc0f509e301640cd84f102491f363d787cca06740cc0575017863602bc80b8142a0f341941ad5077809e033c04780670e871ce43a1423d863608f2801c05b200541d60ca9073852a0d32838c079047941be3c1883ea0db0ca4155835a8f4721343d1506b85b209e2071c05701c5415e02b9056a0d31e243a3c8010e8d419e06f826d058140de03e80df04da40da832c83b0f69418e1498210a0c31bbc82fc71310722134425478390561e0a82ec0b5018240a2397c72f0fd9400e1499002a0b73f2c2d647b1835a16c23d0c7a110ae1ec241dc83d107541663a880ae8fcf21343f3505781ca40a2399c3570e661e8282ac1bf06e1414e0ca8350a0a318d47ca500981ba4022827c03d00d1413623a80cc80d3015c034504b883601c2071c0e32051412602b803b00d3039c03450478ef21ce641a8738a08b0164807504380b20664178900ea083036c034502580a202bc812811ca07f215c3d0503d81d617240e5503b81920d423a0c8470e8140e62fc900b8d72402c4055037808602723c3c8470f0d40d60df8372a0671d24422873e8e5b1f34057872d0ea540c63a680aea05f02bc1ee874d205b20d43e3502b86fa13841f15029807601a2813c08308de03323acc8350eb140963ac88350e99402603e816b20111d5642287548ed320943b45023882a0f2a810c7c30ee9407e14f8306a03b05ac0e1501b808e3f0a3b3c8470ecd40660ec824c8f8721143e150178ece4056423874aa027063c14a83630699404605a82c0a01f03d4091500d8eaa211439a500b90ae20b240ec84d10394026020809ca00f02dc1a8500580b60a7c801c1d7042101be02b806ea003016c14f81d7042501ae01f806a869714c44c243498696031c1a44fff81920d327fec3b50f3f162c26947318e621e7a7fdc53b0df93fe60f081e30d8d02562c780948e5f1cbc4204ff78ae606942d647b18f620d627fac6d10c761bb27eccfd90f413fce370830f0df93fc6403872f0f720d627f7c71d0df13fb60ed802a8e671ccc3d84feb83b2010c1004fe986b20b9c7f3c7b10f33215c3cc4fe5819616927f1c7e7109a200a7f0c1a706b11bc636486f09fbf160438d4fdd822a0b9a3f4c83d0fd11d8639787609fb7011c1004fd990ae20da7ebc0e905813f563f287f190ae1fc27e8cfd10d8d3f4e15f82b701993f4601280270bd902560dd809502e53f3e14c82469f9b151438f86f89f9720ec41e88049f93180c38c84d29f8f004401383c89f8b02040ec829b048d3f0e02b80e500d13f0605c80c903893efe02e83f30dc60fc27dec7c90eb720943ad4fbb817e031401541dd8e26203c41e884e83b7076c0ee86c69f73017423b83f09f6f12040664fb58d761b042804fb38e421c027d8c6dd0dfd3ebe0718fad80ae01a23fec8450ff9073607a810e838f073405a81c68a0b152438044ff8a0a1af427f4fab8b96171438d4fa98b7a16cc38d45b58322070c0e287270b6a1c6a7d3c50109fe1b8c7d2c47100ba10541c183f280d7015c073841f00d53e8e25784b10d8a3e7c16d4fa18e260d5c425884d0f653e7e0ff81f700553e7636a852f0de13e6e2c7871a9f330a741244f9783be09127cac6c90dde17e47c9c839101b21344064f9184be3e3e3898793105621427c6c6811f17161c38d4f898d921b4c28e86f09f0f1b0435e862f0c520a841084f858d92191c29586f29f071b2436a86f0895712a4255802a9f031c14162833106460c727bfc1df053208627becf7d165e14ac5a94f7d8a2a14645984f7b840e08ba376c6c90dd9) (ReplayFast.packedGroup 6 0x1b1c18284c502da07328e8c2932395473e02280a0a39b07940f386c6a397075c10951c988c60df41f187d5085916ee2dd85a4a38f10e42c09184a38b08b477751c3832a05428e0c18f019946fe07491bd832203328ddc29104ce46e60ec8244a36f009c8d184ab021d46d67c986eea3670ca41ac51b180b246c247ec5d30bf5239e02590c291b7239c46d839f11f9239e1d0839b11cd38063648f830652417a3fcce0107b514d629a87f90e7946c602e84fe828705fc0778142a35f0a5416051ad900e20ca8d5c081053603328d4c29f0421469e22d867b01414696025802aa0e3073c12a9070a34717948d0c6e50d8d467e235860f07b9467623e83f6a33715bc2d58803100a1f9c41d84c1097a0ffc35686ec84df09bc06f80a0a33305b438d5197852a0d428cad0d506e5464e517832b16f146462e885f8a31f128428584bc8f5f1ebc40550398ba240e28c6c5850e35462e2c284d2a3131b848c3c71d0df546162568564a30703dc0a8518189a61b04301517f894e3ff28bec4a709a545ee38e91798cde1c6a8bbc80f103d0f4638e871a878f0f1c00a83d0a2eb03840505173870a0f228b8c6f90d7618128b7c6c30c1145b63f68832a2d71c7c38d516988664452896c6632259459e3f3880d0bee1acc25d51658aea0e84221516383f618128b0c6e70a0d457e3738304a2bb1fec40d8650a2b71b04302860300960e1c1e45159878218228abc7230e3545562ee8658a2a71c9c0df836ea2a316042198562a29f1dc44194fc987763f228a6c5e10055452e3f6914990821bc28a3c7e909794516392871aa287200c40287e7228320ec25e86ad0de144fe1cb85f6a27b17842ef802aa25715cc895513b894e158a3a4c2b50e9144e68328358a26f20ec7c147e18fc21e5413151358ede1dcc41d87130d521bc2899d05f0dd944c62a38feea25f0764123512d80f601e4892512b80ee01d41959129834e057a893c83b0de144962e986509cb71c9c38d40958b1e0254066807d02e538c62c085689c13011404f4e079c0e05fc7184e079c12381c0c38e5a9c1306140c081891c1138c60c181811c61448e3a087c4a1170644075908a9f7b0144270882b1f7a0472890c7550e7d1eb62f18658867f0a0c1aa90590f5a0cfa88fc03108020f74700d07f00cd37e670086151bf1447601c809ea237064c07e8150a2331a0423050c5811e43140d851178326048a88ac4ad0afa166c2b1511381ee062c888c16502a142fe33890bea21f171c38d510d884601c2856c19d0b49188e2f590ac8c3b187431186c6a21717b436351098b1a1c6a883c48b00d944161c7838d0d8d405e804816b008209bc882445980f20a2480b416f88b205bc04f5105a1023eac1b581c6a2073eac0e35101907a0f221b5c36b0e3543fe23883f2a1fb129426950fb88320fda429c26f10a543e61b3871aa1ef0b2416d50f58e4a0dba879c05903320332878c0670e871d0c04850ef8b7e072a876c19b024543ae339865ea1d3003c7d650e78bba180a872c2970581425602c9094813b010404e50e3818e070a870c6a50d461c6a86fc0cb09394376074849d0d463eaa86dc6790e3543662c5871aa1af19ec13c50d5852a067484650d38cf23e6a7dbc19d1f6d434608780f905b5433e2f1865ea19b14e42528ffca1970ddc1ed50c98d220332863c04b079142ce0cc8059216543163a08776a18720f41e650c18aea1c4a7dbc2a31f6d42fe2ee865ea17b19bc32f50bb88e20fc285cc7b306ad42de238849ca11f02dc05a834ca10303840b88459013d41de01483ca8eeb076c10041b38eea06ca815c38307e534ae16c8d2a90af00f47d6485588e20fe2429c45b014121460cc9044909f19cc38d484d83ba17ea35cc7310d71212e0708457014121261c183cc908f03ac0e248458e261eec1ac483d87120e1c36348358e3a1c02418c0eb09390c2609286e706050c0618086bf061108f603c823c905f01ec41a482b88ca40aa414c07520ed209e02e908e904705e4840409380ea024a033c04f00cd194e38186528ca31c0c328464f8e06193a2fdc6cb0bf5050e03b8142847f01e411f414580ee05120a4c07702910f7e02a83de87bb01541ee408f80ea023a215c07b08550f6e02a83da87c701541f143e180aa0f820a3c077028d08260298208823b014408e411980a2046208dc0510235045e0288116885301ec214409180ea0242260c6cd098112fe36684be897b1b3425e442d80f610b2377c6c90ddd0c76382831c86431c14190431f8e0a0c7a379c6c90de512ee36684ba8bfb1b2c2fe45f78d9617da2fcc6cb0bf11e7641e879c8ebf20f43af480f907a203a410c84d10611f7642687dc8f1f21343c7476d909a1db2404c845105d1f4e42288228f7b21143e947bb8f7a1eea3d4c7bd0f511e563de87948f0b1ef43c247738f7a1dca3b1c7bd0ec5201e40488068fe720243f947ed90121fb23efc8090fbd1f4640487d08ee320243b8481b9056208240cc82b10311f3e41587ce902320ac408472b90ae1caa0eac85703a9205e42b881a8f5f215c40b44a38f5e128a412c7af10511fe63d787f89003200441347ff904a1ffa3fbc8250fed1dee412877a8f83211c3e0471390aa1c4a419c8530e2520c64258712905b212438947fb90a21c4a3f1c84f0e251ae641986b88efb20c435c472b905a)) (q (ReplayFast.packedGroup 6 0x1f542144f43835a3452780c0c5003a38f277ec37d08513a562bf871a9c7b19e433784389c3f3f8c2604e0d8cee180a1d2c03100ce0e943e08736923719ac900411385760dca088c11302221ca2188c6e1062247da471c4a109752386370830f248d233e1bb911e914b086c10e8d5e86bf0d7c46788a510df0314060805d00b23dc42d2486790ce21bc48d852d11c121be28b851b11c5219e43888670a2621ba6a1c05d00b2129428148cf818a030436f85a486bf22946a1835f119e016c78082251ee9350e452835f1a86233c02c805b1c7a387a6a1c35f09b62294467805b00ba346e77e82251edd233e02e805900ae366467d84db1b210d7e02c88a500ba13fc7a180571236350c7068d9906be233c43780c10166015c0d681cb1a350d7e02c805719f60c4443788b1025e47ec1af8d1a9c1b22947a18d4300b2017427f8e0d062222c410390b5123d383602c88a500ba13fc48d88cf1d2a21bc06080b300b206b40e58e0c9d2b0164452805d09fe233c48d80c10166072c43781ad02623a526a1c05900ba13fc02d80571e02350c70f813110dd3d0e4528f7900b2017427f805b1e963d0c7158eed09b63fbc36e86e1123e081c4584f79818a030402e80590b4a1b7c7b8c4ad0a0533be6b6812f19dd22e6266871a914b22e445280c50166127474c871d21b13a0e0968e829d3303140598e6d8cf2127245cc8a50a9a1b7c8c388a5018a02cc00c800d0dee1274869810e914b21fc06280c1016615042d288b9114a3de474c48a586260c3c06080c50b4a39b4061834f114a3dc48fdc05900ae33ec1708d7c9ee339b402c92511c7b089471e4e9980b2015c68d92511c1922e638e887f018203142a085a51cda0174926924f11723dc4350869923f60dcc10388a51d3147ee06080b32332071245cc0c1018a169402c88b923f6247a928c0c1016604b418981cb1d3139b606080b300b6016402b8d431c3e04b47768e6d1ef30c4c0e54f719ef23dbc3088f709ef3184c30a8f78a49f1b748c3524d8186030402d805906021b848fb834c9167086c6b048a5916606b4452524b88a61c6a687cd0d0446343a733c225045a399a74cc05b00ae39b468d82251d3149262c1871a9c4f017402c80571c4e35a40968e7ca2df19fc0fd916f05b5491e02d805905920c1a922c05d00b6490e2ed862e9fcf3f9c1ac52418d821b140f4423f86ee0ff41ed4039807208fa91fcfbb07e539de73b82211cdd48f606480b9039536b67fc8210823b05fc077811c904b0e4c363478b82ce460a156c185023908fe06d806c83a301ec32681d1055a08fc3c588250d110ab61568dad0d1148ee89c86f2a4730494185523780b6084c01080cca46b20e440685f6a4671294918c6e70d8d48a6334922890ab2154212522f807601ba916c39f2457174c2fb5229873a19042fb52278e3205cc02080a0a44b10cc23052238bb6180a3efc7df102545ce3028603009645ca910c5dd0482196a90fc6e709f94876340809b04ed486e1d683bf005542660089098a43319ac19481ef0556099290bc0450149433e0418081219d485669c8ee508023b9a909c8150f0a08ba908cecf1dd21934778520f840e3bba906c6dd23ed482e364852b0ae623fa904cf151bda094c79252078106020435d90bca40b15dc7ea484f8b0e1c9c42752038c0a1b0c16d520183de17f28ffc54123b147f61be8728a3f7045471551f9804208428fbc7210df547d605f80bb010601fc35e85a50ad547ce2c885aaa3e346b42d651ef8a7e47628f5d1e71c7e160c8f5477d8efa47b63f684baa3d70da445a51dd8cee1c6a8a0c8070b6144de2b785b0a24f1a3c3534095812a417c450506b80fa020483550e980fa0204480c67f120142462a184d2a0bf01f404082bb23c5384e33d871a9beb1c6413b4095812a232a1b4c07d00fe0da26eec6e3212136fe233868c9b5b200482c492d816243a2487c643127d242e6fa82551d8d23fe89387e291f709541288ddc812b475c1898955012a21aa47bc72522f122d605f80bb010601fc8ee85a50acd22be6df82531d6d22ae2e985f890d7479c71f409580fa01fc04a83698b1206fc0b940958162003c7d680bd004208441928705017e02ec00b807f115621ac2c7809505b20d941af836902161c6c330867d115e23dc45a88fb125922be05e8021042222bc48788fb83de36b247bc56f11f522ae455866d064a1c14364810b11ee23ec43988b50a5244dc3f148fb8d92148441987e30fda450247bc6c910da22bc485905f1f3922ae2ba85710216242a435c3250e0a1b2443588ab11f63e7441d88ff0fc615bc08588f691ff020c04086670cd623fa6d6c0811b5a384c18d8ea11a4e088475b4e139d5e384c1708e9aa3cf020c03f857f23cd47a635684bc9fbb1b6c7ee4fd58942144425e44e58aee1b6c08a851109ca39067ea84bc9c7f007c007810e9b5b01f4040807f1b5a38fc1298e40a3cf129c2b451e58e3205ca8f1c67b04ed47863fd88110bed24060fd827891ff240485f88fea3bf1b5417386f10e631cc442151dd810601fc84f4fe986461b5416283311fd1476e39784bca3b31b7c37e51d7803e02ec0915147a28e1f8a8ead16d0975474e40688210d5e17e2262c29903be084a08bd015201a045a1b5c0e923a2075c83186e50526080416086770bb6180c1b182c906d6) (ReplayFast.packedGroup 6 0x16471c812d10ba1bdc431c8b910dd21764388d810aaa451443181a710b9360600c800d099a043c2c485549abf350c206888900ba08843518f2e9a87017400e888900b63bdc112801d111201747b04943907e1bca444c8890922250a444c889080e100400e83fb00b2350c0968e349a873a64747891392264932444c01d0802101c02e805b1df2088479586a10c5a22247b44943880e100400e886707f60314059805b1df212742e0822121c23caa3afc2371f01132e02e80590d821aec283401d87f6007400689430792132c4338d430ebe1c742aa4d439ee2443a4a1c4cf10cd132e1fd801d001a219c2658453079123d647a8d6908163cf247ac40507fa359a433c867003200344a1858911e9346e36986f099f30064006810e9287219c38c83fb018a02cc24e87171d21244e06080b302da071247ac585021d219e02c88671226101c2028e3b06be244c270859111e9244e1af85912362017402d805912263bec4a18e1a9227219c02e8059122638dc2078e3892270d7c8708591236201744898f2d1287136449349138442219a488cf3104423c0a46dceeb04423c8a433d0e106be16448d883fb11b6219c02d8057121b357c6a082231b35236e1af859100ba016402b88db1b1e33e427088f5a362249a46dc3fb11b63dc48ab48db80ba015c46d85b3880610246c045af8b5e3d742078f608b5f102c2068f6c89df100420384051ec90d7e1fd835f09de16bc4868401080a244447a85b31ec524462d7890d06be13bc3918405080e10041fd871b1ee23d92486c35f09de16bc486872307f601742d989131eda10344888f5c922716bc207840b06be13bc48685b30e460fec02e8f6112233dc438d490d80ba3dac2078f6e91eb007400684d10b0e0f22444c61510ed16be1af84ef0b5e0fec02e805711122434201840911ea3602486c88911b60fec47acf711f51236e02e805711a3364c1fe8d88911316cc2de805700ba363c1fd871b1b363dc41ff8d8490eb003470991748b5f015c02e8d911b32100c6ce44ef86be0fec02e8057003a003427785b70b8e36446ce83ff0b5e361a3afc4cf10de133c3af47d591b623d41ce890c89df0d7c2778401081a01742db8f6e89df0d7c2db84ee8ebf007400683cd0cfa0f222d7c4cf079a0f2433e886e89df017402d8d1b07f6101c2e085c709de133c7b344ef9ece007400683cd21620f221bfcd7107fe359a1afc35f12690b8e41c87e709810b7e30a828d206240b41f1800907020dfc81282e305be1bb4395883686bf22242d3835f09de0fec02e805b00ae1d7c2d78d8f1d32155426691450faa21d43168877117b06b446847d580ae01742d383fb1d32363c2aa84cd228a015c02e810b0faa18ec6c948898b4e0d7c277805d00b6015c284852b0a3e144c71989131246250c6a186e7117a1d7c1038d3e8ebf0d7c86c888909de0d7c3af89111f0a3de430a8f5e9f0b1a0c02e805b0c1e18b4323894292230fec1af80571222420c2aa84cd1b163a6443a4d8b9b3e0ffc6c54f7980b6015c16c8d1e9ebf0a34235868306be13bc2d783fb00ba016c02c8057009a33f46cd862d02f2420c2a9887710b2362426a81ab06ee3de23afc4ef00ae1d7c6b8491180ae0b64696487d8ba6198c2fc475f87f6015c2778d6d00b634e41af801d001a0ffc3098d67099e152c1e691fb1286466c48845af8b5e201441d875f02763e1443e488989de0d7c02d805711121a8445983fb08060ffc10f8f5e9ee7176c3024f5f80b6015c6a090831a7922261fd8e99018a02cc24e88890d4a1c6c748c58b10dd234e36086bb0a05222602d805d0c5a0fec74c835f00ae1a9c444872511a63a444a1863f116722cc6a24e9180b6015c2958d9b043e3502469c05b06be030c06080590aa60c5437382c9069a0c2a444c05b00ae34e410d8d5690df00640068f9b021d1f5644481a711a518c62e885f689df0d7c74884ef0c621f544378e338a56147c289892312261b8c6a147d587f603140598401080a3d947ba849d0876111c3ea8f728c6313bc1fd835f00b214248418555099a18c420092511d32495a318c05d00b238e474c925489df016c02e862d07f60d7c02c840f081a101c925886f2106154c7af8e3309de04b4922863090df0314060805d1ed61694371886ea4970314059805d24ba3d7424e8e990d3a492a748c3fb018a0304059805d24a64964207840d24b649747ae8e91093a3a640e58453228949761af805d21063a2c2aa8e99099a493292dc40d07f60d7c02e805924ba420c92d8e32a4bb103c1af805d00b238dc92dc12d10fa18ec43b525987f60d7c86c805d1d32016471c835f1eda15542669255a49a4954749525387f60d7c06280b300b21004203840524a2494c7b2849d1d3215542c59257a49a3a3c92ac12d10fd49368a2924ca4a7101420383fb06be031406080b32106127474c845324a63a5c8a281caa4a710141af83fb2106101c06280b3093a114c74c805b1e0601642009251025a21dc30a88751eed494671d90831c691f561be8463018a030430685a509aa1f541f148758d3a1c6a318c87d0c8221d2316c6310d7618b2926c0c10166072a900c05d00b63b9c1128f44a3f71b8c922511f8866196242ec10b10b94366295852d10f93f8e26a85a49ef31cb41f14f71803a003433c867707953d2e3a584288fab))) (q (q (ReplayFast.packedGroup 6 0x206430b50518ba21b44828514d8c1618141e1914ca5271b9418352918f7641b2947c6df1fdd487e256921ea51b03a487182c0a3ab1b348ea528b810a058a944c7ef0ec604ea943c115250b1fbc3b18134a5071b8c1f484fc9e7b190479e5281834641b2221c4430fbe17ea93fc5491fdd4976368925ca4fb010c05248258722209293dc50f0a42322a56cc66315b149e60468442a4ef03b41605275901e16ba62bcc570cd619a456e4c5795fe19b462b4ad98cce199456c4a639f1e098a530ca6324ea29842b88a6ea4eb15cc2bc8c3894c715d42b7857714c549ce021809e94eb29d42bc8c40a4e32f2c2bc8a42a4df069c422526d854e09d2935c6650cc6312a934c6650cc63162933c0e1013d49963f684c0a4c70e4c2f65261834e41e292fc46f0871497631a86eea4b719a422d516da2da130292cc6e30c51495e1c58477087129e62878a78a4ab07742fc52538a3226ea6c6cd8d09fd49460d381a313d13e767ce8a48a49b14ac29789baa497069c4b55245a2261732916c331212123c600c88f091d700644754f638da63d8a912c29b244306541a6520f827a05ca247c48f01994806257802aa0f341e437851258cc644928fdc6d50ddd47d635586eca3df1b7c27e51ad897e469e3f68812a337079c0ec8604a3270edc911518f8a1e23fa8aec82122ab20e43795149834e058a89ad14f02c5447636e86289edb148c7b651178a2a14ac605510f89621b1a86cd1671071419683286eea18b198c5f450b1818e072a7e5cfcb0de53f863d98fe0a15f069c848d1391f0542060c580cc9f9f1c0c8ae49ad934e0f544d64fbd90721bb27cec1a513553e5e00c88849ecb1b2c7b24f85834e05727bcc1df053209327b8c4190c59306628f85210a1630627b6c51f0a1626da7b4c51513a13d9638186630ba645727b1c51511fd39de36491349ccf0344862445983021162661c6d31985116e31a845a91f7399c73b48af91f622ba7afc63d241d3d7606a90ae9a53061c7de45af8cc634a2277c4ef0b5d05260c181489e7b198c9164f2d8b024892795c0e1234d139625084e48b7706442dd423d851208f2417c463105d20ae02a882a905300b44144f018b0a4242089c72502253bee33a92209df31b7c8fa4ef7831a049247ec66311f93a662b7918e9d2303f488b485381c2214a0b7c0dd02dd024e06780928a0b1c7c2824e418d923e7271cc67122a938de38f91ee9c6b0104840445185323e5a135c65508a209ac71a80a10026005412380cb087138d605b80b9048e00a421c4e3389020a740664e1b90761bba6c8c1d70421363690f900e9b1714e426947f98c7207bc33591908f030a4c10b40058c7207bc3358231232220343c040038006000400287f89b03075c10a4d5f8bba19c430240a381c2028a661c4a1198535768c98323064e290a6adca7f064e2e92661ccc30a1e39026a1c7e7097934f67a48f510c9a3c52694c3a111f9330e28784a109cd330636b86d31979317e37386e507e924be37285db0c51247e617839d18c1247664083a118bd036e06d911c922700ec0e64909940e283c1d08a0891f3076410048bd894e159245cc19723052226363883d10ef179c0154875870642ea437c1df1f9d1d3e0c6874e90cf19cc2f484310cb1218e33d82c090bb03a40e181cb058221662c487f38e46384a176c0f505da048a3eac07701de05fc39445458a22145c28e8c7689c701c403780b9002a0fc2265c6690bed116e36885d1246a1bba1bfc49f09750d7e8d685b085bf1a3c316428d8b6e1692140c21b06b507460c384e1023106ae36984e30fe64522026c741011d007621e809080330fec06280b306be219c00e885d0032127474c804d00ae01744898d171b26016c69f81ab10c61a746ca861100ba016c31686a7125e21dc39288bc83571a94431404d87f63a6406280b3093a017402d805900ae013469e8cf31b12138430982231ab61a94350886f0c5a362c48f853b1f0901361fd8469018a02cc24e8e9900b6016402b837707fe33f42708913030e34746a2804d0d3a218a026c05d00b6015c3168d8b009a0a3430a892f10ee21641f1902d035640c200cc85d003a219c02e8057003207442e48d1683a3015c0e885c91a29074602b85c907fe347200cc85d003a017402b801906fe35a200cc88910ba219c1af805d00ae170400c8d930b8e05f438d80c300ba015c026801b0d4619bc33d86991e0235741238d951b1a0a046a7846d0c22074200cc867003a21742e0835f1112017402d84cb05be14dc00c88b90c26138448f86990c590066433885d0b820d7c265845b02fa016402b8cfd19d2034400c445b8e2a116c43a42df9112217400e805705b20b7c1ff821f1a510b7e00e885d00ae362443385c10996124433b82de8997443c43342df87f61f5200cc07510ce007442e835f09c2006423488890a120fec02b804d1982330c6c085c70e36132c29b892305be1a646cf44cb80ae36242c883fb0aa2132c16c860709221f5200cc0570032003429f871f0a8a3624484810f073e0e6c2c4891d216223e245cc05900ae33cc1ff8cfc9113217400e805d00b6015c69f8d3d07fe351242ec05d00b622246a1840d1dfe219c6af885d10e3171c2e0871a90bb357c6a1840d1112017442e89131d2521761fd8d5f1a861034444886724020314059849d00ba) (ReplayFast.packedGroup 6 0x160c25a814d27c64c442b453e38b064e642b28439029a3eea9f0c14b0ac94f7e31e8acca7bb0c941948b84a7b7040c7cf53d98dca4e5436353d78cee07ec7b953d58cda09929e9c63d185d4f461c193bea5cb2e1411b8bf8a5c74b94971410182021b1a9e6ccbf046e2eda9d8d3b1008918ee31d93cca79f1b9c88753cd8c7e2c1a9e5c65f0d2609129e4c6050bbe17849e3c10300554efe16582cd005523fe36492e911fd4e5616793be9097016c0619394808b011442553c581920fca9e1c4f709da1b1a9e0c4ad27314efe168802aa77b11cc24e53b183f64ec29ddcf291afe088477a4e239c46138479753b98542084a9dbcf1f1eb60c6c72e53b588e616929d9c5710b614ec60858045013619dc9d7c3c90bbe18129d6c14d0ad14eae2b7857118854ea6198832321214e9e8cd824ca74b35c479282211ddd4be637384b105a21b1a97ac6750bba458a8abc58922ad4bae9d28befa5f24bd25efc1fb04f5147e9758bc717be147c5f752eba5d614942908bbea74b30d4644851f19593db679c8f2306aa3a024dacf6d1369000e02a8002a74301249d083c8a747160c0a58568a7430b2441e539f824245829cec58922d54e6e07c80fb0d8d4e3e0c885a49aaf4e3c76b82251aad44662c79118a733160c2b153978b060f4207fc0ff0a0532961038ca4a72b0164060834d06014e4e25a8564a7231b4c3688c96a71f088c1168d388a1b4e449c785270a1a269a9c8cbd91776146c4d2538f934214445de538d879e10929c5d38b0a4a14a44b9538b959214c44bb49d193a214949c4c52913812746609853113b526de9c489b70a4a14c44e849b7a712304c29489b6a713143c28c8c1292f34e24287852912f14e26571851d12ed4e16371862aa7074e149c49382a70f4e1c9c489c10a1a279a9c4c5270a22306a9c3cc1318e2146c4ed538598de276428d8c10a70726fc28689e4a7032ba45788511130543b628190ed09f94dfe2e9922891270064449537b846a4dea9bec6bd09a54dee2138650a6f30e0c1fa5377a5d21bb29bac1151c514dce372862aa6e31c0c643536f83d64da29b6c39708b54d961d09364a6d74c741325369862a0b6a9b3c6dd24fd4d961cf8c06991727a428e8c8aa6c714549b1534f8a0e0fa42aa4f89a69e3e229b1c52f13bd4d8628a8c6a9ec71b247b1535f8e4a3f4c1b9535d8dc61b1c43bc5e510ed4d6e963802aa6b314744f853578a5227c29aac6d525414d4e02583cb26a300a4100534f90721f9c7ea52a18ba6198c9504943928617e29a1c66326854d360258774a543190c950534b8f1e1eca9a4c4af0bca4ada9a3c3a124ca16ba9a2c7bd0e7d250e4088942915707bc45586f28fa31b2c38187d0a6871bb4455cf9311552776294850f13b9476e8ed86eca6831b6c647533fa34e16ba99ec3a1073e2ffa99dc0af0ffe164a209c64500ca104c48d5339873e310a99bc71d0dc20c3c37d53358dbe15047f75333808e424a998c58f26554cbe2a086fea65b200c2d8532b8cf20f42994c5d30c9d4c9e38181dd24554c763ca8814891f081c30c44838906123a93ac53b21691f4693a87e28827204c3e8841298af20f41e54ad995b2315a8f6c3a123d94c6e28484bc982b0e5c7064c0b854236b24dad31b1816145c4da49b9a63a305428889b8a50b06b4942532581921272991c2ab1ef54c862578f9ea5230ca40d692910e254c7e25786c6a3e306b48f8531d8a1a149c4ee531b8a2614b44e853198df61c0436f854c9c3f387c2d54607877e181a98bc6bd0ad14c560eb862ea6271c0c65f531188f210e2987c5db26114c063719300a61b0a84108530b8bb6181a984c3e924b1463e369918ea60f1b9498053058cee3dca981c6770c154c061f4862e987f30fc336866515cd30fe61f866715a918ee31d8b08a5ff004c01483c8a5fb176c8d052fba5f619943338ad6a5f7313c3368af8a5ef18f497b52f98a42149429489b8a5ef191c60752f598f214ac60952f398f24bc629789da9f4f403c7d352eba5d62f6a976c2ab06ad4bae2958bbaa22f11e42d24c19a5da306488b92eaa5db4bcc97892eca5e731a463b851918194bc6287852518294bbe1f8862ca5db307c2868c8ca5d731bc2898c10a5d31b543688b6ca5cf1b2447f52e58a5e145429589b6a5c74b8c28e853118294b8e4dc851913b94b8636a86d316494b7e0e58172848f0a4412352dd870a10e296cd2d90cca4b6e3338ae0a5b32c343368c64a5af19dc1e852d58bc2176c91f52d3894a14ec26952d18c5e18ac23f83f0a32719f48c952cf90421ecc1ad52cd8726180a965c5730ae229a28f7c4a523dd3e162b98f84a3df14ec8f752c985261a9a963c6e50bce1b1a899c6c922654b1626992c3872e46d2960cf930dd94afe1c292bd80920f2a95dc67724454ae63688ca6a56f1b8c36352b58cc6199c507529d8cc64a72958d2b10ae215cc53252b3a5662f3c2bc8a46a56715c42b98a40a563312c2bc8a80a55f4abc6298579150d4abe2b8857314d94ab6651857118b546d633191b524554aae3358820a3db48ac400d1ed10251f2e40087caa55319a41d091d4a54f203c3da52a580960f32951c3a122cd4a860f78f94a53f2a7c579811513094a763338abea4cb4994409529b8c5a179c83152998aea1fea94ac3d50c76146494a52978ade288294ac6f1107e)) (q (ReplayFast.packedGroup 6 0x12946c554c38d1e1eb2a60cc9513ee144464054bf885e0e52727c07900ee393aa5ec29d04993c9636c8207289d0fde23883f68e673e0419887329d6b3ad47608f2504363bba75aceb50452087c76b4eb59d6a088c74f54bb873a132aa5cc6b709cd52de07585cca96b1b342bb8820a3f347e4066402f805e019a677ccef026604b471454b38b0a4382a58c2d906e552be10b821305ee3fe2a56c023079552ae016808ea95303bc08c508d8bba19c484654a781de0512846d423211952968e68244835f05e409681aea9470e241e551c382a6470aa50c4db0a65527e20a8874a93b0df423183dca93700b4033549988de4b7218fc2c5063d05460cb8150a21b01e403b8db09507039c8864969950625a40d68a4a83bf077c14c8210a833085c063812881fb03f4a0c447788ee0e2c1fc47cb8f962fc44d881a514a11f2e3e58a87034627c23e5c1ad034e25ba344c7cb0d115176338945ca92f014402982e8a92b1c5413a54938c6a186aa48c67b04e9523e2198e30a91b03d4093548b8542085a2cec59d08de158aa44c5290aee4b9a68dc72f1a3546fe38f91bea65f1b7c99754878aee1302a42c30f230d520e2f283ed0c5d520636085650ad20e4c988532d8fce4cb2944d289098151fe36286bf0a014e069c0897b0a4225daa3ecae915f6148c4c153818a5e14a4572497992f24e02a3dc5e30c5551e621b8562a8ef0c9c4105475861a43daa26c5d31022206ca2685f8a8e70aeca38c72506e144a61628573064e44a4198876b207e0c7a8aec6c90af20cac8ae4eb180963ac2a37c6150c223d12a36ccb30cd2318aa35c37d08c6015403d817f1e9551a634f869b053a195c23d824d00523f7c21c54679ff2085211fc469047d519604082990199518e231837d07b543c6205843d21e15186124824503ce1962a2fc5a902fa3d72a2ec5dd0cb522f62bf88bc9d073bac1708f389c5715c44104d6f9c563a0c6b7545b8ae216aaa2cc0f10979515e16282e4835f03540d7904700cd1e6e3bf879b05d1416e1dd8e0c83bb07742654ff58a56416c7fa54558d861aec18354538aee44ca3d7c7af0c35514625091daa89f0b1419882e4a89b4ca40f5823504e9512e33d872505761a9aa24c6770776488aa23c67b0d3e09eaa13c62527713e161958f84a37f1b7c8df48eb8cde23aa88cc09b22314ca63319328a457198c91551598cfa4562796c6731e593c3e2be8f0ea557160ca1341f58cfe07d28bec57f22f93bde07a8ef6a36f00a48db411180a204426dfc07b1b7d0cfe0bd833ea3a71b2c95542b98d96474a159c2b905660332a22c0491f8e043a8dfc53f0df14136075904ca27344e43774297852e46faa21c1a70ae616b296fc07f00fa4b7a9f2c07d010611826c2c4ef1b0a4f946cd5441823e50fe28193e70a013dae08f83069b333dd47b584071b314f3e9ca93cea75f0bcc36348e58bbe0ecc3014873a75e182a434c8730a5614bc434487390e614c4472543d8d861aec182543b833a0d32a1ac46f09394ec6372862e8c774ec431d81fb28693d8e2b88f6283eb17840fa8604a8731a3c34a824ca16302dc85853f1a7e22feaa1bcee3043a3592a1ac67704f218148cd85dd27bd50be2f08892a81312bc1ca531f8dce4c7aa01cec91b36087478153df84f209ec15a824c98a305cc0818c50a30b0b248d1463b821619dc8ab92eb0c75443e2978c389e4708dc12f4f0f8b3646126f5c3d5193918ee31d8de58cee455a6ecc7050e062ed231dc10b0c7523ae347865a8c77502433b863b11d62fec6448cad0d9a15bc6f28dd925763dcc34781ff03ee38e40818eb09bb350245fd8b0f186a160c65e863f1bb137965878cad262632fc333929113f93766155855521c23cc263bc6e3221d314603f802a912f225c63b85711881225e2b7857518a1224e33b86048c774ec4a178f0f0c76501c16c85551e9a3c4c7918deb04a6379231dc6771ee618142ef85e1021215546ec8103245e224c31d802b1b36218403288969d5f22bc7848dd504b23aba96fc0b101764b7a9d5d3ab18f215d46294f0f91e2160c33b871b0bba040c08486050c0607dc758869d1c713ac604194029bcb191c5694dd99bb2181231dc63b27bd37662f0824b1b8337047878de504aa3ae26e0cdc104a209646ec4dc19b82094c7585433a72a48c2a18d09f276a159aa17c58321c150b605880bd058150ae07481caa85318b49c28fb8a84f05349c9542585220922918c4ad24614bbe9c292eea817032ca05542385220a5c32d5421a376196aa0fc2910489507601f806ea8370b647a65325816a4c92a0cc1930249505e0258602a24f19dc89354158c7a3072a09c2ab046540460639010a8230ca4a07c323156546be84791aea81b0a4493b540b81720b02a04c7250cee4922a03c1d90495501611b8f90a1bf02dc86f5403870a00aaa00c04907914ffe15d827aa7fb14844cb53fb853609329fcc3070606066409253f7a7d24c869e79320a5db0ca497648db91b635b29fac29f0425445e88b8568a7e70a8c34b53e788fa0fca488c9111b354ec69d893e700fa23c49ed53cda79a2c3a9f8cbb706622dca9d8c677276218242f093e700fa23c49e3c109278d4fbe364915ca7db177433b8e390cbe07649e553eb85920c229f4c2c924610c261848300a7cf19dc9d885df0c054f961ff8d8ea7c7) (q (ReplayFast.packedGroup 6 0x2c4041807d00e60204010831d118a0724160889d046e3b347868f0b1ba23c24109840708c60df406783350666183481741c991aa23141918141129608ac05e80b10392218c8ab90e91276198c96f810b0ada163c48a87d112050c7605e80bb0699072603e808123c5022e462888b0282252c043822b045a089405e800f01020084193808b04260844325892f0d0607243b4872720be227433382371e461e3481f88170c9e1ad4a3a830d063a3c1c19783468ed343a405e80b101020b0444e82371d5a0b6478341c9911605044a580bd017602c404089330ed223540e481a721d20b0444e82371ce11da62b983270282252c3b487530cce417c44e47698d9a479c48a47538282252c382905f280a2272325c0bd004208440a0894b010e08b449d86cb0c8a198c47684951266131c47488d4898f15cc1938705034e4b3a0a0c0812a0224ec31c88eb1289022e44580870116131c325814101020b6474d464b81063a92263c2d91d4505063258087011601f403f81411b8a36bc664831b1b920d748f388d5122a15dca6f414186fa118c326823b0472013c039807f019e00b409f8e490d42391209fc13f02821ca2045c04f010601f4039808100fe3ba46e38e471dce3b3c067802d027e0504231837d047208ec3944087817e02f40408021010e540404584c704264cdc4a58945118a43a444e82370d2e1d4c308860f1da11d4e78d86131da9131e043808b125e1da41539501017a02c433b92bb260a1a7c1cb81eb0ea60b0418882c91296227446286671e461e4438d92fd0fd215b4263849f097e24523b4c92d21d2540404093371296231444e82371a920aac46a830d1a950d1e1b5836e8117022c1a38753a1d2021a1a3c0bd016247ac160408b811602f405d91eb068d052603e808101a721e40698cd904a23372069c25304aa348a045c0872a02020c03e8073010201fc8f5892d0292216c45f894b11aa475c46287d70662340c6a68cdf1af2356467882390476034c231837d02fe03bca3580af0e521da404581448293021c4968753129202f40439501017e1a5c0108219029222ea3a9c0bd0cee1d4a3ebc08100fe353c45b8d048293184c0a447538bb61b743178d911ee50f8603e80811d5d0446041807f0d7a3be42be8568810f24b4088808707c24cdc4a247519a76087c69343e18c7224fa088c0870ea204440a4c0bd0042086405d808100fe34d46808351211234ea0a3c083010242f2088c6131291021e05e80bb010e044437283508223021c05e80bb06a252144aa408982aa06c2043c75100aa020c03e80730046003c040807f12aa24c48eb80890222381c1f08ceb19aa33b467d8cf708d20df4043882f085a10a467f8649087610f4a8a8cf3083a0f2a043c28906361f643eb87db0f121da43a98149028e021c003823c87c324c492791d70112183403e808100fe0f846738d091aaa0c6c144882b0f8a1e1c83882d91a5d20ae0418d9706fa118c011800f07c60f7426d83fb07fe36646c38599899e0f321f0c60d0106008c007808100fe11a427085991a0e354418d828910560f8c1f0837707f6360c1e691ef125520ae04180811aa201f467287c50f0e41c469545998c1a20ac3e487ff09c211a40c2859881131834041807d00e6020403f8cdf1af2340c6a6811119e202246be41118dba044449cc71f0b6e1be2088c083017e02ec058807f2142169438b858121521272044c17f01de0df423184e11a5220ac8e487c50f921d9c3e3875b029205142148119047208ec044808b022124c636e948491d3003ca3a905f212521e666d8d2104b235223a8c8790ea2255245bc31b1aed1d4636e9187061e025405e8021042234fc03f8d050102353c05d801f02460d1c67a8d7706361d4243cc879126218e447480bd0042084c69f8207061e22da498c63912752486256856a91d3461c05f80bd0042481c3708697043222ee6ca86111a7d21e64a288bb1b1e24e432288e9266a125449089310a2e21e245dc9390176007c32288e9266a049449088791ad233d408a86f5290a22eaa8ac0bf017a42d434b514d8cfa4532a89c6bf05b5544633e8602aa1f19ec1e8550d8e0619942bc8820aa17542c519856f145d542e2b98577172d542601384b31c62541e0a88562aa0b4b0491555038ae215e451955018102020c85f40df84f2037c04f54ff865a15cc41054fd874248aa98ec66b04ca4c742fd54fba0360dca3efc669088a1f7c2fe54f98f861fd2344c68907c141fe83f9462a9ef06fc2e654f58946002aa79d00b0bed53c607084571c114c9e3319326a2731b5489c54ef98ea14bc4eb54ed8a4214a44f554eb8a52277a826c695209953a634a86a6a9cf1b9418554e58bc6196a247c6d9091d538ea4587810d4d53867778e2d05c23cea936c32306623e041ab823524d9537e38283231f4103fe07f90ec83c30a7c802821103c20b6aa6ec1ef10f9536e14f8daca9b338c445c85629e470c947915167a2ce3ef283bc01320ed535e831900329ab0b2c16d54d38cfe1812a2bc58b0782134a9e7d3cf00550a5e24082969dbf081ca2b48b39d5222cc6984ea99d52088410e8eba9d533aa41138edea9a3013c028805519e9533e02780d704fe02baa66c04322e9532e2c285372993012426948eb8bc623aaa63c67d0c155316225804122e94e4e07b93929b17) (ReplayFast.packedGroup 6 0x499e028804f02711cb602a872ca44f066c2d2520d8a163652903cc351842145460d52019fa651c28fec49511e147e60bc81b0a3cb1a7c34d871aa3c71b0c16882cf24363832514c3b7298d28065148a0306462802514c329064a28a28e7c32d06562af28e4c32d064e2ac202ec05d27a145b6366916ca38344141f851bd8026009408750e3816e438a8d2c02500524bfc8a683cca31b04240818876a2e7012486151478e0a51da89ac4690b52135c1ed94f90a65447e1988bc8a193102ca2f90471a4910a62328428866b01ec19a50a98fc61abc2fb50a181f64802844c2c9230a4d6a842c6690cca32d283ec67b1d29366689e81fb1b3140be020926681bb03747ecc041013d3da63218c289e3712d42598f9e9e231c8c8bc4f0d8f96071c7404f0ba77e1b1a783c673223d3c16014824504960a744334ef98a4244ca396c92d08d61cb2680c67b1a0101be0128011040100f601e806e9dc34dac2fc4edb8e0a0c9c9734ed59cc617d47464eab8b164caa6a3c6790e463e2a459c8b31e0a3b2c10e8d9e916722cc6a3822b1d553b4619881a322713b3634990c89d831b6c321850f28a13aee1d084ca9d671abc7ca46078bb6181a757c04728e93ab60d1923a9d4b1ab43548de69d471bcc09a8761108108ce32181ef0cd60aac2fc8943102a1eec3c2906d026608ca74ec5e507da18a218dcf3b1e2a0c6c72b4e9b87d2490a738c2c928ea0c341b6836f0606011c1b54de78aee451a637c53d09fd15162a28c6f0a5214bc6344ddba9da53ba6e1c08308f246f26a7cd4f1bce370c1288dda9cbf1c541b64c6f8a8a32342a2852318dd27764ee89ef13b2142c4f2411781aa045a4eece5f13ba274a72fc5211ed1270e4e189c70a422732722c6bd0d8a0c12712c0c70425381e15d836c998b331466391349a9319bc71c94a30cb133be02d8d4899a733bc6694dc5894a515a531c32d0cda02342bc8a629b3319fc3044d978a1e365625083a10aea12ea6c7c6410bf9361e19491d29b07190c6514d79886643aa6aac6c30d760c0a6a8c2a32381353e6a78f1104aa3aea6a7c25904a63aca6a6c44b22ea005492f444f889e473a6a4c1d71a1534fe1c183f085a70b4c6854d3780ba033401183f28fa73fe4109403f807e3eb23cbc7d30f2d34d62ee86089a5f19d413d4d2b887216042b24d298c42189c3634d2581aa04cc0334d238d0221c2399c3230e6534868e6824c9a3f178c32b862a851b0674146442b86f210aa687c17b05062022686c079051240c2146c4750519342e41e91a49a13066c092447b853a11ec32b86969a0f111ca4c4d0584da0112681d0850a0d340633c922699ff0b6c67dc047021d33de4be8cf58cda2722679c66b0cd22b82678c66912e933b6294852f18e533ae11682271d91339e5fb8bb306622db2279cb6917ea0cc45d744eb89e613ac3634cdf958a336e54f8331156533564c8907d1361334e7408d110262382a664cf8316d131462e8949294572f845f8852117f5281631e8b0892934e04a3e4945a72a457a49dc12112731b9c28049338b064f82498c02903c6224c1e7492d86ee467a23fc47f284e189401483f8923b2474657492b8dba243e347947a920700241ed48fb91f63b04777821d1ae123ee47d8225043e349247dce9f045634e2476c78103be23aa2e2c5c5106123a66ab93a491ab23ec6878d1c918b0b6437d48bf9506222a459c21f044a34ca44ec89d1cbe0894685489d8456087c686488b916622740a0888b116622740a08d229177084c18548b796a22e741988be091432e945ad833117cd227645982290456087c69b488b8446347a131c66d04c521e65e9808d149521ae33794230d261a9a431cbc906560c8c515485b8e0a2e2a0acc159243120be3348ac690570ca41958a048fb745cc1e347d983ee357a3ebc4a5256d1f563648fa08fa31e4c13047918942143c25e47538cfa1d4a043c087002d1e367c18fd91f011da6391918c8ea7162c1e093e48d6b0eec6c5464b80fa020486b4087817602c48f581cb038637944878086869b1c948ee4017a3ce005c03e8023003e003c010810f0b0631420a4c07d01024272043c955010e02fc011801f001e00840a4923f266a0fe20a4c34d0dba193c43587530df6192c1a68087016221ac00780bb0c9e02fc01183f1039601f4010807f0d6a479403680bd01020b6410881488ea71c5c96f46b58dba0b24187831d060a13d47d8464f86264832325c087083242d20a4c279058222840a0814886fb02f4058886307a10d3604380bf004625548df83f126ce0fe21a3c57d0e3508e633a90ce83931a047cd41118d7e1b0c314408b9cf204b47124087810e022c99b81c923ce020c00f800f00fe04442b48583021d044608880bf017612b449c85a4839308b411281c9002e02ec05f80b1017a47e48f58083004201fc2b585670d823e1c38c81470d2e252411c8ee10c1e3b6a11cc0b1017a01f401082c105b24f7a0e4c71d02221bea0a0c225045a08ac74e408b918a072482f8087044a05044a581c90472022c1b48933045608b4040889d0cce08dc192830d19a6042c48a856f0ea508e602780bf017a02ec00b80b1010601f4040807f23f2475c04a8ee91b8e391c7738ecf1c32033c016846306fa08ec11c87d4866b118c8fe41c991aa022c0a0894b010e08b4112804f017a))))) (q (q (q (ReplayFast.packedGroup 6 0x72c44188f09097030405981cb11e2212c441c53d21de46c2425c0c10166072c06288f1069e212cab488b1115a553c37888390fce1e442ba848b11510d667f488c6818b030405980c50216070a062c8f1069e235c06280c100b2015c6698e270a72150c0858935035a382c1ac892309c216946b7435980b224d40d68e0b00ae334c2848e2700b64f8406288c111060c04923832f0d9e1bc485688431ade1eec27083590656221a441d5690de2210440388b1110613847fb48c1822a0b84443832b21210d3e47088d701860304059805b00b2015c1a788f10a0a24d4460887f039606b49f0808b05c2382aab6cf070d824542ab5c50f11c535061138d40aad31b4c36a88b0aacf15cc8994c2d864a0c9c5094c0b981632bc3228c2c981718fc31c8c2682231b0c35f86c50c5e302c08854a58cb2197c14e94a4aacb0a6ca91556395220cb450b51818776151c37c87150e2e46027bdc6391ef53f2635d86bd0a8e3f2276fc5e103ae1812398c3311dbe1cc4aa0508180fe4202ab0c1ef1d531e54754555f879a0f2433e8f729b6f01d403d8db6aabb1b9c28188d30d8a2772aadc6cb0d9a31f2a84c6d32a114f3e03c807500f6375a98fc6eb0a89277698f93ce8a8b15144ee54b78d8e382625a84b300550e461c89184809b01343e24501a96e140222ec45d1c1155663828bb6aaaf19d42f582430cb5418636490609c670204719555589b2516a62acc03187a0e7c62a501fa03e28f28f9d1f322a154bea978fb4aaa73d44a378eee94eb29d42bb857514d555461968aa6aa9f553caa8898f0a1e262aaa8c5110a522d62aa7c989168e14745a7554d894e12d408753af9912148c656514fa72a4eba87ac199031a43d4808427f80f209fc81841fd8cfe07f40fa921a9f0b3e142b9914e9dc30ca433582ab03de3b82932c5750742499475d554b8d7e1b0c3155549aa9231643368b00aa9319ac3348adea97718dc2e894baaa8f515c3609158a64f1b2c99355458a7637123d0c3310f4254caaa1d395005617ac91950d98c8219a486c54ad801e52b2aa0c6d10c7a1bbaa9fc643151154f631e8a5a9277168449d553b84261314149827283fb07f4301553984821972a97d3e711a552de2e6818d296d07f689e81fd0c151d663ac8778928b02f49ca8944a67701dc232933a8eb31d64a2d501faa5e29424a2c6e7203e2512812c467204954de252918aa96f52dc0e185cca48b14dc922526f8ae649baa9ac331108954ce198831eaa6329dc2b98c78aa5f0cc4513552d8d865012887c529221d54ae7d6842493db27a433189eca18b198c6324beda18a2fb2a94c1ad034628caa93c1a722710a2e14582891d9d29365268bed150a068c4f64f7f9aca3afc113821d1e421e0477142a1947e06b452b42199efe0864150945caa4b10747d288d2a48b3c3c2cd9244aa471afc3628d20aa0f541c2b455098daa2d6aa6cc58b21b502260bb8088a98f15fca6c52a38cd24a8a864c0eb298d3c8e01890c886fb0c4c1be442f885e5422754c6671e4531463688c508283050475454cf80f2533a877c19121dd16762be859ca7c700949f151c58442471277ec4631df951c620c9470a9bf1c9ca6f55218e4a41f2a65c6811fbd3a763718e9c9fd709a47f550e581da4392a4dc0cf2935524615d9490a9071b8ca41423f89ae08faa32c05b28c94ffe33d93fea27715fc89d40dd82d60372873c67121cd530e33794c2a21b01d488654ab894a532a8dbc023236d4c861649320a31f1b348c7477d8d9a1df29e5c66f27954e5e33d93de9c7b38f49cb51ed8cc647b294ac6d32529110e3348442a9531b74315433f81b20cfa9f1c01127c54d1e2ba9346a70726dc9c152d58bbe4b52963c2cf258d51c62389470a947105485b4fed808e3fb2044c0d10111516e0bf94a8a74b094ca55492d832a46aa346c3ff125906260c4868ca4971c849d25229853e085a8fac5d10c6a143ca5150238706408a526d1f5034a06b452651f5a49626ba8b3c571074214848b350d98d921f8c899880f0d5648a2402c52b28b6200c402880d107647d49144ffba1b21bca176c53b05da3feaa8fc6df0a761be2a8ec33129dd186e32286db07aa1744103861aaa37045475155198db23b7aa8bc45321f154562c68d8aa947528c4715235a2661bb43579234a9f311cc05a85a4a9ef1fe4953906c83d308340f454ef858a3f72a76c0f502494656393919522a54a8e2ba92a29bcf1b346f354df8b1253daa6cd17d1a0e44ea247c5d1091d531e23a8d50a6eb14749ba4fa79f4e462a66cc1ef19b1528e8d385f69f1315dc7c44e87894e011c3ba4e078e4a381a045c08b1ac938be7438e2f025a35caa4cc6e30a05048e18481229267168c4994f8f865a02342bc8f8f04c9524e2f185e7049952162a784950aa151f633694fea8f7177431d9477876e3832634c43329b212d4087804900823cb24dccc710a52279a4dac9b5137230344e9851b18d151c62e488308b3301242cc546b9a0e44527d3cfa70b9951462ed92b6a84f140c07a90eca84704541745405860a0c1c14f87d2a7ef0d2479c53e19cd238640968d38a7a30c3c87b53a586264e0616d86bf0df90bb625284d300920f2c0138389070613f4281819b02460bb4919536b85924fda69ac6711a694d6e38282c50efd47fe390831323fd4b3e6bc86c1291d) (ReplayFast.packedGroup 6 0x55c4183557d88e247028e9c70523a5487e2cd921eaaf719b47c75579820e00aaabbc51d0a1e2752a40c5e3290155d6084918d11e24efaab9c20d276155c61a28124aadf15c42b78c3aaad721dc9df555d9c124222a6ec70319694e2607a8306a56f0caca5a5245a1424ada8cac0f7021d459e25583aea1fb366ca018ceb20c63cc23d0d1670f42295252dca5b065a2b32857c58d21f9401e3ce8c349f4f063c80381c4915b12942c288ac9cb70e5c606c5372a6d22b629b8fa690c715f472d47a1a2ce15cc606479d966e1b543ce955d10b62e2c6148a5f232a1e844318c210ae622b439286690cc630246198e278b1645e2431c8630b0a1c9471392451835218e2c28c290daa54845698863101a3c44619864329b91e8652f8c290daa1c9460985770f424bac76d86610cd23f7c60445f18be24d6a3d0cc1318524e2452f8c130daa218c2bb87e709820e843d048639072190c37647a19a8e30223ced55d223e1e7459b88630d92216c5c58c2914be2f24ab590af1842481c93781a7094a19a433187a1181230cc09e948eaad7297c36a885b092230243348579115b190c830479d966e1b54456955d10c61b2442d8b8b1852304c52f8bc925d6143c2bb8c1b2ad654cc3d287a910761e74389925d289e198c617820318661b8c487556b827a3c3a857ca5f179242bc61048adaaba2cdc431911f14be2f2445689c0a89b198ca2651d3864a474aaaec10b2aba2cdc36a8c291826270429487250c863ef460495698cf23f7aaaec10b166e447c36a885b171630a46098bc9064655749758c211f0648b42b7883903424b9c3d191d30cd20c7c5698c09027a026c2c78172aabb1624391832310b645e461986632aba190c81a555d8aea434c6045543a2d251aaa14c1df285141563939054a32b2e2c1938a5e86d306fc1b4919529bd447ea8d8b1f2a36447c5ba551b97160cc459b54b7a39a092a662c08d198951e636591e0a86719ac94853db83de41429ecc57320c1308e31e8c22a793173c11a8d78a78b12949ae4e618986041c43b86c694a7294c2bc857317fd294e52b857114a5309e6b083551a39305e05c80c903850876096821d1cc126ee61389bb0a3a305a7f3c331035a3f9ca774e83a78a4112551ce8316ea0ca45514f7b8da64182719c08d1dc11e160f787f9055620543c28f7a801b00347195081801a42029e3c00d2ab94efe00694b69c13003470449dd801a27729cac00d2a853fb60068fec83fb00340fe514f801a453a4a2c00d1289432600690c8925b00344965195801a46528f1c00d23c53c6e0068f1a9b3300346cc4dc3801a370a8d2c00d2349428600690a090ef003443b535d801a4d728c6c00d23193c2e0068f0aa11300348445201801a4802766c00d1d99409e00690269a17003468542d3801a0b4a758c00d1d6135460068d50a6e700349ec513d801a44f2846c00d21194136006904c856700341594297801a0a5a9b5c00d27914c860069320a6cb0034a19535f801a4f6a991c00d26d54c6e00693bea48f00349ca4483801a120a90dc00d26bd4536006914c9113003444451fd801a486a3a6c00d0e9946de00691b6a35700348d54749801a1d22845c00d21153ede0068fb6a1ab003486a5097801a425a7e9c00d1fa53e7e0068f9e9f4700347d140cd801a0332015c00d005512ae00684aa9f0f00347c351db8c863ef251fc32b03460d6a415c82b147e0cb455a500b858a402a8d8c3a114a520be335882ea34f07ac43e51678aee15bc52b51558ba64d6a8a1d1d50d5a4b9a265c5750742220c35586ad1002132a7ded2a31f793fa62948fe8a1f3109ca6150ab8cd6198c5674de78a52379a754cea910f9424698d8ff2a0d31a0404d8278a06b1b54830500d8ff207bc1558ea99d5220527f8d3ff203209da7f4d2a322a93e5e19287e29d070c941918ab48087029490b80431a69389e28e89c09c1718f49914d6f98224d946134d1b801a3824a3c802a99f31b1c311c00d0c452eee75d91a71b2925461d08bba926b19cc7ef49279fe216c21d7c3af0f3d248e0198255039e023c834823c922f00349e348f1841a4dca46bc3770745235628e951a918f1aa435891da918307ec33f920290ff19f4855405b8e4e40d2006c00d0afe160c67c4057899a13448be401989424d6a006c87f0032016c02b800d11f500661a6801890ff016c02b88e100321a8c87c401ba1c2222a006c0190e4a003400d8e1304010d861b0871a867719e48a24205858a081419d82e490bb15e483040c382da044a059c6390c6101662be8f108033016406180b300b6015c00c82c111c1030639191dc8033030c00c80c110ba21fc460805b00ae221644e8e651a3a0874737487f91ae21fc0d68935034619ec8ab84951f2d006633d887f0032235c02d8057118e12547d588d50346455c44248e185b2222a463c87f11ae0304059805b00ae24d40e581ad11a9230616c805891630c2c3628502915b068c84848a981361a0413d4887a01a516a441c66922cd212e2878d1b0aee55aa0eec6690ba207721acc3232a650d3e2a78e8080b3016443f40c59d0638a202cc0c5122e016402b835919a603141a7884b23fa153a425c05706b2235c478805919a614f449a81ad0ade142442591430b61212e1a7895086b30d3c4a888831096068446b8359022a249a441c0c10166)) (q (ReplayFast.packedGroup 6 0xe1c8444c458bb6124486343c98a42143c622435f822e19dc1e4835f20b6178404388e52af10d7e08b83c9010e0d7c6af90e703ee47f4081811706be357c37583c923c63db42ee80872646153cada82d91e190d7e08b83c90cee021cabb81ff03ee4ee40138917022e478c1e4957703f63db4ada848d2446376450087cb06bd4ee604393b8aaef021c08b86770792182c1df936b091a50bcabb902f272d55de6ec81170792478c7b695772722021c33b860b077e4dac24695b52446280496c92e6aaef045c1e491e30cee182c30295b72a4b047ca924f6d8cee021c757830d28ea07dcabb8f6d277347f489e86029edb021c07a8f6d0601488e911863d2b35488e91185750c7a313295cc63d194d0d7e36492d906be4ae2964c21327724b22adbc677010e182ca1791fcab6b18f46ed52b9a5724b9a6aac5e104263552911c63d18e93e3e3828b9c94df1b24290850f14de3e3c62251e38dca045c1e4808723c6176c33b9223077e4c140fb93beab671b9434a820f0c5529e663c851518e129be53c8a6ea8831b9ca2049eb92d2068c0d389eaa18f19dc70690c70c0956c69398276ab5f041c7cf55ad810e182c30283c522790f261e4915aab571c9431255a99f3e177c99155a78bc255e2ad2d44b2192381aabbd3f52772474472f552f8bbe54ba9e9c493090a03328adc64727a53f1e968820d05f90f26375811725764c1402585db0dca19dc04383c91f8e2394923861e9f8f55dc95d9305009619dc043915b1f8e4222abbd2bb260a012c2ed86e5010e0ec4968820d273600aa312c45323b90f2695d93050096176c33b80872aee0f2447284a526e50f261e4915b0aaa520c3128e9caaef021c95d930500960ec42ed9364a9d704941824c6baaee53ac63555a386520cac5074c6dab4631b428e89d6ab4714a428789e09cef39dc0b1559d957e0c945bf559b8ade15c461e4b8195820c945c055958a5e14544f055938ae616c2ac7c9e90a422752715c6691c55561e33587e297e718f45f94a019402561c193832d1541562e0148015040130ee2bc8c3aaae32c241928bb2822f045ca40c64329015536252850688f322f423c950698e715d463954818c7a32c264fc63d193d24ce2568932a8c3360c297847ea4f706dc1b74c238c86191c6114e5f8e4a397c353504da8c2197208bc117209a126c244927b0dca0c34a3a8eaf26660804a409570a09b41343728117090a19e42499361068a5534164830d28ea4ccc181554d868a4c1e1868e06a09b045c8268345264a0c347039306aa0f129c2bf9411aa0e03dc2b4504d822e4134a4086e5022e5044826c087289641341868112a9031b9404382c9061a51d4757806f266621dc183862b2762560c30e541185920c34a3a93c1a6664e7ea768306a60f1b94043830d28ea3abc0379333040221dc9839570a6c31c940438fd329d2033293dc08728961a540668345037251ca92ccfd306e1489e5448b03011a316a88dd3c1223624827b6c3451cab0d0c160447f8c8627d208bc2c9022e1b9423f861f894e1b1a23fc117010e11fa2adc0870c5611fe2f3958a85fb12ac9b942fb86565432160c4872b2906ae8428c5a830b190c63f414b8296190c9b08c728297190c93d41179ed2121c0a595931ed21b9437582dd244e156c2a2854f03561b0c17e82eb05f638a42d28191032e39540778f391c52061408b86290d423db4ac841179d0238a420d84151ada334c08b8f3e8357564c375855b0a9e1514913820d041e052c2c88f690dca021c2468499019a065cac781ab2b3e11fc31492590bc621dcacd82c088ff021c347861f277e5644acd847ea4b35614a40862883570f4c694849f0355156e7b49227041e052c043855aa44f052cac99259215a0b243729227061549667b4808707d218b434a855b8b4656520a5cf69090e052a2acc0132b3511fe9d5941082971b9404382c9029619bc2f188eb0d1e530c48786c711e215649df939f08a1052e1648f6909321234ac986eb24b2153c37280872b3a5694107820d019a052c23f959f0ab61b1caa695a28ab73da4ac9848d09325694ace8087041e03340a586990d3a083416486e505de0bd49df86c7002a497c2ad819f0ace160c0e3455b8ab61c6aaa6c0152b4d3b6e48b954c82971b94164862924ae3764106820f24b2563cac986eb0a8a021c0a5959b277d052e56c82c12b0a159c0a58a6125ce2804195832d1db62a82ad3c3872a555696ace86e50c561a7434c9259249255faa08cdd915b2504497355a3922e33faad0c19929d9567e00890992a55567604392590bca179c48b957eab3707e4acbc041272d4e7e0fc90e1008209ea92ccf69090e4e7c7b486e507d2565c92c861f246156663218b02ab2f1b1417e8506a73f3da41f480870c5a4ec434a939ea4b3083c1f4808724b24e7e360939f2b2b12640665593892a3da28dbc015236d06ae0d5958caaff55fcac655918c862fd2abfc6432afd563e369958d8c86324aac5c5e52af12e1e28e8531170d55e60869578ab13065c2b45587865628027b4c6471ed13a961958ea4aa6f1b043108506a93352aca9b46258c4a187ca4c82fd2461561638c87170d4d54de1e59536ab071b0427c93b0ab0314c460d49b99372143c28e89daaaff27d463f8f8915114d669ac8c8f0a5e279a9acc51526b155c601282cf0606) (ReplayFast.packedGroup 6 0x77c10881f304e9022e08287a1022e1bac0458c3ba7ae230424a8b810629022e04594809703021c92c944a811704143d081170dd61b8c1f4811117020c5416d91bd03f23e1c7d6810f284e03d429e81c7022e1bac18a90c90692022c23f4b818cf60aeca258695091a156404f8ff096af045c86493f6968318d44ef4aad97020ca41918aac95ef1b042834a2bab6e2d049734a0586da0dbc0db8fd29277571cace48ff945630ea0c2c6d116ad04163d084950f422814a9e810515ee4b649d58dd9030a045cada88ff0c7a55c2082c677010e416c49d8105227931763338c5cab571b0c16582cd2adf47f47064af7aa7a28143d08087145251dc2ef935e92ff25fc2978af698e755bc6398c4a940b1e8424a8a04ab4f31fc29489f4ab33320c29489f8987730ec5384a05940a1e84acc953cab47328c29789f4a4b31a5c9f980c724b1567ead195cf14912fce3218bf2ab33021c95cc67720b62394ad350c7a18e28441938aaca18f0cb41928a36940b56640c287a1218e4ae42b9848d1409563eac78a110652292aac7c32b065a2b025a6cb5f0a422d32502d0c72b1e0cb4502558fa5b2045c47f863d2b6d2d065828b4099db33b4ac75599830a56d2a9fc32d1565496639281c524b154f60c29480aa57009c00a810ea9d306548c14c9f8c86327a439c6eb022e0c520c2c185021621caa69c6e307d214e4a30c4a5284d06160c293050f424aec1d688732326021c9f18f9ea82b2d145eb940f86622e529dcc57516414b9662d857518fd360e9728ac4830b4ee40c24b499b062cf42ba8b489b0715c42b78b3892632fc42b78be0830b24c46c1856f030924c649893b9892a1e8298ac3a10ef903fe36280fea5370b6c084931aa52f4f74a078ac4a40306740cc84fe926321cc3d0808712624aec98283ad26bd24c64989599064a42227b6c6a1253618a2498cdd924e22b643d086c9104220e449840b9816e02d405c81bb06a24802498c1170932296c36a86f10a12052c37183e91262567c7b64931822e12641f486e32b3e43b43608f870c5e004c498952a95234a5c194832315214a5e5888325152549c624687a0985730ac2b98579167929e653c8a770aea29b253cc5770af2310a537d2710aee15d45204a1da52e2d242b98a1c90e71e844398a6f2892123424a8643256129be43987a1091a12545304a2b8aee15d45324873a62a28043d0887323264b6408b93152b824c140f594491bb21254a8486eb14564b9c4a48a79055629ba98ac8730f42464c98292bb077e0eb424384390cee12649b0811703ee1c94a748b8f2b9607dc33b80c70f424ee407d80f70e4a021c2b586a1211652c297bc32914292d963318b0c95373e0c42187bb107237641ab95c51b0e337a0c4c46d031128ae3758b2d0daa28ac9734a9996ca2a643318a9a96cb199c3358b64a193045c32184f2a137199c65a4cfb99f60b6a844c643175d3f1e34a862c90e754fc7e387a1091a2b644398a5b0daa1254a3092e69f8f0cb4acc4cfb80de33ea7b6d0ed0d824c547c34f698a12052c37183e911a618ba52dc11714b53a6eac2909b21920dca615ca1b0ae22882542d2cb150930761d08bd6981f1c0c5b84c0398062ce42bc8a1c980715dc2ba8a1a971f1b8c74d4a5b8c862da2439c64329b91e86ad786eb2bb618f43238c2b0f4256bc5c78f692bb254f4601887314b615e436a8f6d0cee26f4294876925ed2e3e31e95af0c8e5054aec87a1180654f442d88730d922b34a3e88391c8226f2599c1a720d91e8624881172b5e21cc3238f69171e18f43d0885b1666422452d8c1d181e1b5429092e690e7045c37580870cf6308c0fd81f51182534c98185df009255e443995ab06292d5e36986d516ad2e3e33c83c12606041c7e34b058cda19945824b4198ba2e3c5a048ad8b3622b2615d5af0c7a30aa5c7cadb17a6570c5c74f6d8d921bc47b68838abb718ec61155b1ab6209d2aecc1170c7a2cca602cc05158e19945674c058cce19b460255d794be15e460455d58ae6297a855c85b1842297ca7f8ad2984b42ac56586671849574e1d995c9859655e2201c4031aed49ce7a084071ad903860709272ab5f57247b4867711ca4c1404395aeaba352641f69426ab9f0cb455f4fdf8cfa3f7a700c6671c01450e8a184bb8d6212eaae6c5770ade2a1aae4c64718263da432392bb072e1bac31d95c91836212c52f55cba93e18b2ae4c1171ed2570698281f72576012c2ed80870dc657049df52978aee4a5aa74d00329d20842ae3c32306522aaaae2cbf5196a2c0c5d795c3846e1e324eac5310a4a2752ae0c08702220fb498d55bf83f6182aadec0f51a1156ee1d89510a2b713148ad55b9a736043aacdc4b128810d7e1d9835e98eb445492b921e989b566c626857518e956de3818cba892f125c81455ad86de43542e65577a22a167421c4bdf8cfe2f7a96dc5df2b4d355635d86c30d82501407a8125018e06646aa51e381ea0c2a8adc213052609d21afc5db078a0bf208bc35f092a045a863c63d151531160fa9578927700441e28fc72b59045e1af8117188a24ec8ad4c038c7a300a844cc2b0cce2b327e3c8e5010e180c36086bb1fd924ee244849b0cee239404386e525764c142ed804b2b6603347e384a50a6e24ea7b6c7031042543496d4c45822e0d7c8ad808725764c140258c45004e))) (q (q (ReplayFast.packedGroup 6 0xf6430b42afa2b21d4c96d4157858a2adc5e6823702ae23520c2c79d01160614376883909d21e8c157833712fa1d7c4cd433781163b445d742af811606143768839106e1e64420876110861eec27486c906565434381881d0f46203443e8663073220847b682af1a8e2652157d12d0656068c756835b24ce0ce419b846719bd094619581a31d5a0d6c9338339066e0abc12891251b7e4ca2274ca51030a022c376883914221e7404586ed10721e8c27489570ebe256a274d2b501161bb441b87f10f3220e440684b709d252ec4b344e9a5ee176438185a70f461b244108f6d14620f5408a92951fba13a434283390b2a1ff42bd4a118f4628443af8a3688cf0abc12891252652119c7a5495992b228624b3c96714f62924a8e8a3497d3041c0868bec91cb43a433f88e518892a0654092511f3a2fa2878c0cf21e14dee2ed952e9fcf1aeca9b4c2386463f9a3cec6eb0f39132e29084ca9817308c60547318da21cc2402c64110094dd606793a48e0f1aa4383508d804242328a6d321229923c62f388f0885f160421750ef81d643ba9afc02727c54c862ef95ba9b6f01dc6db51a58d92556a09fc077027d42a636590a885db1b7c1764c698b0231a219ac05506693b461918ed09df315bc77c4cff859233fa878c03521e13ace36093208e0f1c1c759508d80264692687c0d91a1d31b663694c09b3315d48f64beda1d23662571d50121192a5e9af929a8bab41a49bd911887330e642ea85f6949b29343318a8124a23e745f64a819492259c0d68a8092b328840d6895892ef2b8c54b937512ed4d3e02490d0941328241939550941328bc1928a08a39f0c9c4ff4ff18daa4d0a4c9c99306560c8c4ad4a0b94162c5c28e8b7d92ba0cb44b84b79a39e291a58bcabb065a2912588cb11064e28624c9c95d064e264a554ca47064e2df2550c1a511a9006658b86ed106e1e6441c8a9114021c442e9810b155200641928b79269e2dea00cc6c91fe22aec00c8aa09553280458b810b0dda20dc3cc883915221c4419483231fe22aa49a7c4a11a854b861948323155d269e29889a694170ca419589570a3a282a520d2e114820cb455b52e186520cac5034b178da61b549708323162d28e6195832314713dbe33d87689ecf4d3c7da4d9d9ece3dbc2008d9ca71b3d646bf84011ea918ce37186c30c664c6a9bec08b13f62a345b88bf91da22ed223cd507087203248c18478a6c715147a65361907a01241e749e38a6214644ef91b513c5315e0868c56a61f1b1c41e84c928014b2e279866b19bd4a2e7d78f00a5070e7c1ce8b8c934f14644d35271894a52ac083935ca4b32d142bc8a26a2830d6c8a08356a45b29442bc8bd6a447154c7a64017816202ec0e58016a283450466a44b98d92174c8da84b90e55055e0ab83208c670fb431951df98fe15dc54451418346407a864ccab0ade321a859cc7f0ade328a844cb4b0ade2d7280ed03516b93fc655c8aa715c654744bb4de7a2661ab436a899116a2379c5134fdd822a52e47ee4c4f9bb2022c81a49c78ae6271a5aac08b072e0ed45aa8c2b25621b548da8a85a5962a142bc8c4e9f5f0eacabc4f87aa1241825aac6c90fc6418440786ab0da61b542fb8b549edb570ca998331245a055c50594ef12ad3c9e79384d29ed30fa437194609e4f12a4abc4ea580d2109264fcfaf29f52aae64f8a35065a2aaa64fc325064e283a5bfcc9f146a0cac5bf4e9d92fa0c944cd4c9f86460c9c5244c8b8d923a94a444c3ba6c6322a4f4c9e90ae6259a34acc5b0af22a221d4c5e507ce0ea425994be8a7b14f434a4b81971e4c349874b57990e2e745f0875f15d52bde08384a91f3d296e014838d1f0d21ce2ef95788f43166ca63459d8a8645f48bf84a70b3a541c1d584388e5f1bc483c8839054e1db4945827a8c0f07fc3034695895a166c941462f827a057a315c72f1c81156e5aa851d1319025e4b385791391022e045810b0f42041404b84950932121c5c0809727ee041223fc3bb2605025e045810b020a1e84045867b022e025c3528e9482971b1435f8dad2a95025e24c848d0cf656c40ef8559013e09ec0f994390ab61b8cac280970d76156a04bc62d1ee218aca4f937c811749c404581050f42045c24a84872446025ca25901d25d24fccada94910de251cc0fd88410342450464f4097820a30eca40808b8f42121c08293d7011619ec3d08117010e125424c80970576512c9b08695036e3fc4a39832f21663edc7b48a5b211211fc16291df022a563437183e915ee18ba04bc7a1092a04149eb8117012e3db45ab4097820a022c3d084950932025c0f981f927ae021c43980cd0d2a413c74e850902960fa49c64e9d8932021c06686952192045c1a48f27122e3a7492c538d9d3a4e3292cc203022e542437888370f32296cac8944f21113c9e7b892591e4d21ce3d0808b020a4f5c04b81f32192045c1a4849510e6045c06382110a12052c7b486e307d2066c7c384fc90e7045c08281f3018e084404586eb010e21cc48b8f392906521204bc1050f42045c375808726d20b2c088939707ce025c98d4f6d8dc60fa47b6408b8f42126404553f798765202045c7a1090e022a61dc1170dd62302045c1050f42045c3758c3b0115230618a88c08117022cabf4b57822e1bac18a814b0a9e2d5a92cc62d1ee2106c1168d7a9fe3) (ReplayFast.packedGroup 6 0x216465581ad27522ed2049cbf90017002c4c8808b02ae1bcc42187bb043a024c15592ed147e407a049c08b0016024c10e815708ce27fc66f8eac843b024c00581570dd608743338a990cca0b9454a421d8e06022c375821d021619dc54893ef0c7612348ab8b48843b1c0c045810b153e0ca409d93ef21122d2c2ba8d47167d055e0058b2c8277199c45540938dd60c5415e821d0116002c15e815709d21bcc420876110721f9c3b6824f0e060dec21a93ef0cc619945118b4b03463ab47c48ea30276058ca2c82ad2242024a21aca1d0e4628421bdc67b0116055c15e800b0dd60c543b481c71d0a068c4ac41578016022c15e87030dd60c5433d80171652198c0ab87230ed228445888de682af002c375831501160af450c8b27038e055a15ec6eb11820af2172c48d0c750af604582bd001619ec8ab810b05ca198c5b442e58e060b9484493ef06462c62172c6f31072207440687030ba6250c91581eb072e17545a493ef06462c549518b12857b002c37583150116229c37982bd10722ca43f3810b22de2a5c591839707624ee426042bd8ba6198c3798943107207ac406881d021648ac591839724ca266a128d31b05b508ee0d28abc843b08740fd934f22dd087687481fb22de574c16d41b38aaa43b20c2cd0f036503ce24f8f00806f042c2aa400b81161b5437688430f761bac18a800b006e005c0798185065608744c282ab2281087619586d50dda210c3dd81a31d5a41b466d418581161b5437688390f4606143af8a3c830b005c50a40f381161b5437688390fce1bac18a800b006e005c079818514a2087411d86670e06280404586d528a62f8211dcab5157215dc260839b09222ada10ec08b0dd60c54005803701e6005c0c281cf8cee1da20c2c6eb062a06142aa8f4c830b1b5438186eb062a29440e786d50dda071c41f87830e060614333832d142e2efc032821d25664fba10ec2af078207ac95d8231040e2faa0c2cabd02af069474240f38dd60c540058037002e022c07984950dd60c5436a86ed10721c0c0e38e8502ae06140d181a712f6274c33392b6830b1c0c54381ad12c2255c2b78e0082af1bac18a847f289236047af89ea81e7125400586eb062a00dc00b86d50e06022c0798157030a073e5be89710cce1ff20c2c6eb062a071c74286d50dda20e40d28b79157a2f6c33388c682af1c0c0458a471406290c3338a011df103ce23f9449091a07fc6c080a51ebe37b443c8ac0802f43a40fd916f05b6574c00b403780161bac31d800b0cee455c37583150016123408588c10daa00640fb808b1e9a153c5c08d811ebe2ab46268a2a803319dc37583152405005e8de959721a1002e005808b0dd60c541a484f31e75002e36a87030116198c0058019006e3e0ca8293431072280481a801701e612440f78909256e457456a40f382ae542a00bc017092a1244005801901161b5401b934314023e0c41b879910721e8c3818663206a54141cb8017181a3db442187bb10821d8440e880d0f3a06149bf860d145a26541288aa4802f1c0c33180370116002c00c86eb0daa4d0c0f58a01206a005c0ab80f3085e57249b441579f06210c3dd88370f321b54198944f04360d5a079d50303de2a9201bc0190016198c36a870301161bb441c880d10fa28040798a17006e055c248888282af1b543768839101a48ac1cb887d0e06198c50080f3142e00dc60687a30d924fbca8684911346055c5bb40f383de280a01bc1ef1579006600586d50dd60c5404586ed1072203443e81eb05b60b2c166939700fa01040158019085e027a00cc67b016e0af4a9182748017198c36a87030dd6022c10e8f83268620dc0f5936905860b940058d47006e042c11d400b8dd6022c36a821d268607ac9b486bf0d8a0b94a5b8f8310720b0c166810b101a002c26a801904763cf4246900680331b54a828f8310721b2438185d30efe0dec41b8663003200de7de84b911aa40d200ccf831072207489686d52a0a4d0c01b85d301e607bc553400b81161b54a828f8310721b2438185d30efe0dec41b8799292e207489687a3268600dc33186eb062a153c09380191c523c4c81a80f1039e12e4005897709461d7c08a899685cb1bac04586d5043a4d0c0f593690d860c54a82839702163e0c42187bb107220743d1867b0b2a49b4325885925064a6c8038f4d0a9e0f94a048427086a449449982350e9209d210ec6d501161bb410e8839101a21f408582e5110707bc55c8fbd156d0b9608586eb08762f8479e895b200d087604586eb062a1b54085867b0ba6198c3768839101a207443e922b03d60e5c9b485d505860b2c8ab9397208205ac10e89a91346220c4d2421d86921b5437688370f32087445b8fbd17ad087617282e7043a359250bc57327dd2846a658c0293371754590497d835a4ea2463c577118e52d24b3d0c9189d03fe35f80fe92b712345eb48d586460ca4552423b9f0620e43d18b5681e73e0c41b879910721e8c36a86c9058a0d643c6823b26b6525c07994f48ffb559c4d446e38d7e03fc1f2931a8d0b1b8c25285372ba1165633185948c2f43a433f857a8b2b4d0c2e9950503d60e5c2ea457b82124daa0fed0e9020607f2274c32b0646285a233c32b065227fa1eccaef0ebe2e8219cd29d0e062aec5228b1729fe54345f18bcd0a8645fa19bc5d90d0a)) (q (ReplayFast.packedGroup 6 0x35ac6b9864d1a95025e2ba8ad681271c0c2e994f2802f4c847cf914c8017005c4fd8017001614a46438093001614bc2988017195630cc60683970b0a4334a6986b518ca32ec92d8cb48127002c28e8c9b002f005c4c88017001614a45a88097001614bc298851d002e1424045809301e60ab415e85850d6a2cda15ecdc50e0628845988c2b167a0cac33282bc855b14bc298851d0a122cbc1568b5281e72c9458f8b270b0a1ad2049c097001614bc298851d002e14240458b2d01e6024c59b8c0d072e1b2486694d325d21bbc8da883914460bec59f40938e062d745108b310126198c195856d057b41843688f6916bd03ce298851d0a12287c59780f30af245fc59d40f38656156c33187031f0d025e00585290216005c5a8409396ba2d4c598866329a6362c9b68b5e802f024c00b86d50116025c37788430f76261466a92ec812f26c4049c08b012e002c0498529057a2e7204bc00b0a522f84049c0170e06002c284808b0126025c085833906f603cc2528dc5086a40d42b684d328d64aba21ac6670cca25d2079c6d501161bbc41c837b0a121b2407984672a1a128c3a9954715ee515a079c50901e50ce608580970126005c36a87030016022c4b8895d16fa199c28483391b8a21744d143398a12269c4d080f3877645f204bc093002e1b540058509011603cc3778839101a0ce4252810b012e1d7c3cf409786f61b54381808b15b2025c81a437b86560ca44ab433981261b54005808b06f61b8c19c437b8016005c049810b1416022c36a86ef10722034381850906f6199c81a8097086a07ac43e89f4886b002c2848ffd0d8a1bac9b440978972025a1bdc6d50dde20e436489572a1a45fc4ba4339a4a6277a079c093002e25c49aa89aa8127005c005808b0a3a14c4297809301e60af419c837b07b351ac606437b801603cc04582bd170e002c00b851d0a6214bc04980f301160af419c850905590ce604587030a122e7c6e292fb17120eec35a95150ada40d41958329141903ce049800b0a5e14c428e80170daa1424079858506721ad45e44339977a0ab61dd918b0d823832079c70301162af415686670ada16345bc90608127002c28480f30f42002c36a808b01261bbc41c82bd0a3a005c1bd8339170d0dee3d183d886731bac07986d501161752079c00b02161b5404580930dde20e429785310a3a005c36480f30672309485543398e06022c8668ad90672567c958901c86731b5437788390e0646d41cb8d8b0ada361c81a832b141903ce381800b0a122bb49718a0b0cce2d548be4093801614bc298851d002e1b5404586c90dde20e44068093021603cc606839724562fd2079c3391779024e5df8be3219a042c5e78b792a1a291a00bc6eb06f6024c18a80168127024c079837b086a25bc2ca866313e9165636a808b0dde20e438192b713b510d607989b081271bac2ca843501e61b5404586ef107220340498c0d0ebf0e5c91589f4812703cc36a800b01161bac04986e313be14644dd46e38a1212e2049c0f313ea174c33184350daa022c3758092886b1bac2ca80f306f61b54381800b0a12022c4d886e3094a10d43af832b0fe640d4331924d13d91fce2b692c513d11d7e4b2852b12bd10d636a86ef10721c0c36490cd086a25bc19590612a1a271a371c509187612e68da82e7872e45f2079c0f3001614a42988c130116002c17382bd01e612e4294837b145e1b5437788390d920caca86848b18850b9e07982e7001503ce37580f30b2b07ec8748be92ba64da2079c00b0a621e7436a808b01e61bbc41c880d09721b242ca832b2a1a1b8c60690cd072e48ac62d46e380161474649808b09721b5437585d58cc6174c049c0931f2a0b0c9b74595811603cc00582bd097214741bd85090f4228c2079c00b0a6203cc2ca8bc881e7002c298879d01161b541bd800b0a3a12e407986ef1072203436485d52a1a1b8c60690cd072e48ac5e846e38972002c28e86d501162f9404982c516f5175604580f30dde20e4406832716f630341cb922b16fd03ce52280f3149112e600584b90a5214bc63c44b9801614bc298851d06f61b5404586c909720af437788390baa07ec157859517fe0bec52b45d598421b5438185d5173e433493590350ada4ac49618d8a8bab0cac51944b9801614bc298851d06f61b540458be309722efa2cac3bb17d112e686692b3179e19943818aa920c1128e4e285191365119e4b1851912bd10d6331866513910dee42c846706f61b5404586ef10722074375800b0a12042c3818bef0a8a10d467686630ba646d47ca839703d617544e183a113a615c481a8323132d10d687481fb086a4da2233c37b0116002c15e852902162e721bdc37b136110d608486e286f7002c08582e78a522f8215ec6d50dde20dc3cc8323058a0cc4173812f22710ab65f186b5177d03ce72d91b481271bbc41c87030d92174c8da877f072e03ca005c00b01262dc210ec57d0fe5024e005809313f5055e02388f88127055c049800b14724df20abc00b0126055c10e8de501161b5437688430f760ab483692ed035a0cc45d342ad955e25f457c421d8116002c36a86ed1072210c3dd809302ae087408592e10cf2455c4b3870d15360aac586421d821608741568aff25da0cc45d542ada5462b745c8833125d9087657392ed06622e620abc00b0126) (q (ReplayFast.packedGroup 6 0x2dc0a5451b818a1c944ad810b270605bc31d830d0e36401c6c2809505aa146ca6f8473233a43848e086271149146e9c18d85020b19e4082416f8b060312082c0b9216d0316917816f05b21f7c06284cf12da03143ef8847099205bc16a810d0e4a16148bc8107012a0c4c18694f111ea4774870900727fe1c9444581df042a146c082840f01a614b24b6c16f108e031408687250b0a0c343ef80950626536447a87691c260294abc83830e4a47748bc90e112da268c0ef81051b822b443228b00908f03140b7830d0fbe1c9404a83130aa6144c47a884723ba1c6cabc838311a225b634c90e10c5a302c4d148d1926623441084847818a13443efc16f05b21c940b7809506260c3406287df108e1424289858523161af436084a90e36401c2848699217618a46058878908f03144b68847098605bc18985530e4a17242db90e106e253a42b2484782de03144b6830d012a1f7c18984d30952211a4b6c57f0189209e992882691131a3ca61942911d521cea6c83ca8fbf269c439451b872e536444492170d9e278c296851b13e625b44e681ef0af202343ef451b80ca146c6238a7d1922023466c48f58e4a536447a9076934f19dc2f0860890e719dc439860893473cc46758d9a85c333f41708d44932b261494f813682df48bc0b748d58e4a015e02b917882df05bc062872522f2134446a497592ea044a46ac0c502de19bc3b4872522f223542668fb291f323e447546b58a263d320b7c16f28ea0b6c35a86bf0d8a1c9c4ca88fa9343302c7a64995a9ae536c1b6416f8d6a1c9c0b78951018a161442ed0e111d105be06286b50b0a1c9c0b7885d092247749a9485d818a1ad42c2872723ba1ad40b78727018a26548c586bd10ba39c24cac6b511071c9c4b288828d6b031439294d90d6a134487089678d220dca35ac6b505b6031439294d928ea47ac36186c5132a492c26985130e3218248038d85264a11c44b3921a932b25dc2a946b5818a1c94a6c816f0d6a4d4c47ac4d123b91ad606286b511ab154c8be4847a176268235acfb30e4a031475584cd0e361a8c4ca86919f8220c2289c513240d07061d9957882df05bc0f982bb0cf6044c703869103824fec24895b08d23063c4234513a5c6144a309ceeb02623862307c8f50d6917167088e1704aa3692079c0f30c22184c7a340f39dce183c77840c5a45e0314392917901e651d42e295850d1e522c44545c581e625dc0628d5f28ea46f483193830aa2235460590fc81e703143929179134603cc186831306ca15449c195850d221a3c1fb85c508a6439c4d0cd85200d03ce4d180c50e4a45e44d0958506da1a4c07949a38e4a52c416c89a18d420aec062866f2376517432d86c319f5265e47c899693370a7412249978cb619740418622932b0c4c3908372818b48bc0624909a1fa19140828b00890b1c949ff8e351c2503164ca80c5078e121419d40c5818a25dc2a8938328ea26544849006932b031439286770c16224c8ee85df08a650024c3ce971b3604b471d497da80619140828bad19662c044f9823700ca354a4bbc3132a2647da499d06323520dc2452c933114a34b41108eb892673b746a08ea6918f0124adc45c3809254ac1e6448588a651121b5c049079905bea488e072aca0b6a062c03d05b20312079c18f01d6071424480cd06a2007c67f40c5890a05bc2e1895b2706031433b86790d321a8c67d83c71cbe1b1435f82c929b6401caa58932818b121407588c702de170c4ad93830e4a1c6c4b38fab018e063c992912f06da114c350897703fe4aeca88836b07ee50f40628d8501e62cd24bbd38319f60b240a589768b8715442a6831323ee170c35f92d719f505be2428725057607cc0fc867b1c263eac0b788d1049a37d24b3cfab108d235635088d50c59121639282d9008e0b5ca5888c702260dbc0878cfb003e009c2428967200a259441a8cd309224e0ca2292bb07ea36144c349678e4a0dbc1a284892435121639282d9008e52c408982d7021e009c07d801f06de3f142a69319090a40144be83f512cd261e4de89bf1ebe261a4b3c2bf0dd2259a4bec72505b20dbc16b94b1008e043c00f80fb022633ec242900525761a84ae54485822633ec392836f068a4bf490d8d551c1a1214a2249779266401a4bad05f2b49259e41a8c1921c2259c6c280f31865259e229910092cb1a8c43840f3a1c21a844b28d3d242208940794965889250d24b1c04703b61b1c7f685df04012576224925e92b70c4c7d94959a6a20f324a8d003200a0db2499c3f71b0924266c288d5aa5642ea468c0b7018e0712463d48d05921e82455c2c90dca0c0c1a282c90dca4e7a453d1051f764702441c5c906e506d606a81b490f313bc468452d9306146c5784095861a0252289c8790a5a144c4f2487993de146c646485da8ea0b241a293c0903b04545b346b58d6a3cfa3fec9fd195a069454747f3819640ea3d0c2db0ebf011c0e647538c420c1a371cf471de2184c7a846b59ada10047a0464d821a39822fbc5d124c9175689e9247246516568d1887726e50a464549069052234822adcbcf07422f6a274cb510aee289a25fc4e9162112e637788391076203485444a38e0e4182233c705206910d640687e70bee1acc25f437b810201f413c4339aa86303217dc4a50f3d0af61ce8950855b30e428a8c3681e7) (ReplayFast.packedGroup 6 0x1c6a417c32b14251eb64178c010cda2b2a06fc0df04e91a1634287ad18f91ff681a8b688fe719cc875899b0cb11eb61cd839f18b11a161ce839f188116863358cf48b3f0cb41948a4e895712ac9454537880239f228dc6c30d8a574c42344e58d964952244c66f27961962218c4372a0d0fb664e8c8909ca2a3a1f5c087276e232a1b1c43121d50d4688b856485674ebc4fe429f951e1ff4633832d198909ce6b88e85025a38b20e7c705175d065641f87fb26ee0d9a062c4a11b31030e97486ee80b748bc02d409584e609ec33a8d2080bb4414281405b812a017402d819500ba030c99b863a8187025402e8195018651d475781bf0e4a01740ca8103018a1b9c1648eaf28ea02540e791d92126258c123c4ed060d073e0ca80c50dce3abc164805d012a042c081947525d615548498963060e560c4d041bf804208020cac05d032a025402dc1bf00b5065602e8095032a030e39280c31c2506e694d81b383e6245a0cac05d012a03140ca82470c7506568f5805d012a0654392836d06e606ec3f98d511cda1a9a0cac05d012a03140ca81b3057e04244ac82470aaa401c27790b70b1e43820d9c10b00b906568f5805d012a031408582db2536040c36286bf0e4a0adc15f81b307d60fb469b8a05036e06546808f9b216d06ce8fb81b280bb073c3938095018a0174a3a8eaf03720dcc15986e705923e340fd835119fe1e842588d03053e50121a8cc5718190ace0e78727012a06e41b680c500ba1b9c1648eaf28ea0acc18381d706a24fd42ed87d72b710d4602e9475018a1b9c04a82c9039e0acc999830685670314a3a86e705923abc3d084a5181a48cc0ed85ff040106e6062805d0dce0b24a3a81cf0e4e02541a8836303720acc7388c0d1f1a07ec62b435180ba073c3938095018a0dbc1a294b305671b9c1648eaf28ea33fcadc87a1003e0c1c8e885db1fce11242cf82b280bb073c393809509120dcc342805d0cf63eaa02ec1cf0e4e025424483731a8e01741b681b903c2403c062958b26a6303467d86c50d7e1b0c68183510fe60fcc15192ee80bb073c393809509120db41b981b903c2403c8f580c505b6146c3f986c50d7e1b0c16682a31a060174606810f002a4bbc1f94489839e47ac29b81b909123f4a29bc1cf0e4e14dc2be91dc8a6f0aec0e780c5012a47ac29b872706de33ec8cb90f50b42220ca3f45378e4e14dc2c295ac8ea714dc6068383293114b6867848488930b2467d4367985a472451d41cf839e0cee3929568853f0b24adc87a10ea5073e04a81cf018a091e36f91f6839f025406281cf05760afc12394751d5e0b24373829f0aaa1e8467d937b2b710a7e37382c9094a041c4b180bf09390176024805c848f073c15f90e1018a4c9482288f5216e4ef427f41cf8e4a259c04ac1cf012a02e62c7833a812b073c189863b039e14b40e78095017206fe2c490e08173073c08583130aaa025418682bf017102560e78095062618ea04ac1cf0a5a0c4c0e78095021615544389055037e0c3424d8d01032a0d4414f88e0812b03140e78095037e1624393859b0b9902e685b8878812b260c85b81cf012a0c3405c41cf839e21fc12384552a2d091e43f81cf06ce3f7c0e782bb048e21fc0e7836706261244a6c8554848f0b640e7898321c2073c43f836706ca0c4c18687190892162c2c391bd25d654ac350893321fe1eb4123897d200d260e189830d10f12426267944490ff073c43f831321c2170447ac4cd0aa921fe43f81cf061a0314870871905b218147b988f490ff073c43f83c709a2438243fc1cf06260c340768879216e1a8c431487989de401a348c32d011a4f522d9ca6514d2281c53593551435073e16c81ce89df361427785b310f11a1633b8faa890b178c92243718bc61f5a0e7c69106e221fc1b88691018a073c29b94452605073e34880c5061a0dc4982867711ea18240e7944486e31a4424883710d0a46f4348830d0b921c9c499888a86e31a148de86910e4e0c4c186848513460dc406e8fab0cde401c12589091306353c20780d293074e2c4c149099b8224224d1c685237a0c348d4888a93072ba429389828d0b1a442488691018a3034186868520ee25b610a888a91eb1b0435d85df26f63a0ca1346918e4a1a423efc02707991a4618986910aaa4bac18688f48d23536439286910fbd211e26987190c111f7e18987df0aaa043408380c5094a0dc416a809526ba211c44547df86260c343ef92eb11eb46f446888a4915719dc30447df821a041c06284a506e2410c16a8095061a4d743ef937b1125211e14f94ae8fbf12943ef84d320ee234444547df8e32538c445451ba8ea0d42062d22f0189052e2ed8d54820b17842ef8916818b0314392851b02960c4c082867702164e7498c4105820a031428d86270295146e4ad851a8c4f4cc4296c10b078d146e062851b0216031431d81050e4a436c1e3451b820a03142c6858f0c760f1a0b7c7251d35041608280c502960c4c085854d12ca016a0a5c0c502161542082c0c512b618ec28d8975029614b408293332b1622ac1fa41058a5a05bc39280c50a361c6c1b491eb020914b6062851b12b6042c9c18975029618ec6c2900712b64e0c99988ab1341052e0b78725018a256c28d810b27061c6c1b4863b28ea0b6c803814b1b09146e16c851a829719e41fb90b70d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c3218c3a891323ec7e18eb48283029400282cd05961b0c35f800b0282122452a88eb03be347a0a0c00b149e0012052c005003256ac02d4005800a050400880a501ea167407a8011014a00946af824b0c0f2a3c6338b0f11964f340468da682830504002802726d2181c39287610ada29848bc89588ec354244178761137217da356cc83145e31fa303cd5f0116376402d95090e4a4774981856d072e181c37688390fce13045048c3f0d59181e24a85448283041c002c0050282028c09393050b3905060a080050146049c087803b00924da402d860714320f4c47a48fd8bc623ac4358a7a91eb542453c89b911fa23d45a291db16d123d647a86431d823ef462448f593ea23d464948fd93b629dc6218c7116a231fc575808d022a190c6d448f5822a330a468cbaf173a2c747608ba48bef1bc497388390fce17da3b0ca09152a2aac7608d5a8bef1c1435885c5897a2e720a0c0a3024e001498281410b3b2a3c6338b0f119617142fb4141800a27344ef86cf0afe028c9b4805b228a1c9433784790116495c2ce802926b21bb4468824b108218b43b091e51a9e05044ca45f7811a368a2e2ccb703de2c3a049c7051729001637480a3139a25fc5538dd9237a049ca958215049617b4363849f155229d447a85c5131e001451c80930c722ec22e2c8f514ae2b648d28c6d12f2553c2e885c5201623f2002cad90bee263c0028a90955329e48d2808b2a1226e437688390fce12f45ce8c7f190e45545a84aa78dd227344bf9361154e016c087952b007601642a78854954f1ba44e6897f14ab0d2408791bd062a00ec10a8a5527e22a9a52ac215062a0d2452a8aa7a86e3afa4bfc6e9139a4da44bf805a939b043430f86231399295627988b714aa0e84a0a4a5589e64b2c67388a1116e29e48fa4a2f8ff22baa4ecc49500b525fe8de91fd260524761558f088723040c16481f3122e342c1c89118903b089476e4817817602c405e80bf246e3eb4445480b907a03123cdc1e3227a02f4109477d80fa4e5a36cc2c9246617acabc433da0c21b444bf42819cd60a0473143358cea188c04080de85c3410480d827685530b846bf41d593b23cfa078c32b24dd03160ed910a8127024c5b3863916d5024e52b82c5012632bc48e8c950efa3202049c639040e17643cd4005800a2d0c5a78b6716de03145ac4005a34a295c1628005197232bc48e8c9501263202002c2c5234a295c1038a2f0bb21e6c52a85d9040e0b148d2823711fa00140f786d91016018c0308ea903aa1e6440b872b05525464174912501e20cf419a479ba34a31f4648881d09421e6a517cc63196632645178c84954b15c42b78ad4947328e465949499bb64f6c4a44a9b8a5e4ff254cc705064a278e4f193ee8f5f49a4a3646d98db2081c31c87af0ff1278e4f19060933314a44cc4a95aac60c948e74a9197362e4c8f68bac8d5b1b243f191330fd21ab436986d5097a2d1a2d9c5b314fb0cb41938aa494f746f41224a6b83de139222ec2bb0cf6016c0fd849917be11743054a698942142c6cc4a65842a3604a6a4a3b816628ec405478d846a1e320eec3a103b9296616d81f32af1295e52b8b590dae2daa52bc6d90db6325252acae915be2a745838af116160e8436c8639012712840494a4f85962812524d5012ba634d22fbcc85197217dc6314a4783ee28fa4f9c6711dbe08524cec2071b8d17165d88b1b133a17145d148f5995e32445b389f311ea081c08a8e16948b3c0c76494030436415c798412d9cca38540968d3091fb07bc47e87f91239171608a82070b89290e076849c947f44f4ab74a3b8f3254624cbc06f132d28e631c8cb8946f439c045498f931e27ca519c10d278928ae5158a4f064e2e0a3bec4a10ba61df2505cdeb18690a8e1518a0a9463504421c93110192460c2b249f798ce15e454749d98d0a35ba426c6cb109923d647a8cb2939b11e44129506931f263c4ce82c5139923f62fd88fd0ba232e24e6c98f139a27dc4f289d90db228be2e884a1262928b61fb84ee903b20746484a2b86560c8c51d4a2185aa4c3a1c3c5dd0ce2540454b82db070a0e1c35f94a4943f04348b39578943b173c89f4a1ba462498c88a495981f615f44ac4a19a90a1092509cd471423153c9b14a0d9d9a196a417ccf3105d282e910943b0ac9281e083810d005620f47934a05886255e24d3c7050d622e544d38b9c939306b44e449ff8d5613924f7c5d10c3127a6ae6953093770d644dd8f8093c71b4436a8b4c93bf129c2bf810b282127260d18a0c938f19a438949c5970a0c9c52849bf8d1e178c98449bd8cd219ac56b49bb846a04f4967482f98b619b4581459f8b3e2b0c2cf882e93530c8c41087130f661ea493649a7874246b475d43e587ca31ba4d1c9cf13b6132c4f849a1864615d4954484ba03e22dc450884b27e1266e26785c2919732744fe811516e5220e4658882930719b4532496792ce4e324beca55236229624b3c9671aea101c7a94967881a0ffc6bb4963873e258a485c90b1e31258e67393f119aa13cc965863125d214c49604959a7264c44a08414f829e1592255c10d095524ce354923491eb2eb411b8b0091c315549758f5a8a6f344429b8e7a84ab3c5c76182551bdd232e19283291705220e558832315850d8e2f48f0506c521fe5d48bf106622d8a43cc27902e2) (ReplayFast.packedGroup 6 0x19bc063829b141922ae625866d15e9212e33490d9073a24ca423c983141d1b5e35789a6891f18e424740ff859203fa19bc6d7066d185e013959a83d3179c0f444a983f6185a1d7c4a9075d205e7e491808fe30cac7c2479b895a55da0c1c1832675062614781888e5b0ffc396477386a627aa273c4e71a351d862528d8c8e57003c40b47099956132c64346ad8d1e512a00cd47500320aeca4893ff2082181e0ef888a8bef4ba4a6995088a3b1c1c4ff9060803351d400c851d011617562f1872511d619bc4358e95249229ea2d9c3e902220dc228ec01900c227642d9805b020e042ca6981272a12147441793590dda20e42fb86070d5a4abc3848a270baa25ba384c32d03de0ae2356c6c914fe07bc38394fe8c0f2d8c4f88c8f0bab04542ea45f795fa2a7c50a898515422bca2eac1ef1c291476030851c8b672764030882f275617542d989a303de1c1c2fb8c790a5e4fbc1928b9c8bef14a42fb8c53168a39044a188390d66350a2fbc4cb1f7a1b545b145d5a756018441786c9160633b4379883b175e1c147cb45b395fa2b842658aea8b430e841ce8c128b3b0e842fe401980321bac8f5810b00091476957882f19462c0c4fa8a89244e14bc0d2832d1ced0066030948100c220bc4ec86eb00322524676401993b24eac030882f25d200645818a99175d00663768839101a006447a8c608a3348a444544e780fe020c2b344bb864a2c0a251ccf70b4233c2233d1e7094e45f4963835e87db479c2539372878b047ca0243b79dee34242e6424d808209321d9c3b30a3a14644e043b3ab02279a161c7e705850e1e0658ffe87030834185434b8d8254b2167c4a5076651041e283b30ba907a616781e8868f066c45e433d86962b4a072c0e504f50ba6450911f07aa339a166c6a91c350b0e25d8820850315e493c41618a424d5a030c1610c2e01820b0c0610cfe357c0b091bd272e53c4305424d81be3f64102c0b7049905864728060814b04144494061a60a4c0c05286eb00c251d408481030c76224ca178a3f285a205c89e4061814a01840b0805b077e040c89e889282c30294375800b062a0e1a052d305014904fe3918346814b4c0c140813f28ea280410283b7014a0b0c6ec959914f24b643688160858704fc10280a505020efc16495010bba26e48de89dc814b0a041db813f28ea08140528d5f05990a0610289d10dd60ba419e8d3511561aec36094b7027e51d45008205014a0b0c24881c70aaa1f2c78686f326f639cc42182f51b061eec14042c3a45e0b0a19ec2e91a6a04fca3a8205014a0b32174cd5f283a081409f94750dd646f4a22952b0092092c08780fb0586510424890828587274450086eb0aa24e446a381c70f960b0c6c18e72859b37645008a7925b24fba161c1c70f96398c68c822720f10abe2948c8a840b4c1409f9475040a0abc6af92d91bb2280405286c9058630343e592af27de4184410833d0da21ecc8368bf6858704fca3a8205021a041c45582c90d7644f43cd80bb063a48e2102c3b31abe0abc23c41d397ae068c4e7414194da19b450a413f80c21bac002813f1452016a09fc0a50dd6018400282af001634d41cb83b703a604fc5968a27153e2d4459b85250de6210c3dd906d034e45a45b1413f814a1bac0308005055e002c69a83b7072e1b54377883910861f9c3dd813f028208142928ad31792546c9764141a03e0502102c2af290e04fe45b813e83a75424377883910861f9c3dd86eb109626dc09f9487028328549768a50827f2bac9768be080c354048f5800a80333ef43768f930d590016002801900c2050409f808a828306544178141040a074a0cac1952a7e28f2102ca79255e1c9c45641d383a61c1483086ab0daa13940f78a9e83a72c7455986d503de128a0a0c82f15561a545d7846716d10186005882f027e05049578695245a496453c86d50dde210c3dd88370f3220e44068a01181a0e5c2fe80612282086ca2741419402050438281d2827f5204323813e83a720bc83086ab0daa2d145968a2716d238cc54f4141905e28045d78b85163a28f45ca8ab30c8638cc36a86af20c104fe4df879c814b357c0454019800a029400c805b027e1c140ca8a79237a2e04974814102c1065619283271429058683092e70c7a56620a0cd5f25b104fe53c8b9d163a28f45ca8ab30daa0cb4336899f0a5217da052c005094a006402d8107077614e4086913d108d01865c2899f147a4a045594005814a00141668061024e028c2ce4061814a2a3c6338b0f011a27dc5db955906ce00141618141193a322425086cd16e61b6c4a78a8f13fa232c1f692050a221f943f787990fe21cac3b18773040a0ba42738381026e05840e9846900c2018c09f4141814a00141658a490496028ca468606814b001405281410ec20654a8485b30e0a26e45d78b9d23b62e522d9c70911a2190c4dc8a792a124b9c50487251f7a23f42d948d1aa122aac47f8c6b25cd1c2656c872511f90656165821505aa20bc0ca87050e1223420cac0a3032a32c4913899d16d1065653c95090d9252044dc9061032a282486388111f7a23d63fc8ae08ec31d84002814100b60b2cabc83e702211d8600280a50282016c47a86c505964a2c1668127042a0b544178761152a2aac8639051040e07bc94f8e188ec35424957876091eb293c6ec4761a0c2)) (q (ReplayFast.packedGroup 6 0x201c7be8b5b16da17441dc8349001603842198673252a0f543418f590cb2407c43f857304610f661dc800b01c210cca6192e90dde20e440683d90b661fe4ac743d98a5a0ee400580e10866530c24892e90dde20fc40c85f315a62bf458483b900160384249870d142a123c0d3868307b23fd22f9c3b9158916ce21994c309221bbc42187bb1072203433585b309262a2c5998ca68927116c1cb8f2d092602722d9c66b03de1fe43838bc31496482c5f5452d8772002c07084332986124497486ef107220342968a9f25d21bbc42187bb107220343fc906d144a069c5af452d96561fe454943e18866160445a84ad213e45440cb86730d3a54e49e943d98b2255b21dcc05b091a038219ac52b142d0ac62c38f10813302641dc8f2c84631b048f940e18c8617bc07083350462314c5a28a6d17ae069c195940f227108c611885ef01c229b41938b94846317bc04981eb066a14b42f780e10cc6319433185ef06a60f64127809303d603845a286d50d5a1bbc630883f040e17443c188190c3208bc1188c51050a035c235868b0f2e0ac21ecc6430bde024c0f580e1066a0f641f08a410b650f6604981eb0bde2b6495783d90a390f862f785d501c20cd404981eb07c216ce679852c87c3024c0f5870f20a20f82070c6430dd6038419a81c70f960c54742452da55e1472070c0930a5a16cc15d867b03e6512c07094bd04ed16ce47b856d0d5a19a404981eb20a214745458327176516c665384cb190514b63348335012607ac9578195832a147219ac21d13b20cd404981eb001633cc8288c61008e23e225fc56d1e210f8656d832d14cd0f6653e8a6c866b190c4ec800b0e4619bc19a8e130ed215b4334809303d614741f083d90ddd0f8636a84be87b320e440685fd0742357219ac9d9001619bc3b489d914f228042f9409380c2024c62d800580c2024c002833507c20f646498ca3039e3d8a1f0c01900c2024c5bf43d980c2024c34a809300c20f64a6e801907c2002a1ecc09300c21a540308093039e01840498335000a324c8c783d887c3045c19a8f7b000a024c0308c9287b319bc3b48c7e866b0014049801900c21c3c330870d11ea2fd4544882f1926328c36981a70a2a1cba002c005066a0f840308093003214b4a6e808b07b22dfcad193ee8a5b0f6495843e18126018447f833500320014a6e808b16fe036a19ac00500c24212002c5b1066a00141f082c9246617a48f386d887c3024c03088ff000a045c00c8b7f039e036ead393ee800b001406d806101261a52002c0190dd60d24030809309e6001444d942d07c1036e00c8061012619d45bf84f3039e1f541538d2f04ea036c3034335812614b425285b327d217dc0868107066917de33686a88b6714b403085f72902178c2d988888bef018404985b10cc20064296876909e61c3c45685f68a5b198438785b10126006403080590f6a045c37382c9108e2a0467691bd24761bcc19788430f760d6c1538d2f04ea0104120810f0a5a084c8f148478cda211a3dac0590cda1c3c2d880930032018442384f30692239448387b510762da46768f82920f0d5c1538d2f045208b406d8d2691cb018400c80930b621c3c02c8a8909e622b65b495271945211e04986a980c22c0a2fbc09300c2288c8fd88430f7620e43d186611446211c9368a348b630064030809317e90b363e585b08127024c45686a90125093612693de83a7303450e9232812717dc08b88e51266074c0498a6d18ca314c4e787030a5e285a0e9c5f711ca045c00c8bd714da273c0e98979043a2b82049c0930bee239408b801914da2f5c48389cf03a625e4570810d0cea0b324bcc23320da1aac832493391ca198c6328661012623940308907105e0434166c0df04862812157c6c90f661ed4166882081270abc53088e50bee045c4998c4318a6148404993ee92670abc53089330bee239408b801900c219845eb8c4318a620bc0d385210de620e43f391e90e5d0abe47288f5126600645eb8c43172a1c1415789ce9267239453648f580c2087441748e591ca4abc47a48fd8a1245f247ac6690bee045c25c839711ca006447a87cb038e45f42848ccf27dd23962fb88f5003225e447e8579094e23941cb839d1e02575a47ec669022e12e41cb839d181a24cc47e497991ea25662c28f10929f12541d94949811a4862499c4a722fa3c04284885b22ba2f2247eca3d14fe1c147bd45f38cd2147425c85f3074229dc5f08e3315d523d633485f7022e006447a8a6109720e845ce8a7717c231e438292f122b923d62fb801914f219a408b84b9074216845ce8a7717c21c148ae90610a121b4c3688c7119060fa490f48e5822e0f6454691b50da629fa468c5e326e5223e2bc851c8bef17dc44788ad86560c8c51e488f8bee1aa600c89c48bef190c2fb86a9168a1b54377883910861e8c3dd8907168a006400586eb000a22b45ca46a98bee00645eb45f78bee15e435486430032002c3758a270daa1bbc41c88430f461eec4478005147a22b633a926c8bef1aa433486430032002c28e84b903de0e5c1d0839d0bee1b5481a870510b62acc33a8a3d173a45f44cf85090a8654a439745f796a22cdc58e87050bee4182354c0190d5215e452846a98cd21aa436a8643003241843828b848d53006459644b98d9212e435586a923c1212e295884a8537) (ReplayFast.packedGroup 6 0x1b3443f852118ce5564531464d8aae19343a8c69d23b91a4e9dd8693045a089476c46939ab2088c69d464d818e357c2ee86770cb607ec8dc45df9c1a177c2ee925e8c6f1b9c4584627907a3fb22f9c9690ee606945f5454d89ea049a21fc42f0015076608b851c82af07640ab412f825e04c468e41d9887e02040ec940721ce040c8fe44ef937a22aa234d0ff09dd10fe21f863b02ad10fe38e824583b209148dd94070d2619bc35344138c6e0ffc2068d1686fb208411490b885ab1774a3b42718d9a4a62132c6cb0cda20343c78821123610fc132426fa99a09c47d442118bc650820e8c7550f861384234890303a1034e28b851118f1006e00d8ec71e52089c6bf401b84de35641158eb6801f016c18a801b05aa0b6400785f30216153436e922f01a608449ce957d0d324472137c229045a349a108c6c1231a02f46d640d380b6034c8c6826f1115034e3638a5b25a1003e91782d90036016c18a80d30042003c00f80bd021e084485a84cd06fa222a069c2d905aa016c18a801b0dba17cc37b86270c9a104c06946379d16101c68a44138a9a54ac8de899b0a1248bc02d88710cf642ec34c862d2352259c66a84f3116e337c1cf84128c4f0b64484930a81a715346a391bd245e016c1a4911f0b8221c4870902f0cf63c44569824b01a517ce02d8315216a006a137c64b2859006e16c922f00b60c5400d86f50be609ba2c6c82524bd006e02d826f062a1634755801b09a241dc313401b87ee13bc00d4627a1c225b2286d23d106109be2c6826f00b60c54998922f00360fdc1e3805b0692259c67388b7114213cc1ea839f0c6e3d82137c01b0b1a48bc2e1952b07ea09bc2a684ee84df46f410a922f04de21c4351888a84df006c2c685c32a560fd412ad22f09dd006e02d83150e3a006c7098583245e09542c691bd0a1a1534137450d84aa006c02d8315237a48bc38e8e130b1a1704137cc29270e30bc31c90fc84ab016c18a871d20fa006e12a858d00b60c5431382550b1a016c18a85c309a23aac83b8215283a006a12ac05b062a143437a858d245e2b4c12a9331021604242a6939d00b609bc0ef8781042e48a405b80a1223e034e6a780d3115e08b4784426f8cde016c445826f223e0d24a12890b0ea208941158ea08b4330a42d08c0884ab48bc12a854d0be7130c2669467003509565698fcd0922028c8de82150922016c917888b223e0d244e0941f04aa25f49468999034617cc5e0450d913a042c917805b131e2274085805b062a2b4c084922f266226740ef8781042e48a405b911f132a0284457891d0a19267644e8589245e006a44ec05b245e45f48de8215133a26d40e394030f9622724ced22f22fa46f410a888b0afa43824c7c9b50a9a263a3efc0110fbd266644e8e88932b016c516898f8692447c7ad8ec5045635ea2c6c05b062a19dc38e899522ae0f442c6854d131d265602d83150e3a260c484805b062a1c7433b898f85b245c2484c4cf121225fc2a6498385b24c0a4bfc67d1f150a8615081a503462efa02ac04f00aa35a24bcc2d11fa1258e77384691dd9252e0438083010234f44a543c5808e07dc1e29322890713e4276848326c23a9249ac2ab2af524ce0fd90f6920f069c89b488985921b843cbc797020e222487b434b8d760d2a1e2c6c10bbe1b9c92383c500551f5637387d488cf1b8438f86fa859f45f423382ce8787177478343b187620f0c92348ff872e213247cc1071465186e372861a9003200402d82c90dce395418142bf857e283247ac639197923963658e2a915b32142b78ca891371b944758451121d186637086190a761bfa30cc3110dc21862423c70515651e5e16488470f2e07cc87b4875a3aa1acca3c4847859221d44234889a7f240048e58305018e049243ac2c921ee0424081909327f1211e8de87978f2e4fd49c493f88f2f0c141818e2529d906ee1a8837306da06ec1a1879690030d14090830085fb0094008802725f20bf42a647d585a23daa3dac121032239148b047978cde0334766846f20991cbe656856f19110d461a2927a868f03f41a3835083bb1b2c2ba81dc8e1f0f8449a44619f7221d423046b1a2da1abc35888010bf51c2663383a11911025e552809715c91b662d0933886a315fc1a840dfa39a037a006d1511e0e35e4a4794f9032e0032354ca0b19790d4625383508d2b32b42b88c6687931b2c81c42ad87920ab2345cafd0ade2baa30dd29301ea4fe213bc08100fa09da30cc2c9003e02ec18e94ea8be70af45dc414981c217cc2c7842f00161bac0e490e10d3a052443381b88be717bc37580e1085e002c246879d0c820c5408585f30c0f178c44441b9862a06e22fbc10b01c117ce2f783491e76258c45b45b3883a3d32217c0e1085e022c247c725091d10be02d849501c2042c0b080e102161c94070842f091f160c8bc442f867600640f589a3091e3fc421744e78b064aac27345b185b2334a0b0c16125e514b6375910f1385124e54d8999172d123e3848c64885f2d147f48b5087b316c463043b98cd629aa118c7251269038632180e1091a0ee400580e10866530c1ec82b129960f842f7879d25d21bbc41f881910721e8c1dc800b01c208c421789bb174a186c5d9442f846217bc3ce92e90dde20fc40c83b917ee0ee430d8be68463038421783f50bde1e7497486ef1082))) (q (q (ReplayFast.packedGroup 6 0x410469c80d7038a172430980dd091603f206bd0411a72013ca788ee5000e39a40ba818b0322063c7238eed1dc601dc80b80dd1dae10ec22580d705063ba41bc84650e9610a2093c05b038d03f602d874e800f1174003804da05234e2003c1a100be04cc9f08eeb01ea079400384f50a9a049430d80c921f5001e0f2805f034204cc77586731dda4f847738963009a03f400387a1096e133c7729215006206647718e4700ee05f407a80d5009e0b6c0f58127206e43d48dd8dc7049e0a2c0aa9032824f0ddc018807702fa0354027805f19a23b5c1418d0f20621efc8168d5711ae0e9c1ed83dd0cd2135426e84df024e0f2416e8319067d001e0cc80c70176258c776817d01ea0354027815305b6042c0c2823d09da13dc3138006847b049c2a786e1060506160a98ee31c8e01dc0d085a70b12454c0b990671dae0d540c2400780be48547728ee31c8e258c77380f5009e135427684f7047a371c020800719f2348207ec04d00be06840998eeb0ce6258c0f28eed02fa4f8407a80d5009e0b9409286e709aa13b49e180fd1b8e01f4020913d00fa3b9c16d81db1fd61dd41368d0b1d9e3b5c772921507ae09fa07ec0f5024a4f0c27686e71c8e3bb406a802d02aa0b6c07e80871ddd03f60ed8fed1a160e4c77286871dd1013602f81a102663bac339896303ca4f8407a80d50326048c3c58dc7238603f42768e9101ea017c01684d50dce01fc77382db03b6011cad48d0b0eea3b9490a824f009a432a0f2c2c903c90f5e81690ca83cb07946e3805f034204cc77586731dda05f49f080f501aa0b944288e91291a153405d80c71c8e1354773896302aa01947238ee3047a3b9402482d726363a7c1ba838512460f6c7748ecf0f8a548c3e38649085908f6771802d00ea3bb4027868721963ba48168d0d20623b3c141828f1dae51a477841e58d861afc02f81a102663bac3398eed02fa4f8407a80d5009e1174020872f0332064c72382c9291a15340f2809f05ae56e48ac84cf0a7247bc90a900683cb258c77384d500ee3b8c020807d02a605c400381e500560dd411e83db205a40c4141828f1dae4794778423d88ba0fec90a804508ae0f5a003cee700ee3b3c14584591a1a41640048007205a1e2411e83db049e011490a472f85920b92388c55f1c8d1a96024802a8ce741ec9f0445d81ce34e407683a9a38a3b5a172d04527c108de76f930c8277274c0d38960812f19cc1728097075208dc09d82ab0e650ea609d82dd08ba0ea400593ab13d24cc4456467388ba24c21d4d3ab0ce6025c12783a9086642cc2ee90bf23361fca1d4c13b2756117404b843329860b9449883a913761e9440787f8827704ec44e43a9994e15bc641413ba66e04ea172cba90ade2e7209dc13b022e1cba09dd3ab08ba025c4f4870d0e220b94498872f21660aac0f783a9107205843c7813b1286097c9e490c88d174a9c3fc445da75602e44f441b9a4261fe204bc9e9012e1a2c9d586810e4a492204ac09b1e5a22ac21986811e0e555c32e86c10d861aec120948f08ba342c04a4097a75627a43458109020615b496f8e13012e07cc44b409793d21a2c04b81b900561a94246869d243a22a401e92eb0aaa219c7bc8910912f438445443a985321bca0dcc9e9115e12a40dc8c7d0ade32820dcc9e9115e225c043856d0372384c16481030c7232f437283a903f207ccab543a98dca0b2404d94472ae906e645789e9112e12a404386390c8a32f480383a9037122c670493ad005522be4f488af0c8612a463948af822e27a42548149216522ae0a684b5291d22765a8856f16c5025e38e80970ada543a04bc9e921a6025a37cc6dd0df111762c790970ac507f602d81fd08b920660ab88ea8eff47fc02d47299b822c3a343c379087a10a49a2809087af032442c849c87670694ac9435b82ae224a1abd09b16050cde02d8348858f016c00541f1833a46aa0f6c1fb00c106a60d48683183633046058c29186630d437792a1107e2b4c33d86a1289906a660d8cc1181630bc6148c33186a174433186ef1f2a4a8441c883f108607ac0f681f115a620643dd8337245e0ecc44e86870cf606a452285510ed2154a0d4c9c105920b6c02d8c2f0ba21b2c5e488f311de216c10182f7098a456c628827517163fe41eb82a70646127c1ab835b0efe05ec0d482c70e5122764f7820311652096187800e8fb31b7499b87d88fb71c7435347d98e3a003c37d47738b123c421c0c6c50d7a0e023a8c6ef0da230ba326c51320b615122abc11718690ace6b28ee3044a3cea14cc1610565053e33b855721ce357c14c814f0c9a1b943a88eb101ea4e4c38b82d925920c023a8c6770fb2155a326d0e71abe012c04183850bba19320a7c0830cee155c2ee8d5f21ce0e14025814f0c9b3c6c7854219a3761a9a0a7c64d093219dc2ab90e71abe11bc14c86bd029e07dc20a82df083a3ac407a84ff0dd20b6441a414fa006075c10c8eb1224e23ac38b814f28c9193633b85571abe07dc33b85570bba439c6af87db053222f407b8eb08aaf497c68392cc8533439c33b85dd05321f6c2ab875121ce020c2ee86770cb6466c0e042998c9a2b8c8738d5f009607ac1c283970bba16440418677083e107482d849509320b049da8ecd141a0a644358efb251e4d9411a872502ae29843498cdf116e21fc80f8e1f116e) (ReplayFast.packedGroup 6 0x7422e803b08963f6201dc45d009a371c01d80f71c8e0adc1fd800729361cd43aa80f51c32516c26a80271dde1f0c02f801d08de000c77288e911f6123435086a308723bc4108868d08ee3b9a01dc05f01ae014200ec0d708ba007407a90870076014608c810e8077000c772845d003a421c69c80311dd20adc1fd800702a600ec6e3949b019e10f43a1403b803a00ec7758ee9056e106477384631dde11748438d3900063b94003816b1cd20354467818501e500ee0018ee508ba00748438d3900620adc1fd803b1b8e014469281c502d639a2028c03b1b8e117400e90871a72000c7728ee906f21cd439d87bd0ef601440cd818d1dda39a4a2f842902a610ec7ec40518076371c06b801d00a2117400e90870006142415b842508e200ec6e38d391dca054c0b58e691e460d1c77640518082073201dceef08ba035c00e908700060adc69c8ee51dd20de41fd800721e2033c21e8153074a17d43af8e9e803b386477480511dd6007401d8119808e23ea028c2b707f6001c54184191a723b9c02880fd28c6371c3e488e911f61d6c0c9903680a30adc20c8ee708c62a0c69c8eef00a201ec0018ee507f613542708eed08e604640a98143271e39a20a1c47300623b9c0438051000e117406a8179035e4054467873501e61d94404828d04fa3b8c0668333032e050c7234119856e1064773846315063bbc03d83fb08ba071439a87c3293a03cc1468ee3214a39a46878198803b386415b80d7003a135426c84db1dda3b9c239841b02321424a9585451f620fe208ccd390a123ba40018ee501ae001c0a990f11b8e38d40b38545262e1bfa00ece191dd2000c77282b707f6001c08c841b1dce518c3e287c90e821d6ca2d8e4704b2054c0b281671cd2371c01a80d10039096600382b707f6106c77394630f921d6ca2d8e4701ae465208cce191dd20adc1fd80d7000e34e408c81c50e6a1d54a2d91951c8d071669c8007293623a447d90371b8d04660018ee500620adc1fd800702a643c46e3816b02ce39a472388871a49000e15b83fb01ae001c024841d083e10547758d391dce000c70c84db02323ba407e94631b8e1f24a78875b0327059c0e241199a723b9c7758e1909b60a5c7778d07070a11bc1e7814f106a0964900854480073bbc043804901ae117407a80031a0e111c1c2846f0c460f3c0a7829b21e5000e22e80d7056e3bbc04381191cd21054773841f1a72107477583fb000e3ba400181930612054c0b3828b1b8e3bb407e84731fc50c260c9800729e2371c07e84d509ae4ed4776400381ae03d4024810f08ba035c15b8eef010e04647348e4702ee10547738ee908c6107c69c80d5083a3bac1fd800702a60a2c77684730336033413e8fe300050a2e26b828b28bd046607a8049031a403c77b81cb0dce0b2487b83092b5220f47f68343090500263e1875507b6002408c418b89aa062a1a3c4fb0b490cfe0898d38856f035c15b871d26310c6668083d085cb1ce480a8eee856f0adc06b8554856f3bac06b92eb056e1c748ec42df8b5214d469242b79dd6035c4da4297800e115c2238dc7047a3ba2145d02128c50a0e71f804910920e0c98d8f9f05b5079626a84d907e211f4776407180e234e20c5c4d709b63bb4ade8e188227117481440d7800e117406b81e51dca044c7748379031642dc9de8283150648544e042839dda3b9c25b80071dd60ff426b913518361d84734418b83ca062c8be426d9dce106c69c418b8226130c266853904da44ea089c1e501ae001c22e846f093a0a0c7758a830a7210642a38d390bbe3bbc773822b1d3e0a2c92f82df0316011c2618007068e38642708eed0b7642b477183010dd21dd40898cd485170a0c775800701ae1174237849d1dde151c21b808b13f90a0e0f288fc84ff342477642598c92021c773845d019a3b3413e8ef101e611ac34441e584b23bbc20f8d3909a20792136d5892769079611681e484b3035c22e94a3099e012499290df093a409c23a8d491dde20d431680f3011632f211ec40501f90716a2d8e4681fb41fca4d40d7a9b2162c21d80d71cd203f48be806b10b9062e4f08b4113c903f625b8a83099e34e477280fd024f103477740fd81aa03f4018800700ce1cd439b87550f82235c1d18ee706ea002423883f109aa13d44118e1881fb00c400383fb0832019c77387370f82235a06bc7150b1610ec25b800701ae0fec1da90cd1dca4f9477b8e1922fe108c20c8d391dde3b9c01888d70f7e1f0c0e8868d1dda08b477882971dad035e2c5922f10b9001e0038e6901fa34e406b861301ea063488880071cd203f469c80d70c26049c0bacf0f1ded049e0038e6901fa34e406b8613031a403c07a93eb000e39a407e8d3901ae1174309818d038a05940b681cb201e0d0c813943081af035c6e380fd1a72033c0278075000e39a422e85c9031607148528175031e06347768ee31c32049c1fd8419083a3b9c4b18ee509c20ddc1ed902d20620a3c1418ef103331a8476b4127800e39a42e481270317001c73480fd1a72062c0cc94710b1e47140f2d0e11dad06667788eef010e035c6e380fd1a72033c0278075000e39a407988e920263b8c0c48eed21de0adc845418b81fa34e435083a8830b1a84474415584a6096476781571d3d03f600380dd81c639a206bc0071cd205ac0038e6908ba)) (q (ReplayFast.packedGroup 6 0xd68278677003e00d201dd46f0dc500d63058605077e00fc058913c8013101426d806700121cd2017c8710e361c742a5402d9a4a411c7ae401d8cae3e62003c453093a16141e34003806a3b9c23880071c3203d401d801d000600b401783f11f7e303427c89131dde021c7f688fa805f00d4773803b005e0074001838d231654aa003c0351dce00bc775801d0006169c003845d0082009c07b8e47008a044c0e287350e761d543bd945b2aaa0794776848b0b7e3f6473480891b8d011601d8ee5005e3bac2048eee808300ec772802f1dd6117402083fb081601c2020c0511c8e013419f8e6900763b940178eeb003a000c2d3800708ba011439d877b0112371c03e8041013a3f6408783af2b922962026c003009a16fc776404d80a2391c0178eeb000e1174aaa875b0e76013400e8003000e1174a4d8dc70b9602747c68fd880a3444c0288eed030e00bc77584d9006a3b9c01d8ee5003a000c2d3800708ba39a48258d390062011416f87350e761d543bd87f7023606d429982dd06a612dc005810f18d2011c0494051803a22e2022c0311a4900d601d8ee5005e3bac00185a7000e0ff401a84b7008a386426d94a10fea1f0c3aa81d128c6516c77687111dd1011600180350b0a00ec01784d301f6303425b8ee506ee3bac1fe80071dee39a489a827e806b00d42488002806b00bc775803b1dca0ff400e800708ba3f646e380351dd210f40228e19122634e4a4d87350f7a3bf2022c0351dd2117400e8fd91b8e00ec772802f1dd60ff400384db01fa013201ac45d003a3f646e383d3005e3bac00185a7000e00d470c84db008a258c2df8e690e221d640444035805e3bac01d8ee507fa007400389131a72526c39a87c3047e3bb42af8034808b00bc775803b1dca0ff400185a7000e136c86587c90eb61ffca2d8e470abe3bb40c385928077000c2be802f1dd60074003803b1dce53c46e380451dd201ac69c818b0479011601d8ee7005e3bac0358d39080a00bc0358d39070a111c6838083003a53c46e3803b1dce0124775800729361cd439d87550ef61fdc02284b7079e357c7cf80f501ee386472384db28b501160178eeb0006169c00394a10a66386426a84d71dee3bb42af8e47011239a201dc0030922012400180c1204500be00e8003005e00ec02880451dca0124267838305062124a0080f90b0e19f423090ff0bb631da022c45d205234e4093800300a2011400e803b1b8e001c4af8973011a12444d94051883200ba022c0030cf621c201dc45d0006007404e8d231fb100be0178ee5003a133c02480030b6e17049c9810e805f11748148d39005a3b9c0038401138100b624a8002803b00b4772801d1b8e05ac73481671c8e05dc00181530b4e001c0178d3901aa0142017c01d1b8e0104001845d220e00746e380410006117442c80a0805b00746e3816b1cd2059c72381770082054c0018457015a00b40358d38805b3b9c2d3800701aa06c43bc877b0e7200b474f802f044e101476b8eeb10a621c2016c04508ae3414134826f1dae3b3c4b194ce803b0214723805f1cd200ec69c801d1dca01240018589005a3bac267841d0b8e21c422a91dd078d00b603f80cf02a6169c003845d005a02b4773840529361cdc39d87410ef606c4a2f817b1dda3b8c239892d21aa3b3c9ba8ed6815b1054a4f8e370c76408a016c02d019e10ec22a80911f521d14776877b28bd021602f808500061624907405f82a6000c0b28e4700be05d470c405f800e05fc2df85c91dda3bac08c9554807700740358ee4803b007406780d101ba34e200ec003003a3bac02f8e191506054c2d380071a721724734803b23f1017e00e8eeb0006054c2d3800708ba03d42788eed210e34e42e48e6902fa01460d8803b85ca1de200ec45d0076386400e805f006b391c00185a7000e102ca4d873b0ef602240ba8e68803b00ec70c815308ba059473480511dce0ff400e843d1dd2421c69c8f230abe3bb200ec035000e117400e805fa10e34e2028c1651cd200ec70c803502a6000c2d3800700a210ec04887450ef606c40be817b1dda3b8c27d95a080a30594734807f006a054c00185a7000e117402f80910e7e1d143de877b036202b40be817b1dda3b8c23e855f125a3edc7749211085500ee01a81530006169c003803b09aa136c26c8ee71dda01440b28e6923f21ddc3a08091087a157c77440519c8e03bc0bf8003006a054c02880910e7e1d940a24051887a3ba424a8fb88077000c2848369006a054c02887c90e8a00ec0488ee70876017e21e8ee924ae0164001405182a6000c2d380070eb61deca2d91f91c8e0594734403b86ee0ff401a85a7000e08fc1ef83db28c63bb430680ad08d63ba42df8ef11cd2399c12790e51dae094c23d8ece803b526c0678742800700ec0018e6902da038c42e40039dde00740288dc70076054c0018ee5056e0fec003805f1dce0ddc06b8eeb150634e4a4d88290e6a093c3e1919f1de21a840aa8ed681af000c77282b7003a00ec22e805100be3b9c0a980070a12109441a90871c32136c0bc80d709fe157c723945b02331d5c3b394a681af035c2a2405f8342054c20c841b1dd634e42c18f231dda157c0b940518076000c77282b7008238d40b581671e5639a438d90e11c8e05dc777869d1dae01dc77880d9050a08b4396826c8077) (q (ReplayFast.packedGroup 6 0x14dc21e8c2901c2301a091d0e11cea03fe1168e8481cb042c81740df81120384540405d8216036429c8039094a1054a7880ff00ba0b6c08390ed0dbe4ffc18a405d81b2105429c81f301b200e425294271f5e1aec8f5814700161b7c4aa40398072048c16481cd00ba036437384a503b614e44058ddd023e479c68540d98a7245f2062c0d501b2358202ec10b00ba00e40e680e50592048c37384a500b6202c60680c5038e302c3e58e84818b0b6401c405d8592479c47c4039821600e429c82c90246129402e84d329920eac91980c50266179c3be40c5824643340e682c90dce1294919867b0189017601c90cd02461b9c252871901bd00e633d810d06f61b9c252803900ba3fe4abc405d80720decabc805d059248cc01c819d8bce43fa02ec2b90dce0b24185923328aa00e41bd84a50a065534266819d0e360d84abc91cd20e6525201cc2c924660ae401c82c3181a1b9c02e84cd05a25154185836102161f2c0e3888485a30b2491985e50052456a161c37b05921b9c25284cf0a0624e41c193e702671294099859485730dec0e682c90dce129408f82b9009220f41e5802b239a41a4a7882788573042c09186e7094a037c2c5879f21ee0bd487088be81bf037c12641cd859248cc33f81fb06f64b6a072c0e5059214ec373830f27a218640e640e589a20392062c5ed018a037e00980de81cb14ec96987171fe501b629b90df104d00e601c80e500d9048e25293e90bd217ac1648371021a19d408395791f7602c405d80bd06f6417c18e923705b2048c8af41338266047c37382b90962377416882c305b25012161c133023e1b9c15c801f004a12c46ee80f7004e55e40209099291e25e215cc41d0267009c15c810706d504be4c3812f02650afe25882d11a521f5215cc0110962047c16880270dce0ae44a287d528a21f4a15cc4b105a20ae497e861685730c3c07e9082856f0ec42ff89dc80ff021c03e808100fe0c6c9048890853f2e3c2ed803b05d648c214dc5d10c720ee214bc1df0f0209d2099ccfd0266383a13dd04110ae09ea146c07116d10a2e914878106d90a1e5dd89ce850b253c9ac42838216025a140c1fb05b509fe16491b714b109b638283232a6908ee11d826c84fb0c3c898853b001d09be187927f0a7e003a136c95712e2069c4bd423b939208ec5014177a85a1caa09dc13b13490566194866b0f1e056415c411d9e9a135408e8e3b05ea05da08ec07d1c06020478f807f1cba3d3416e811d0eae1e1c0bb82ef1eb64edc144907105b23b220bbc2d91489035e99b8176819f033c71c872501ad09a6334857504b30e8421a4253822e1bba0dcc639055607bc0dc425183e609ea123c68b25d908fe0fd93d0847b15547ba4231805238f210cc31323ed08462928ffa83cb0c3c4444155882605520e8c3c50bb64c8a0e6c4a503b6281a0e2c18f0f6906ee3368280836b179cab941b1a3ce025a0d7c695053d067e03f83ea83331b047b3419381ea0eda0c6c6cd05850176257805c831707fc523418785ae146a0c2c6131a71060e1879367237e003a0c0c2470ee9033e0678d5e82ff32945b0417b8cde51d41868eaf02ae0d440dd81030c460afa079c32d01e505e6532807082ef1c74337868f125623b4353417599c20ffc67141559d263a3c2008d1c8287174c426412780be151c4fe40058876001202fc10b00be046408b80e113e9017e093847f028614e402f4127824e27d20a1c1270286002c08989f48287049c4fa86770e4a3a52093c48d0286049c284810b0de620e440686c9012607ac43e8707139625ac334947d22ba2604a9089ae8287049c2848143091a042c04981eb0e0e26c44b789cf065619a450b41438cde049c28486f310721c948848142828b1c947134143933e25bc382832711ca08c44e741278a8627c208dc10b012504661dd8a3682270eec87340fd8cee04fa07dc1a3251103e6a0b860481e715e433687e281df018461a40dd81ba103c2028f5881bb100c6bf40d78692053a067c66f04325172060c7cb1d2d02fe0799552815b005c1e6409d9e5e3bfc1108d9281132fec65681a7151d021608684ab005207cc1284071840e000a035d28924ca08ac9a34067a81640443a6405fa0b60b640a5405590e64a92029ca6500050146186803b142101360458f7a808b161c2c48092807701145c78041078a011400182dd2092135403f808100e601f404180871bda35c478a8f491cae033c143803b00a238b47a8817f01de409201dd049008a2e3c02680030102021c78a82871ae201f46f680cf00fe395c0418f492a02014c99a84d500a200ec4a58d3d09ea13ec43d8f4d1e9e14bc0c14051aa0202fc05e8045171e1a5a026c083010e5404040894111d21a8469e40458082412426a83fb03ae011430683e917020b7402a804d00fe020403e8083010e37b46b88f151e923d1472b80cf293a118c3e4902d0eb6047471682ff1e760604686404d808a176c02081d726462e02022c0411b02472c05e83c4808341249819305077e018499a88930bc2255489e8041042a23ec4458487008a0c547e9836506ba03dc07a819e808b25542d18fd306290106981930511260efc030933512aa549489e403f807e01046cf82271d95010611682291a6500fe7998d6304563af201ad04f2606224c20b83bf0842234c01a80f52279) (ReplayFast.packedGroup 6 0x19c03a8451003a48940478249018e05342b094b70dbe1b8436e812b08ee251c0b38009014e02a46e486151be102a646c88c90662230a053cdf71bfa36ac27088a0811f1954033801d0e3a1a9c2378231283d00b6033808f003a019c047845100ee01d40538249280e092c05b80cb0052079c69591c7094e52a404b894708ee02a401686151a9a36ba054d42508a201dc7248e510436390a016c24b03ce01dc03d807500f236d4135844f0c124a5c01640a7811e1954033940d0fb5023e8868067298901c603a807b00f2375c065848108fa524c4a38df90426372a033c5832a1d00b649e8f651299000600085892a1d00266e68e050c2a37ea000c06f000200240858109273a01ec03a8079005a0f1c1e6844d08be3c146eb402d8e3e18048df88252a261bea004c10b273a19842c48001245e0024016816700ce023c8708070811f3c4404780a700ca2194155885e814f01d40ba8ce8811f01ec03a807924ae375c672886f0442372a038c07b00ea01e46ef8de319ba3744200865524ae3782033c07500f2216c466889511be237419482ab0fa209c2016c589000248bc9ce807700ea01e401681731b6236dc66b81bd0caa21bc0338daf044236ca016c009021245d2004c67927390006245871f0a923fcc2c4849707f604249ce85a702a645d400081650b9a157c0164001814e000405580a900ee01d403c81731b6236dc6dc8cd7201e19546d09257026200246da402d800202a403d80751bfe36f40168ce480df254c39083130c9e0c44145894700e2230a02fc06f0d7a462465e81170216017c0728d470ed23dbc2c2866f2b1628c202fc10b00de462465e8123092a023c02f848d01cd017e24a810b038e1af408b907d0e2e134c02f85f31d09023e24a810b231232f41a98bb31962023c6534123a31232f408b84cf01ff0a147a640e7800a3182037c2c90f2d007e00f802714b201ba072d2e32445037e01c81e481a307bc06f408f9516169c0708117011e0f6419d8bf6811f169c04180e1161200e4aca83270e0a045c50b86630cd22fdc6308145197500ce070810b029200cc6298149006631e4072933d012e17bc334879d0c820842019c033028e03940a48c090066025c1cf86410a420b8c379403381fe03940a4803317fa2ce404787311719023e2958149167210fc61e88eb0f1a2e32019c08f0c8200ca047c0e50bde1e72019c66901fe025c0708153010614ac402839d10961bcc92d80e7107220fc42084d5101a1f743e788070732363c220844508224ecc23280d10066023c89183e281ff025c0728149087e10bc375851f01fe048c5e58b230cd20af436a845b0de22f7441c87dd21f21102091c149085e2f5c2f784cb0c821e7207fc0e5085e1bac28f809702922f3c2ad8c79177e19a43208ffa81cb03fc2fb80e5029210bc5eb842f02462f82072c42f01ca03fc0a480e1179a042c5f18bd9028f190c26540ff81c2042c32180fe82471b4c6cb850f229503fe07280e7012e052436495090dde20e43f380ff055a048c38293ef168a310c62488e3094217c2091c149172903fe33484b920c20e847c740e7812e052419195090dde20e407381471739039e1918b9481cb10fc07280e70bee048c4df80fe828f19a412c41238cd210fc041925d24b6414441c8843074207ac3d187bb15d62d4433a926d173903fe2fb81490bde52041ec40e781c2042c072843f085e2fc45f084cb0c6a048a072c42f02922f5c0a480e5168a318492e88370f323c945ca40e5937e10fa041c0e701fe052407280830cd6093c2f782c903de414454586e5028e294430f85cf046625ba0a3c2c928ea016c083830d266643349fc40ff8cd6093c07380e101264abc08b81eb0329039e08580e581ce093c94b86eb01ce093c07f80e1087e039434788eb103204ce0ef954b26d1039e217824f0bde51d418681eb26660b24073866b049e03fc828861b2ae1039e04b866b01ce045c099947503d603fc19284930de6250c41c86b30fce1712099c0e727ba03fa091c9bf17ed03fe08b80970cd607bc28e40e7849e1bac21780e1087e19bc072868f11d62064867936903be042431940e5885e025c335814901ca07bc321851c81cb19ac19493db0bde2fac5ee8bd317e6132a041c1ef02a6038408b832d0cd6093c2f7851d01ce025c2b982c90106016c186933301fe03947ca40ff812e15b40709051022e1aac3778839101a17f41cb8d8b0c36329a073c0e1022e0cb4335851d0ae651d4073883910861eec06f8bf081cf1bbc3558bf1046627c2041c32d0cd6038408b851d012e4144ac580830dde03963678e86810715cc04b866b1072210c40687bb0bf2173c06f808317d5037e0ac906c8107011c1f64005800a07ac04180e10cd2045c07280df065a223a06fc083150e00140f5866901c215c406f40e5810628540708669000a07ac2bc80df94020762041cb03000a07ac6518bf51512069c155906d26961a42036c10b00ba00e4036900f0106133c09190a309fd020e036810b181a071a036c039062a01b47b7810b0072037a036c0e50216017401c80ff00da30a40708c3480db017495f8c0d010611bc24e80e700da19ec29b8251071655e2091c383257903fe02e81231cfa1d4c85b80ed01ce39d407f8d10824739fc0728dbb0216017401c922f07a6344409184d11cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b206fc0110706317c16480e50202037c27c93e881cb004407280f501bd039600880dd023e03941c183f30bb60b243608d29283a317c02d836b0bb61b0401c934d2af2039ea16888a81cb0e0c0248fba81bb00441c1819d004a50741c18c5f0592037406f84f90d8d037e69f80c902490376012802100260e0c16480dd099e0f347cf90f7061e48c42a840dd80420e0c16480dd01be042c02d8c17038e0fcc93883f081bf0e0c010801481bb0374009838318be0b24669830f0d8e13248de863b0799037601080130706317c16480df07e60834183830b01ba453a06fc0250042004c1c18c5f0592016c1c3830b060a33bc106830f07ea27f4919806107990376012802100260e0c62f82c907e60fc410693c5060e0f3418789fd1d660182056c1070fbd00560128013015a4bfa008c011071e0e3400a8027004600a416489dd0b2a0fda05ac0fd1815004662f82c9217643fc05a80dd00f2004405e820f29ce13e408f93e9258e187401585e3054a1564a5b4079859213d4275862129cd004603c90bb002211c418780df019a021c08e89550a4a14c44348c0d10d9037e85d90ff016a0b2409094e70c4248c206ec05b00f21a8c06e906b2859037602d80b521fe42ec62f82c901ba49dc10790e1121e539c4ae84fb2235037605a90bb059248c487f90bb08e20b2431094e702421d2205ac05b00f243fc85d830f18be0c7417782f1016a46bc35186a121aa00e49c28fb510e2066205ac07905de48bc44582d900f1004605890ff21760b2406e8025002212c4242861d01da02d405b80b101ee4f4cac29257213d037605890ff21760b2402d80dd0056165427c908f0701037603c82d901d602d405b80b121fe42ec03c830f0592016c08488f925764f4c24d80930aaa022497586851d1901e606e8c5f21fe42ec03c805b063a0afc164820d0c4200ac3eb810919fd037662f90ff217601e402d831d057e0b2494984f91fda0b6a03cc2c922be01e418140ab9b020a5a054cbf5183a2f82053c721193e25da04ed33f2419026e0d388a2812b07d433b93a7297a0ad4353408f83e60834121924080f701ec110822d1e0501ee40e8f3080f313e46944077835a31e203ad1e7257101ce36690c080e30ca414d406f865a0a6a033c29b197900360978911013a270406e8405184e26b2000c07100ce0004006883900de094c36889470bc61b4c039892926460182038c0710002003441c80ab00de094c355811700ea3b8449e4071913e0004006883900de094c36981170de624a401c80e480df003441c8067000255044a388c30daa3e0c37786430c8e24f447989bf01fa044c98f400d801a23243b680ab06462204055807700ea042c44681a302b5003603d806f00f2023c48280670cea01cc21981f303f2532c704948f22a2065c04a83e129f200342d28ecd00e23fac32e409580ce16f48a8408f920a019c634858100ce19d438d80730136511c04a407980de07b4000406f80ce023c2ee806f00f222641e18d79053a46e203cc1eb0f1e02ac03a807906520aac12e408f927a1e3c05580752432227a03dc00100f6029c047878f03d602a444f40a7814e0002054c0ab00ea01e4194826280f71f74054891880cf2534073807b0002022c8968067103e07ac41d880f01261bcc9158509050a0e5c07c90af01bd03e6000808b00f644b440f80ab06a6002c41d86f3050a142463a80e780f60004045894d225a207c41d880f0de648ac2848285072e0bec072c9190a52220206fc0011232148449b407b929a000405583530016022c06f881f1076094c379893d0da20a144a3807b0a1200048c98dc511e6149448c40df800202ac1a9800b01be251c072893d00f7000405583530016176c98295b30002022c055835300f601e480c8f1d1c9e48840a740e5800202ac1a9800b01be251c039867901ca173c49e930501f24c8478d937281cb000405583530016037c4a3807b00f2194c341893d0cf200040558353001601cc2ed9305257603e4478892f056e527a06fc001015601ec03c86d10bb2094c328893d1072199c07e876d113e24dc254912b111902ae46c80ab127a0cec392805b000207b4030849923ba07fc0508245279e157488640ab91b20004217811728ea07ac033894d0e4a0cec3378059120a3a5449b84cb123102a603d80750cd24592053c1ed1279023e030893c80df0184000406790fa45dc896401d8d3a0252000c06f11b2000400e889e80030004195807700ea01e41558067011e0984386815f0ee21ee4836406780ce0002047c7930f6e41b2000c0011119019e0d18880805b060c927401d91920004446801d043a24da00ec01d0646254c03b807500f215cc89591290ede1dac3f4903f06421adc016891911861c74848402d92a6000403988c3047e0c3c13f80de803b01bc46c40098d96271a000c95300de000400e830f001201dc03d80751bd2059c729401d9192002446c834900ee01ec03a832311860cc418f8e591be61e9c0b4881b0e3a47748bc893d225a2532004c067001200740ab93d0803b232444f88d9252e01dc4618331063e1e8c3d992ec801300242af807700f22364464801d0692230c1988e4c803b01dc03c830f1c950026004802d00ce01d403c889f02ce023c6ea801d0151023e46c807500f241d41558dd0803b0c3c6e94009805a) (ReplayFast.packedGroup 6 0x18ec2aa92eb1816291400084c51eee09d434f8878803f004433d8015245e4f44003805b009e01248ad81f5237a302c00f404f90b603f47b78d471852302c0498bc7197a29746038c1106560772024c9c1038e0a84442401580220874008867b06f6001c9eb8c29059248bc9e890f71382016c00a81c7054222148db82f5041a55e41b5855525d6012200ad22f002a083447886a111150056008867b06f6040c084955c80234f440088723002a001c98280451851012676a812e808b001c022401580221c8c38a93d1000e016c00a820301de30a40258bc715a206e465e4045809630d200ac05b02ee48bc44590112856221400a810b0af615549758c0b1489004691793d121ee001c4e0805b0092222c00886bb0dce1b9417c8893181606a48bc886b1fae04bc2668550802301249e8800710b6016c55180111abe243c8bc8c290ada01140338ad0808b0114025401180b6001c164922f111640448d7830b29da039c9e8942500224c140f493491852245c61a80930922012a008c00705924f4461a811700c21d446148c251072012c4068d4703a616840084049a7a2001c61a90f705ea48bc00389c100b6045c0308c29009e0a4c7eb80490259013e0038061185248bc08b90f705ea27042288ad31a9e07bc804812c8097020c569404983de2b4a01fc9c1038e0a847424027806e506c08592ea8003001c164805b05b64f444e0801f0aaa4bac0008a450c1a0bd4262812f038e05ac86b401f800e270416493d105b6016c01c810b0aa6144c0e38a4505ea04ba000c001000e270402d855525d6366c5228ceb009e018c17a82ef1e6204bc47080e9039606440c4823c802f001c6174011923618c456640078022001c00b830f003e169c013922f05b216dc43885c90d46012405a869902aa367406282dd111600fc17a82ef29a2259c000817d08da0a3c05787ab0ffe0d042cb83551c45012600f8d470dca007c013801710e216dc16c830f00221a640da862d0c520bd42f28fe70aa2042cabc809312a900be0f78cb6803f007c013c0070022095200fc017061e001c008805b0aa615540858039038e0b649178155002b02240308014802f001c008805b002e183c00f85370b9240f491e90a71062071433c810b02da00ba00fc04901fa001c00b80110c1e012400f810b004e119c2a84027a1ee011c0038011002e183c42c80268093007c08580070022005c30791890aa9009e37382c92126060200fc05b0f9643dc0038011002e183c2e385c110e2011c16480fd0d32384c67d9093017e303430d805e802f00f487b4007800e004402d80270dca005c00f82f52485007e2ed86e505924bf4164883d126613244638a97063a50b403f4017804e1b94a0e8011059206d400f883d0092021c00b401f804e004400382f50c5a4ec41c4941d0d421a7400f888a80933d146b8859901b9009e024800700220b2499b80271816012c08590c3078e1b9c17c8a12809700440039337004e0b244cd85c309a2012c3918491032652b483b86e7002d012e0088007266e009c4cd82c900961b9c17c86b48097170c41e92bd088e541a013c0f5009203f431d9083021e13241e09325024a1b9c27e93bd01620b3a00fc04b00a9005e41e957922e50056044823b01062a02003c01700220b2400386e5036a005441e801f283a016c024955f0216133cabc808100fa02c405d942d0386353c0978860803f20f49eb9173257a55e4340837a802b001c3728017059200540858109107a557a00ac0870092001c00b82c9260a170c08384c90b2900361078fc6800f0034267800d002e001c1878011059242342a886e7003e0c2c10980bd0029007e846805b063a005618785510dce155416480492142141c2dc917312fe4e82006c017000e0b2402d800d063a0bcc177801522e6357c4498d070d82041402493a1232a38c200ac61f0216016c18e86c1071201240839579239a44f41c494f100b6507495e845504f246bc445400d8022005c003830f0592007c18586370d760034a0e80152706224c6059402802b042c268801521c21caa00ad41d00b6070450f8c0b012627f40978c1721ba222a006c02100520054085889309a2507402d8c0b257a115488190e10019007e00382c905ee007c10980210052078c30f8014803f131400382f70092004400b830f059202f4149820b278e20f448b957929e20dac9c1953b00c21ca200bc2d9000f0b2402d80070dca4a4c182820d063a0b6c677801f002e1f7c2ff8fb108ce0bf200fc20d0dca507400882c919de005c3ef81d1270615449398f4c802f0b241af801e800f507400882c900b602b4182915f06021b84a89804b2396075c05e80b70196001c8498017004e245c871807919a627f408b80fe815b0b2405686e1060e40049e840ad859202b416d40dd880a3d32056c2c920020c1c373941d0022016c8478387000e46bc4744079899e1542003d41d050219ec60580070e363d146b884051e9a171c2a94017802e03f424e401181be0374008838300b602b403c831d0d4901e6008838300b60b2462f80dd01be03ac07283f3015a0c2c18280790c420c3c3eb80ed05a602040cf89550a62149443640ed87060fcc024955e81d702b41c18c5f0592012445340ad870642ec1c18c5f0592016c05680e581960e1c1f788ba815b0e0c97c83f30bb6)) (q (ReplayFast.packedGroup 6 0x35404885d705121d1c10440d181c2003442187bb1072045c08f80d101c204842bb8aea8243211c062800d10724a5c2f786c91042122c417411f97c215dc562811d801a20e48e98b84821f00cc0068839101a045c04991a71509041624680c48203125406240ff8cd2167207cc0330b123c4421f406780ce357a077c6eb01fa0a62076cae10aea2baa075c39b000d039e16e817919790396787859b0f363a441f240dfa40a144494340dd8e4a19ec924407f81be01fc64e8cad176e2fec4fe8c2301b9037e340813e81bb2dcc065c48d00010316000804481871b2ca1940958db6508a02ac2c9061a186a022c04500aa025205fcc5316662b82022c0b7008a00ca05ec6d9000d02de02d80bb021602da05dc05916d102de375805b000e275466488430f760c545b48bf513ea01649178065016e35b458188590aa902de27992ec810f19c411b8086816b0e7424a8006801f000400740af873e001a056c1ef2825027e82f930706860d14160800080b30b740708bf505ba038402c8731175d016616e800b013e0164052c4332985016616e80e115122dfc005809f0126016416e88eb0d1e08d413384f3175e56147c08f110f463f84651405985ba038462d800b00b2001204fc2dd01c232c204dc0750001021e0ef94e481030e843584071905e2082003c0710102493c00340718102209404091bf0002016c5e480070102308459b80af18521b2c03880d71866270433181ad04da2e2a038c2831842001c0408a5f015a15cc040885b0bde1b2c06b809b15a6021c038409b834e15cc04086dd0e3a42d4927850904fa4cb4609948729961682038d2911381001e617809b00e230cc2ec8007014a027c42d8001166e02bc61486cb0cc6208441687b3207e18e427281eb00b62f249368b8a80e3000402d8bc9015e30a43068b37040e01c400080b185b2014a038c3530002020400383490e3a384c058863900e2081c05a88ed1de902d671a8d2e8163000488f40af803e0202038c001166d001e040801f014a30a4003885b00e22b4a056c01f185102962b6809f010245ac04b8c210216575204fc09f01021c64a87409f80b62f24569866f18660294614809f171602048068c2f237e1f6204fc66f0e32020499580a500b630a43658aa30cc2216c99b911f069202bc3fd80ad102202c404f80b505562b1c56794fd045216ba05acab517722f140f785ae8163020438c932b00b61c54176810b1382209415081c71cf102be1418a52815b029461486cb00b62a8c330885b1f421c4c55a8bc52ac22dd2052c71925ae020204fcac905562f8204dc05b17920c8c5c5409580b600040054081800230d404082c6810f30cc3338ad28103020461a80010f39020661a805583da000402d860700a901fe8b4870e80f33f2c2d64063838e331a02ac0fd003e18ec000800b00c227cc0f5807900c60ca402a40638002018c57e8b09153e285410381a7038e39ba03cc001001627cc00f800117ee2cb418a8f5e80c718f43238acc80ab4ba415580632a8201544218a2701362d8a031cc2f194e2a2c295926080ab382c8379540803f007c38e80fd0cee25dc10c91eb0d7601fc301401f8e3a19dc031801f00aa03f4a05871d0cee02048b880790c4a290a040c0fd0e3a007c02a942d00ff07dc16c81c10e02107498c407da47a425203cc677083a182a00fc6770e3a007c8b882d90e01019e1a4814f27d9007e33b871d0d4e4cdc11b8a83003e222a031c60b0c061aec46240558cfe458c38e867f0bba025487481fb014a56fca788900809f0034061404bab6252f4009809f04a10126392867f03fa1c6a022c001087e19bc000915701c100fe03d890c807b000400882d900c100de0858a6c801b003400ac4950001003608b86f326b2094c36881170de60034653852f13f10036006829f0001003600a8039022e1bcc28482530da2009c295803d001a2c240418cb0804f328c00bc08315f9003625283e91bba003409091e70581005608b81610de5004695d86e521ee0eb400880870bb64e6c7cf4011a1ee005c013803b1e8a00dc008919307f618348278d7108ea4aec1dd841d0b664b747d88f49293a1f3439e801500fa249448a8ded0a22526a00ac0272576176c0da86e50029005e00b80278bb6009a01bc5db125e009e20a8e0c8023176c0088f4d083a383200bc5db036a1b94a8090e7002b4e6c8fe401180760a12003c05b1791000600a821d000e00040088016802b00440008007002a009c1588017806e045c00b403d809630a201bc007266e30d2013d337000e30d400a800700b60044415800103d6045c00b80fd18521eb425f81d8802b001c02d801110564cdc4e0885b002a03f41508027180a294c61a811727de0abc19e906d1791009e02d80071382004400a80fd0542071c00081f7266e216c9908017010e045cabc8bc715a230c460f855525d6025c3338ccd2521005e02d82d9007d005699b80071382016c6148c3515a630cc2e98233179100460038001266e18ec008803d002a009c8ab88592b1612443d68c2903d6016c61a9051003e50b434d801711e2245a00fc2d911d1005600393370aad004699b863b0002004442c93328023001c99b863b185201140858001004e302c08b8087006e4bac37282c911ce0b641c881d4800300449e8922f002a19ec00f88590216) (q (ReplayFast.packedGroup 6 0x328c027852f00550086062848d004200149748017012601346c0927d004e316c581882f15562a24a408cb127b202341038cca8043001400b8cb1001601444278093000a013410380b0800b005c0108031016e1254023802100ce00c40058085002e175440c8059000a2cfa042c06700621bac005801911d61a3c099404780161ab402340678062008400b848d016d014600b80ba808f002c3478046809b005c5b440478062008400b80bb0016178c33a8659086e555c11c891680630b24018403d802e001462d40318062226c0054031801600c42f186e50d8e12d411c808f007a5572018c00b0472178c37286c7018a023c0184045802e0404651403d821207e40494033844a35b2010c00b0d1e03148c9803d019d002e022803300160084062830d20b600ec0a54045804200cc022800b23d64ae2019c021009a00cc02386eb018a0184024808b05b22842024cb8103ae2e3a019c033009a019a019cdd9009a011c04b800b0042022c0308d810cee011402487250932501c02880850152199c4f18325163a00cc10380a11da6095c6e740a9812e37649748bb501160c9496c9060810b022c586809715662b84332804f10721b248a39249142901465848dd9012e022c028957113c501465828c5c809b002c023802101161bac02880c48017002c01081ed009a15b408292d9252e02a2026c0c5091a021401081ed018a011c0268a0103da002c96c80a9801a20e43648dd9104101360d8804c810b011c96f802100c2031403cc1030315011e07e8020806f11a40034021802e0084544808500f200dc010801729ba022c0548357008e10ec24680ad066a001a023c017127e024c743804705b20b5c47c86e721260a3465840ad98b60ce465140a9818a005ca6e808b050a00dc03c848d0042024c3648e870d9e1bb441d8b0301e6316a042c0370042005c5554079806e008400b8aab0116005c03c808529ba005c06d40858042005c8ef4079815a00de010808b002e2a2401b8c7f00f20a1464986d30dda20e43f3920513e901e60108037018a01e4042853d237a0b2450d4085802e008403c80b700161c9ca6580e4806f008403c8017127e0314042848d006d01e6045801719462a244fa81a50a5e1bcc4208807002e328c062848d2766316a015c841100e0eca010c101018a1234010801700322ebc005802b002e2fd40068839002e5374364832303562082015c0172559008600b8ca30216008433d81f30152034405f8583116a07e470482c90116005c3758097005603549d188b1273220f42c886e700f2153ca7681a10b6227d206ac385036500ae04b80210cf607cc05480d1017e160c45a81f91c120b240068841100e1bac24685ab26be16440159399071616343738a1881a3215c10282e0817f005c0858cec815303740054021818a02a4010801729ba022c08580970ffa005c25d8bae8043042c056800d10721bac00b94dd0d92025c676882112763a7439294751d5e0c34081933304020d4464f93eb004220042a7812511b6404c2d840ad818a02a62468ad88123005c651806d802e06b48368b0280cf1234022405f80161774022947700cd013695c8096806707fc03040178122129c04885f7006619a40488105002e17bc08b800d007220e440682c90216024c0f585f92322173c02691a100bd0136048810b020a00de16c80928067024408580e1020a005c019809f17ad00ce0198105172900ce191870506a6041404885ef0dd6005c0368033006e31946248663009a042c087403781223dbc00b4033812225641a98105012217bc375801700da00cc0068841100e02a42c88c4918a61454a218036815302a40f9811a81530034420880706a63124629810d0a2a139c95782cc8123005c048803310b20382048c00d1076045c3648091015207ac38380ad017e03443348101012e35743f140d1817e041462140bf815a02a408b800d107220340f58091020a03fc062800d17ae29b405f849518a502fe42088070a42241a056c0a9002e045c0068839101a07ac0488841100e041405680ff17ae273c2948859012e1ec462940ad81222f840568117001a20e405481eb0e0e041400b8c4311ca216463c40a9818a005c08280930c96024400688390fce20ec08b86c9059204240818495012e1b5c05f82690f2214b425e84c1093e17bc62480a9172a1b9c1918cf9218a1f8a05fc105022e024424a80970dae003441c8be118f22e7419188e5188502b61918b9c813305c46974091813e005a041c3f51f72530a018c099277d005e018801701a22c34337842f001a20e440681170bde0314a3a8eaf03d6265c3478b09232212344174031802e10bc0068839101a045c43e81eb28e9005e01880170b4e020c50a8031002e169c2f78005018a038400688430f76020c56285a7091a02fa018c0d1021602b46ec8031252e1b24048809716ca2082048cd4701a2042c0568dd900624a5c04840d18202020a056c7730106211c0828031252e042c04180918bde1b2441780ed104100c641c800d01f1005e00b80e1018a00c42468543012607ac679800d1072203408b82e70bf900c606280e101a200c4501811d091629ba018c0d10bde016494b8a1501c2003442187bb107e1e0c41c878f101a045c33581ef12364bb43fc906d055602b490c87070bf2099412f822f0062) (ReplayFast.packedGroup 6 0x19dc03c857b00e207ac7c8402580fe0094336800a80f3177431d8079112500960128044810f07d40fd84a9049901fe012804500c319a433280cf25ea0062012c06100960094067806f8cc601fc00c4061804a033c335800a804b021c030848d00b600044608025118201bc00c40258bba0092030c0610032199c19d848d000223040054087891a0392041c4331c72177432f829d23721822030c0fd05aa152c60c811f06c6020c000805b0c0e02140438349017e3bcc7ab820701da018208fc5dd0cc2458a012c4ad0049043e09e810f1db615a208ec13d0b2222f208dc1c701123a02089c5692622159206cc4ad28a101ae2e983a100d503261f48110814303cc993406f8cce002a02bc06f019d00e600c806d0285008e01180570072016c1a48085018a0c54917805d80ca359202bc0750142008c02e80cf017e042c02b870b00dd015e011805d020a12540858023019e02fc2e8848d00ba022c02b80c9072e0362064c5fb102a1eec0058047011241b202bc02300ae042c06d80cf017e1744246805d011623fc06c40578e4a015c03640a18a7200e47b4406f81b6002c037801c804714ec01c86df28c203242468023021a408c05040c9a4ea14ec01c86df28c212940508383019240aa050d2d30e2e547a011c0a1102e1b7c29d8039094a0434083946125aa1b1c1658187004648fa064c0c9208a50fa050d545102e1b7c29d8fb10df2176c38a8a210c0500e604d86e700721294086811b0eea51d406780390002042c25286e7021a046c054848d0116028c08985a7038e02840054113894a00e4373810d02360414000810b094a00e4373810d0236036c246808b020e0b242bf93e91b16173c1cb883d109a01b401880670225046e3ba93d082334a4406241178646011a089d4ab2729043e25984370ad10416017800a804b10cc2c087f30ad2158c0128150800f10140034101880e001a07fc40b000d0196032800681f318fc00340f38c8a001a078c40d000d03be293800681db0f54003407da16201f2073c6f504dd03862b980e0810f021c4f940e5803e18ea070c32b22910376000808481b7037424880da81bb00742bc804481b700c42b9801c81ab016c044403790aa00da04cc031008e03c400e404b80b65484025833b0089012e24a843b0096006435680d5098a126412080db01920aec33d809901ba51cc7039081032209ec07094850a8a0b6445240dd8096006424c80d50482036c064905f057619ec0f890f3125a063c13d80dd01c3248432b944a81bb0314a4285b1205e34ba04cc04b0032035412080db11ee0aec39281b706e60b6404c40dba0be0b0206ac48d0096006415d909d093223dc33d81712b61012e06e867b0932512c15d848d0c92012a068c50923e2049a002c00501cd033e0028cb680ff001403f402f800a00ba062c00513f90306002817e8113001404440bf800a32f205dc0050d5102de00288f48163001438440ad800a1eba055c005145502a6002859e814300140d7409f800a232a049c005110502460028366811f0014aac408b800a5522042c00527e1020600291c880e300149e6406d800a4c4a033c00512a901860028b5880bf00146464059800a2d0a028c00517a9013e0028b4e809b001457d4047800a2fea022c00518cd010e0028bb6807b001464e4031800a32b2015c0051911009e0028b1a8043001454e401d800a2a3a00cc005197d005e2b88523010100360028b7280172c3c002c00d03da0084006800b002e24fc00e8017008a009c63f85210b4e025c0028cb12a8220e43f3893f0042003400586750dd604240818e99097a188c649849f27d202ac14682d900320c5200ec01d0391003601e80170056073c0068021000a002c6588b69175e19bc398832517ea550439280b910724424018403d8056005c581402b8042002c247805f001b008400586eb0cde0034a8085dd112651ec247835b217a196c0a785831e360a8a006c021001619bc8ab802b0b1e23dc00688430f76005c5fa809113e900c600b86c925ca01c2015c017005624ec0e7800b0cde009c00688430f7620e401086c922ae025c41084ef094600c4336806d157d00c600b809117a100ae010800b0e4a3abca3a81bf02f5009e08580218042009c04f8101020a024c16c802700420b24005802b0862479c52c402b804e0084164800500561e841a5402b83da008416480170dd648c461d81c715020d3a013c101020a009c01e86eb0202009c08280930042045c062800b2a02177499181130c9a153c0e380c0804f0404005866f020a024c01081170dd60c348a2857f004e54042ee93231421009e2248021800a008406280270c7a28dc08c80ef19062a2c5b6839701fa27e4653862b290d009e01080fd004201840f58005001627cc0f685dd018a00ac5458a15150e289c4b782070a5e39040138839107e29dc04b87e70f063834246822f072e485c0a08dcf04b6450a015c02100161774062800500562d8c4c8804f0a5e20e43f38e0d02260e5ca438b5080570084002800b13e607b406286c9005626144f889f9040e013c41c8031091a273a015c0210016177400292e90dd6009c14c86ed10721f9c0158c79182a521a015c00525d200ac37640318876010ca3e808d1995009e005811301890086002800b002e008433a8b691512520402c89f510c6)))) (q (q (ReplayFast.packedGroup 6 0x443f801d002a00960058019a49e339a00ac001038e3a12003c00110fe0cbc0ef8003000e407c00c88e901c6417401294e100290096000887f044639d400ec1a519a900668dd905711f500560ef88e901c63a140d38b2c800f077c0848489237601a44744001800a141400089d9002a48bc66a8065001213cc0798d708003276400a8349000a00540008e370e3e006480d801d12ca001437e86dd1aca3ce400380ff1e6e4de479a401d8a0a001200cc001000a3c840168d810006088c79d4001800a1c7c000854927010006002802d000a000402d8349245e38dc1fb8f7f002f48bc000805b05d233540328d6880232f8403b813a801718e42794009803e001600480fd002e001403a809b0022008c18a85130049002600c8031002e007400880ab01b6033c00580450cd2001400480270d96023c2bf84a70056134c068811d0fe100ae0088017003a006406d80cf0d9602ac00580450cd2023c419877101120574013800b008a033c33480170032036c00880ab0d96023c002857f094e0e5c00483ab077a022442280850ff62044033813d022623440434019892a002600280090022008c000802b069203140078f3709c60172005c005091a00440118001018a003c917802b06920172004c0050216010c00c8045003a002c10e8011000a011c06786cb001602ac06d808f00c2208440187fb102200243b1802300ce00f404c80310112021426380c50a2e3fdc270802f027202fc05b8227232100be2539185258e55e2013c011008d002e01980190116004405480db019e00140238045003a002c082808d006a00e401380bf0ba2110c2fd931d084e204c1aa857f094e00ba01ac01d0016011404681050022011c06786cb016a022449a80110146018a019c0190116004405480db019e011c022801d001602340828033016a00c404491b30f661db407040338022011c0678039004e091c05f402f8ee218bc2b44027811a530c4758427046a1f840dd4019804e002c0138033003200bc06785d3002202a424680db01e60ee2019c0cf0066002c05287f9017d00ce407802f002202a406d80cf0d96561c005402f800a1234011806d014a02ea015c01101b9009e0138011011e033c365806f0022087404c40278022123406e4025802200140118553023500860068dc28023012c002805b00ea004400b808f00ae02fa00bc10b0009004600288d5000a016c2468019009601d408580db019e1b2c0568091094e47ac08385d3021a11e443b83ab07ce0e5421380711f9d00360638fe4800b0144035800d000a15140179475000a52342a7809f1c510036028806b005e1c94006895100060044002854f193e00cc5084011800a1512006c0050a8a001401780970096005c63c804d00be003425080cf2666004425e401780560014017804b001600f40068e99019e4ccc008c7eb10221fe402a80be801b00bc02d800500ce1c9433b81f70316004407a92c9018a153c64f8a1100660612002c02f23d600d4017804b000a51d49998800800b003401a802f0096016c00b8cfb019212340024017805e1c944a8805b017200148c69300800b00bc02580c5006a033c0f5872512a2000c01280c1000a013c0108017004d0036017805b05b60324002800c806b0314017805b0e4a00d424c848d008200ec02491eb23ba02fc0298fa3031605bc08180f701ea016413986110d4238ba02cc6771f4e16d40a7856a80a300ac028805880d727640174059805e016c24a8030802f0c9400b805880a30144039802e80a300bc02d8051018a148c2b7830d034a01e44df83e90032044419d80d9008a01ac0674079801a037c01e4051805e0144039c0c50a4600740258583067623dc1a680450032033c082934680a300bc02580bf018a148c2b78081034a002c19d8045011a058c3b7880f0fd21fe426080cf072e260a017c043005e01cc0678051005501ce46080cb00f1014603986cd005e087404b808f0cf600940288083010a045c416903f008e3e841538277008a1604006843313520d640f981f9021d020e03980830001021e05980be80a301cc02880af010712340224051803201cc366802f043a025c04780250106021408b8039264e07ac04393690d8a1afc148837d00a1020e039802f043a023c00080830646123402840838d9a025c0128082810f023c042809880f307ec6af807880e700bc043801900e64bd40674073810e006401785750d9a023c01283a1008e0c8c1388073106620443d487ed016602fc475823501263e0400640938bc6087400082c9137e1b94363854506fd021e023802f0876192403c80cf074215d4366821d011e0094191808390661fb414c84c080f319ec043402f808e01e404980830b0e03f439191a5001600bc155808f004a45e403f80711f21020e005808300da011c04b8025005600c43668118810701e4052800b012e011c03c8093017e020c067808f0535020e015800b012e19e401282d501624bac3d9818d072e020a058d47b05aa0354836407f9a8e025a03cc079015200940228047001600ac00e808d014601fc07e808920da1ecc03194b480ff01140468047055600ac01280cf005e02c44a4931d0f2a1abc0394079804a024c0228047001600ac2ba82ab0d9a01e4067802f016200ac012858300721ac4788829880f3019c005808f0126) (ReplayFast.packedGroup 6 0xe846ca87eb102202cc4fc808b1bb226844cf4005891a0002001c00300ba015c02f804300e235ea001c00900ba015c6cd8003001635ea001c05d00ae010a000c007007200949178003000a00240008061017200440328d748003011c0018001000b0024917801500e2002c037802d00ca362405c80610191000e004922f002a000c002801900e601bc016808101e6019468e8d89034a021c05c40198012011c00c80af002200f433c80bb000100660048025245e006403080b91aea3d5403280f3007900660028097011600240238001007a00ec03e80a0800f005400c8003000e002400280b90046437c01f8a43004a48bc00a801b1b221a4a011d22f002a01bc016808100ca3d0a003c019000600540048005011619e404b80290176001c011806f005a01d403280fa8047002400386cd1bb200a404b800100fa008c03b8079015e03cc43a40239bb200a404b8845124e27b2003c025002a01b4003802301e63a2200cc05300aa0064030804480330054029805500e219e405d89f900030024012922f00ca00640428001008203cc03b8d1280ab0154004801501f2023c057807f001203e40478015010a26443c289850b0201aa042c025245e0212047c025245e0054039808513e901fe037806501de01fc07d808780c201d202ac67901760032029c053010e002400a806d0146029402a80a7017a19a451d408780a648bc00a80090172021c005806f005a01946c44087801202e401280f9010e02bc7aa408781f200949178015011e081c043408f817200949178015131a2cfc03280eb1ae9014e00a8071004a48bc02980b70012019405680b9123e35d2029c01500e2009491780090172014c6ba806513f1014e07580c0807f014c047400f801e00fa041c00f0105008e0078022805b003c0164011801e004203fc00f00fd001e0078006819b003c06940bd801e02f2065c00f18f1025e00780968193003c2e140c7801e13a2062c00f26e103060078c54817f003c8de406d801e01b2027c04f29c502ee0278f9a8173003c1e34047801e011a022c00f008902de00789d6816b003c4ed40b1801e2622056c00f18f502ae0078aea8153003c64140a7801e310a052c00f16a1028e0078c7e813f003c6384055801e2e7201bc01d192500a60078509136a015402e4013801e222c10a801300520f3c01b409b8a32006a04cc01510a1025602d8040801b003c0064093801e011c28880488123003c04b8b691926328c0188c7f022a14449428fd48113003c6388b9d18462d42043cef50f02360400d408580ca35fa00cc065003100fe349803f010701bc0368523010100060418000804b005419b4003802a000402f85c9010e0224042802500061a648cc40038832014c0018f7081130184044408f88ea11c4001862c80a3016c0288c78811b160c035400d801a29da022c00d14e500b603680af00e5004602380af01d60112003c0070021002e003800a800b00b4002408b81ae0012044c0070a19021e00390a6810b001c858408381ce0012040c00710fd01f6003899280f3001c5264077800e2a0203ac007203d01ce00384f280e3001c673406f800e3352036c007116d01aea87800480d3001c3e54067800e4042031d36700090186998800480bf42d4002405d9fde001202dc549000901662a0800480af1b8400240558dbe0012029c6dd000901462a38004809f1c74002404d800e2f5a025c00714a101260038be6808f001c5f04045800e2f42021c0070691010600381c6807b001c4d5403b800e26ba01cc007136100d60038ac48067001c5964031800e2fd2017c00717f100ae0038bf6804f001c5f840258dee0012011c00d14e1008600380e900f9003e085800f004215fc25384d3075612342bf801f08f1003e011800e804300140118547001f003c000401fa2f6001200ed335000900660778d7a801b001c00a8b5117c2006463c800d13b6308c5ce4019801a13540008495001d005699b8004801b003463c8c71000a001c29f86df0e3e15f4256859b0a0100360038be1034e169c002800700020c3c6389335038e276c917833700ca22dc6894007800a0c4c0004003800a085c6d686c1223900060029337000a001c0008003003e20d48c385470d7e121c00691eb093225d40668cfb20a6063c2c18318800300149278337000248bc6b280151e6a03c479d401580020cdc00a8fa51e6d005619b8001245e35940808f3a800f000c0f0800d052a001c474400d8692000e00080031e76080c10f822305663afc80d8f208007000c532924f0009001e05380048003001400080070efe1c84197836f001a0db40748021000a005400387210b060cbc1b781650aca1af48fb4015800a001c02d801512b5005e630820716890036002800700b6256c00680158012151c8de89771fb625d4003400d8b0600140038721065e0dbc8898005000e000400a877f001a159a00ac005000e1c84197836f036e47ac160805a800f001499b8005003e001400c8005000e48bc279871d002a008c8ec88b719aa02bc0328d67078e19e47cd899a802b183400383f7002d001e002932f1142000443f832f000e00540858cd5291a22dc2888e990fca1fbc3cc8763004a007459681ad1d0a2c74889831a804b04547108e2d026a04dc0d68225170a0c5c04a401d804a001200ac005203e)) (q (ReplayFast.packedGroup 5 0x42007c001035a003400580090116018c04b8c2301be003c5598dd90185003e0468a3c801b000400580090116018c04b80b5001a031406580c3011a02aa004c00b002a00040048063003a02444fa400b80020024001800f002a004c5b48207002e2a2400e80370016018404680190f023604039809a8033000400480a318b615d400a8b6913ea04543668031160620bc00c805b1946073c948401980f638740338128802f0004004801516d227d405180310346037c01b40138002003c00a85d10c72004c0068019007200cc00b804b003a012493280df009a122c03440198002004c0078639002a007c4c88019001619ec103804f0035007e000800f0026003431c85d1002a02fc10a801f144e031c00e800b03462d6c9329205168a4cb42458b62803f000431c82070016006e00d8f0300b601a200dc00100163c0c04a8e6e803300544c887851309004e009800b8002007400c800b003e02d428589e6802f000401c801d0125004e000800f0c72174400b8013008e007403080491776013200bc001016a0074030828713cd004e007801b0042018431c85d1002a499400980170371008600c80ca8027000400e801310b2323c5dd8c52803718e42e881ad29ee000400a801d00c20224000801d011a004e5798bbb15c1003e0048001002a2db44fc80a9196200ac009801d001e018464b8c611b2a1f943cc951d1765004e00080a9005627e400a8b6d1516068c06f801d192d003e000801d0032325c284805f0152142c653400380020024001850900be005400d8021003a12340098d81001d008600a80428037005402180030a12017c00a8781001f0004004800f00360054001850900be007400f89f513f218e4154898b0a1602c200fc5a7019a148c04f400f8036169c00a80030132475c041800f0042344c2d48d7d03364112007c0010036169c00a80030132142402f801d2832003a00dc001003a000c0058019892a0002005c0cb191e14444f8400781022ea416286b929dd000e0008009000e000c02d805900160054048400b8002001c001805b00b2002c0248027003201a40238583011a018400f8035009a00bc0f7809c803300540198115008e037c09c804b0eba1f9c6ca80610099002e00580150002001c001805100b20222005c0010d96001c001805b012e01640058c8f035a00545ad8005189219a4008c26d1749002e000800300b6025c0038015000a002c1d08d9501f61f943f787990f761d8c0088b63144e06b4836808d153d004600080070006016c08a951d027206b45d4400b968a314c6118b94800f00040048003007201644f380b5094227d424689cf0cd2) (q (ReplayFast.packedGroup 2 0x27c45b18c8f19564d0425087030ba6001a002c001001a002c00a80090116018c04b801d000a26446078b7116b6030c54f806b000616045a2400380120044001400580020034005800901160074001800f13ce27ec00289cf002329a4115809c801f000400580090d96022c0318097003a06b40078c9b0cc6) (ReplayFast.packedGroup 1 0x4124000800b011600740318015000a011c01c8033009200bc0138003009a19e405d806901be012a002c001002a0024365800b01160074031800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31937 : (runProg 6 (evenMask 217) (s31937,get4 s31937 0) p31937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31937 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z4923 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨Z2605,Z7026,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5036,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5781,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2818 126),(R Z7449 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4540,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨Z2238,Z6766,Z2238,Z2238⟩,⟨(R (R Z3123 u116 116) u122 122),Z7627,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4780 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5516 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6856,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),Z4959,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,(R (R Z5692 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2655,(R Z7228 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z296,(R (R Z4252 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5222 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5841,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7492,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z538,Z4604,Z538,Z538⟩,⟨Z1472,Z5432,Z1472,Z1472⟩,⟨Z2254,Z6794,Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R Z7688 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z758,(R Z4826 u76 76),Z758,Z758⟩,⟨Z1729,(R Z5553 u93 93),Z1729,Z1729⟩,⟨Z2434,Z6901,Z2434,Z2434⟩,Z3589⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1053,Z4980,Z1053,Z1053⟩,⟨(R Z1945 u40 40),Z5715,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2680,Z7309,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4366 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5242,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u10 10),(R Z6021 u116 116),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2961 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z605,Z4696,Z605,Z605⟩,⟨(R Z1578 u63 63),Z5459,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2276,Z6814,Z2276,Z2276⟩,⟨Z3373,(R Z7750 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z804,(R (R (R Z4848 u63 63) u76 76) u127 127),Z804,Z804⟩,⟨Z1755,Z5592,Z1755,Z1755⟩,⟨(R u104 Z2491 104),Z6955,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3633⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z3984 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1100,Z5002,Z1100,Z1100⟩,⟨Z1975,(R (R Z5746 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2772,(R Z7401 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4478,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,(R (R Z5267 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2207,Z6723,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z7587,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4741 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1639,Z5492,Z1639,Z1639⟩,⟨(R u109 Z2339 109),(R Z6837 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3437,(R Z7801 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z851 65),(R Z4871 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5616 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z6985,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z4927,Z943,Z943⟩,⟨Z1832,(R (R Z5662 u63 63) u127 127),Z1832,Z1832⟩,⟨(R Z2611 u122 122),Z7185,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z262,Z4114,Z262,Z262⟩,⟨(R u7 Z1143 7),(R (R Z5046 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5788 u63 63) u127 127),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z2848 u56 56),(R Z7459 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4554,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1392,(R (R Z5306 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2242,Z6776,Z2242,Z2242⟩,⟨(R u62 Z3182 62),Z7634,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4803 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5525 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),(R Z6861 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),(R Z4966 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1893 u45 45),(R (R Z5697 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2660 u116 116),(R Z7253 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4326,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z1183 20),(R Z5226 u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2117 121),Z5848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),(R Z7499 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4619 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1515 62),Z5437,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2258,Z6798,Z2258,Z2258⟩,⟨Z3319,(R Z7703 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z775,(R Z4831 u76 76),Z775,Z775⟩,⟨Z1739,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1739,Z1739⟩,⟨Z2461,(R Z6915 u116 116),Z2461,Z2461⟩,Z3596⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3873,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1073 u93 93),Z4985,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 Z1952 104),(R (R Z5724 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2719,Z7331,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5248,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u74 Z2171 74),Z6049,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7562 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4708 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5466,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2285,Z6818,Z2285,Z2285⟩,⟨Z3382,(R (R Z7757 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z808,(R Z4853 u76 76),Z808,Z808⟩,⟨Z1760,(R (R Z5597 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u104 Z2498 104),Z6962,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4004 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z5008,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),(R Z7413 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4496,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),Z5275,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2214,(R Z6729 u116 116),Z2214,Z2214⟩,⟨(R Z3069 u127 127),(R Z7591 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z687,(R Z4746 u76 76),Z687,Z687⟩,⟨Z1651,(R (R Z5498 u63 63) u127 127),Z1651,Z1651⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6841 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3446,(R Z7817 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z859,(R Z4883 u76 76),Z859,Z859⟩,⟨Z1799,Z5632,Z1799,Z1799⟩,⟨(R u121 Z2550 121),(R Z6995 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z4932,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1839 u40 40),Z5670,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2620,Z7202,Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4200 u93 93),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5208 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5805,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 Z2854 120),Z7470,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z496,Z4570,Z496,Z496⟩,⟨Z1427,(R Z5418 u93 93),Z1427,Z1427⟩,⟨Z2246,(R Z6783 u28 28),Z2246,Z2246⟩,⟨(R u62 Z3193 62),(R Z7641 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5538 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4970 u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1903,Z5703,Z1903,Z1903⟩,⟨(R Z2664 u116 116),Z7262,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4334,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5233 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2125 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z7508,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z555,Z4656,Z555,Z555⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨Z2262,(R Z6804 u116 116),Z2262,Z2262⟩,⟨Z3339,(R Z7728 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z780,(R (R (R Z4837 u63 63) u76 76) u127 127),Z780,Z780⟩,⟨Z1744,(R Z5579 u93 93),Z1744,Z1744⟩,⟨(R (R Z2480 u40 40) u64 64),Z6920,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z4990 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1960,Z5736,Z1960,Z1960⟩,⟨Z2744,Z7352,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2180 74),(R Z6411 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3020 57),Z7571,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4730 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5472 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),Z6823,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3388,(R (R Z7768 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4859 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z5602,Z1764,Z1764⟩,⟨(R u57 Z2509 57),Z6971,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4022 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1121,Z5015,Z1121,Z1121⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5760 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2803 126),Z7423,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4510 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,Z5283,Z1373,Z1373⟩,⟨Z2222,Z6755,Z2222,Z2222⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4771 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1656 u94 94),(R (R Z5505 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2362 62),(R (R Z6846 u28 28) u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,Z7831,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z880 20),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1813,(R (R Z5637 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2566,Z7002,Z2566,Z2566⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z4953,Z969,Z969⟩,⟨(R u104 Z1849 104),Z5678,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2635,(R Z7217 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5812,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z7486 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨Z515,(R (R Z4587 u63 63) u127 127),Z515,Z515⟩,⟨Z1459,(R Z5425 u93 93),Z1459,Z1459⟩,⟨Z2250,Z6789,Z2250,Z2250⟩,⟨(R u126 Z3207 126),(R Z7658 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4819 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,(R Z5547 u93 93),Z1715,Z1715⟩,⟨(R (R Z2427 u45 45) u63 63),Z6878,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z4975 u93 93),Z1038,Z1038⟩,⟨Z1920,Z5710,Z1920,Z1920⟩,⟨(R u20 Z2670 20),(R Z7276 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z5237,Z1222,Z1222⟩,⟨Z2141,Z5864,Z2141,Z2141⟩,⟨(R u57 Z2948 57),Z7518,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4676,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1559,Z5454,Z1559,Z1559⟩,⟨Z2270,(R Z6808 u28 28),Z2270,Z2270⟩,⟨Z3353,(R Z7737 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z794,(R Z4842 u76 76),Z794,Z794⟩,⟨Z1751,Z5587,Z1751,Z1751⟩,⟨Z2486,Z6928,Z2486,Z2486⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨(R u104 Z1965 104),Z5741,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2766 u125 125),Z7364,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4467 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5262,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2196,Z6717,Z2196,Z2196⟩,⟨(R u57 Z3033 57),Z7579,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z667,(R Z4736 u76 76),Z667,Z667⟩,⟨(R (R Z1629 u28 28) u64 64),Z5479,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3425,(R Z7780 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R Z4866 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5608,Z1782,Z1782⟩,⟨(R u57 Z2518 57),Z6978,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4032 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),Z5022,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5773 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7444 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4518,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1377,Z5294,Z1377,Z1377⟩,⟨Z2230,Z6760,Z2230,Z2230⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7610 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4775 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5511 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2368 62),Z6850,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,(R Z7852 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1817,(R (R Z5649 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2582,Z7016,Z2582,Z2582⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z4924,Z917,Z917⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7032 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4062,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5037,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2057 104),(R (R Z5782 u63 63) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2825,(R Z7450 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4548,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1389,(R (R Z5302 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2239,Z6770,Z2239,Z2239⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7628 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4782 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6857,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z977 20),Z4960,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1862 104),Z5693,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2656,(R Z7246 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z297,(R Z4316 u93 93),Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5223 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2105 u45 45),(R (R Z5842 u63 63) u127 127),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7494,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4614,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1504 62),Z5433,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2255,Z6795,Z2255,Z2255⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7693 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z770,(R Z4827 u76 76),Z770,Z770⟩,⟨Z1734,(R Z5557 u93 93),Z1734,Z1734⟩,⟨(R u109 Z2440 109),Z6903,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,Z4981,Z1056,Z1056⟩,⟨Z1949,(R (R Z5716 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u20 Z2681 20),Z7319,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4367 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R u74 Z2166 74),(R Z6023 u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2962 121),Z7531,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,Z4702,Z620,Z620⟩,⟨Z1584,Z5462,Z1584,Z1584⟩,⟨Z2279,Z6815,Z2279,Z2279⟩,⟨Z3375,(R Z7751 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z805 u76 76),(R Z4849 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1757,Z5593,Z1757,Z1757⟩,⟨Z2493,(R Z6957 u116 116),Z2493,Z2493⟩,Z3642⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3998 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1101,Z5005,Z1101,Z1101⟩,⟨(R u7 Z1990 7),Z5748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z7407,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4486,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,Z5268,Z1361,Z1361⟩,⟨Z2210,Z6724,Z2210,Z2210⟩,⟨(R u121 Z3058 121),(R Z7588 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4742 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1640,(R (R Z5493 u63 63) u127 127),Z1640,Z1640⟩,⟨(R (R u109 Z2342 109) u125 125),Z6838,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3439,Z7812,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z853 65),(R Z4872 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5618,Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z6986,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,Z4928,Z954,Z954⟩,⟨Z1833,Z5663,Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7192 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z265,Z4116,Z265,Z265⟩,⟨(R u7 Z1146 7),(R (R Z5050 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2067 104),Z5796,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7461,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4564,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1393,Z5308,Z1393,Z1393⟩,⟨Z2243,Z6779,Z2243,Z2243⟩,⟨(R u62 Z3183 62),Z7636,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4804 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2391 126),Z6862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),(R Z4967 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1894,Z5698,Z1894,Z1894⟩,⟨(R Z2661 u116 116),(R Z7254 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4328,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),(R Z5229 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),(R (R Z5849 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z7500,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,(R (R Z4620 u63 63) u127 127),Z545,Z545⟩,⟨(R u62 Z1516 62),Z5438,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2259,Z6800,Z2259,Z2259⟩,⟨Z3327,(R Z7710 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z776,(R Z4832 u76 76),Z776,Z776⟩,⟨Z1740,(R Z5573 u93 93),Z1740,Z1740⟩,⟨(R (R Z2475 u40 40) u64 64),Z6916,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),Z4986,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 Z1954 104),Z5732,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2729,(R Z7333 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5252,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2173,Z6051,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7566 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u109 Z629 109),Z4716,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5467,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2289,(R Z6819 u28 28),Z2289,Z2289⟩,⟨Z3384,(R Z7763 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z809 u76 76),(R Z4855 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u104 Z2500 104),Z6965,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3649⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4008 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),Z7419,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4506,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1369,(R (R Z5276 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨Z3071,(R Z7593 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z689 74),(R Z4747 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1652,Z5501,Z1652,Z1652⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6842 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3451,Z7827,Z3451,Z3451⟩⟩,⟨⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨Z1802,Z5633,Z1802,Z1802⟩,⟨(R u121 Z2551 121),(R Z6997 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1844 u40 40),(R (R Z5671 u63 63) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2623,Z7203,Z2623,Z2623⟩⟩,⟨⟨Z270,Z4206,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5209,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5806 u63 63) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 Z2855 120),(R Z7472 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z499,Z4582,Z499,Z499⟩,⟨(R u90 Z1433 90),(R Z5420 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2247,Z6784,Z2247,Z2247⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7648 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4813 u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5540 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2423 u45 45),(R Z6867 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4972 u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u109 Z1905 109),(R (R Z5704 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2665,Z7265,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1210,Z1210⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5858,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2945 57),(R Z7510 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z564,Z4668,Z564,Z564⟩,⟨Z1555,Z5449,Z1555,Z1555⟩,⟨Z2264,Z6805,Z2264,Z2264⟩,⟨Z3341,(R Z7732 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z782,(R Z4838 u76 76),Z782,Z782⟩,⟨Z1746,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1746,Z1746⟩,⟨(R u104 Z2482 104),Z6921,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u104 Z1961 104),(R (R Z5737 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2745,(R Z7356 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1316 90),(R (R Z5257 u63 63) u127 127),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2183 u122 122),(R Z6453 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3021 57),(R Z7576 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R (R Z4731 u63 63) u127 127),Z652,Z652⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R Z2293 u76 76),Z6825,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z827 1),(R Z4861 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩⟩,⟨⟨⟨Z194,(R Z4024 u76 76),Z194,Z194⟩,⟨(R Z1123 u94 94),Z5016,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5768,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2806 126),Z7430,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4511 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1374,(R (R Z5284 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2223,Z6756,Z2223,Z2223⟩,⟨(R (R Z3097 u28 28) u64 64),Z7601,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4772 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1658 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2364 62),(R Z6847 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,(R Z7838 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z895 90),(R Z4892 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1814,Z5638,Z1814,Z1814⟩,⟨Z2570,Z7003,Z2570,Z2570⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),Z4955,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1851 104),(R (R Z5679 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2637,Z7220,Z2637,Z2637⟩⟩,⟨⟨Z293,Z4232,Z293,Z293⟩,⟨(R u71 Z1169 71),Z5218,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5813 u63 63) u127 127),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 Z2908 120),Z7489,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z518,Z4594,Z518,Z518⟩,⟨Z1461,(R Z5429 u93 93),Z1461,Z1461⟩,⟨Z2251,Z6790,Z2251,Z2251⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7672,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4820 u76 76) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5549 u93 93),Z1723,Z1723⟩,⟨(R u109 Z2428 109),(R Z6879 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3860,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1041,(R Z4977 u93 93),Z1041,Z1041⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨Z2674,(R Z7288 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z4352,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z5238,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2157,(R (R Z5865 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u121 Z2955 121),(R Z7520 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4688,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1564,Z5455,Z1564,Z1564⟩,⟨Z2271,Z6809,Z2271,Z2271⟩,⟨Z3355,(R (R Z7739 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z798,(R Z4843 u76 76),Z798,Z798⟩,⟨Z1752,Z5588,Z1752,Z1752⟩,⟨Z2487,(R Z6936 u28 28),Z2487,Z2487⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1090,Z4997,Z1090,Z1090⟩,⟨(R u104 Z1966 104),(R (R Z5742 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2767 u125 125),Z7367,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4470,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5263,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z7581,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z673 u10 10),(R (R Z4737 u76 76) u93 93),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5480 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u109 Z2328 109),Z6831,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R Z7792 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5610,Z1787,Z1787⟩,⟨(R u121 Z2535 121),(R Z6980 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4036 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),Z5023,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7445 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4528,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1378,Z5296,Z1378,Z1378⟩,⟨Z2233,Z6761,Z2233,Z2233⟩,⟨(R (R Z3119 u116 116) u122 122),Z7614,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4777 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5512 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2370 u45 45),Z6852,(R Z2370 u45 45),(R Z2370 u45 45)⟩,Z3472⟩,⟨⟨(R u90 Z908 90),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1818,(R (R Z5652 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2585,Z7019,Z2585,Z2585⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),Z4925,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1827,Z5659,Z1827,Z1827⟩,⟨(R (R Z2608 u116 116) u122 122),Z7035,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z247,Z4074,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5038,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5784,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z2837,(R (R Z7451 u28 28) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4551 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1390,Z5303,Z1390,Z1390⟩,⟨Z2240,Z6772,Z2240,Z2240⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7632 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),Z6859,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),Z4961,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1868 u116 116),Z5694,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2658,(R Z7248 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z298,Z4318,Z298,Z298⟩,⟨Z1177,(R Z5224 u93 93),Z1177,Z1177⟩,⟨(R u121 Z2112 121),Z5845,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7495,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4616,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1509 62),Z5434,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,(R Z6796 u28 28),Z2256,Z2256⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z771,(R Z4828 u76 76),Z771,Z771⟩,⟨Z1735,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1735,Z1735⟩,⟨(R Z2452 u127 127),Z6904,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),Z4982,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1950 u40 40),Z5718,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u20 Z2682 20),Z7321,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4416 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5246 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,Z6041,Z2167,Z2167⟩,⟨(R u121 Z2963 121),Z7535,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4704,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1585,(R (R Z5463 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2280,(R Z6816 u116 116),Z2280,Z2280⟩,⟨Z3376,(R (R Z7752 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z806 u76 76),(R Z4850 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1758,Z5594,Z1758,Z1758⟩,⟨(R u104 Z2495 104),Z6960,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3999 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1102,Z5006,Z1102,Z1102⟩,⟨(R u7 Z1992 7),(R (R Z5749 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2780 62),(R Z7409 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4488,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,Z6725,Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R Z7589 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4744 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1649,Z5495,Z1649,Z1649⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6839 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3441,(R Z7813 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),(R Z4874 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,Z5619,Z1793,Z1793⟩,⟨(R u121 Z2547 121),Z6988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z4930,Z958,Z958⟩,⟨Z1834,Z5665,Z1834,Z1834⟩,⟨Z2613,Z7199,Z2613,Z2613⟩⟩,⟨⟨Z267,(R (R Z4119 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5053 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5800,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7464,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4566,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u90 Z1421 90),(R (R Z5309 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2244,Z6780,Z2244,Z2244⟩,⟨(R u62 Z3191 62),Z7637,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4807 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5532 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2393 126),Z6863,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),(R Z4968 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1897 u45 45),Z5700,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2662 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4330,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1194 20),(R Z5230 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5852 u63 63) u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2940 57),Z7501,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z551,Z4652,Z551,Z551⟩,⟨(R u62 Z1520 62),(R (R Z5442 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2260,Z6802,Z2260,Z2260⟩,⟨Z3328,Z7714,Z3328,Z3328⟩⟩,⟨⟨Z777,(R Z4833 u76 76),Z777,Z777⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨(R Z2477 u64 64),Z6918,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R Z1075 u93 93),Z4987,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨Z2735,Z7334,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z4423,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5253,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u74 Z2175 74),Z6333,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7567,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4719 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5468,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2290 u76 76),Z6820,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3385,(R (R Z7764 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z810 u76 76),(R Z4857 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1762,Z5599,Z1762,Z1762⟩,⟨Z2503,Z6968,Z2503,Z2503⟩,Z3651⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4012 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,(R (R Z5011 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5756,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2792 62),Z7420,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4508,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1370,Z5278,Z1370,Z1370⟩,⟨Z2219,Z6752,Z2219,Z2219⟩,⟨(R Z3092 u64 64),(R Z7594 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u74 Z691 74),(R Z4749 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1654 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2348,(R Z6844 u28 28),Z2348,Z2348⟩,⟨Z3452,(R Z7828 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z868 20),(R Z4885 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1805,Z5634,Z1805,Z1805⟩,⟨Z2556,(R (R Z6999 u28 28) u116 116),Z2556,Z2556⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z4936 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1845 104),Z5673,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2632,(R Z7213 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z288,Z4207,Z288,Z288⟩,⟨(R u71 Z1163 71),Z5211,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5809,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 Z2858 120),Z7483,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z503,Z4584,Z503,Z503⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5421 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2248,Z6785,Z2248,Z2248⟩,⟨(R u126 Z3201 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4815 u76 76) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1706,Z1706⟩,⟨(R (R Z2425 u45 45) u63 63),Z6868,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z4973 u93 93),Z1023,Z1023⟩,⟨(R u109 Z1908 109),(R (R Z5707 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2668,(R Z7270 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),Z4344,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z5235,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5859 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2946 57),(R Z7512 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4670 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1556,Z5450,Z1556,Z1556⟩,⟨Z2267,Z6806,Z2267,Z2267⟩,⟨Z3351,(R Z7733 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z783,(R Z4839 u76 76),Z783,Z783⟩,⟨Z1749,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1749,Z1749⟩,⟨Z2484,Z6925,Z2484,Z2484⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z4992,Z1082,Z1082⟩,⟨(R u104 Z1962 104),Z5738,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2755,(R Z7358 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),Z4464,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5258,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2189,Z6714,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z7577,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,(R (R Z4732 u63 63) u127 127),Z654,Z654⟩,⟨Z1614,Z5475,Z1614,Z1614⟩,⟨(R Z2294 u76 76),Z6826,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3422,(R Z7774 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z833,(R Z4862 u76 76),Z833,Z833⟩,⟨Z1773,Z5606,Z1773,Z1773⟩,⟨(R u57 Z2515 57),Z6973,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),Z5019,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5769,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2807 126),(R Z7434 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4514,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨Z2224,Z6757,Z2224,Z2224⟩,⟨Z3107,(R Z7603 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z705,(R Z4773 u76 76),Z705,Z705⟩,⟨Z1659,(R Z5509 u93 93),Z1659,Z1659⟩,⟨(R u62 Z2365 62),Z6848,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R Z7849 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z897,(R (R (R Z4893 u63 63) u76 76) u127 127),Z897,Z897⟩,⟨Z1815,(R (R Z5642 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2576,(R Z7007 u116 116),Z2576,Z2576⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z4956,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1855 104),Z5688,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2651,Z7223,Z2651,Z2651⟩⟩,⟨⟨Z294,Z4248,Z294,Z294⟩,⟨(R u71 Z1171 71),Z5220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2078 104),(R (R Z5816 u63 63) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z7490,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z519,Z4598,Z519,Z519⟩,⟨Z1469,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1469,Z1469⟩,⟨Z2252,(R Z6791 u116 116),Z2252,Z2252⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7676 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4824 u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1724,Z1724⟩,⟨(R u109 Z2429 109),(R Z6881 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1044,Z1044⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R u20 Z2675 20),(R Z7290 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4362,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z5240,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2159 u10 10),(R (R Z5868 u63 63) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u121 Z2956 121),Z7521,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R (R Z4691 u63 63) u127 127),Z599,Z599⟩,⟨Z1565,Z5457,Z1565,Z1565⟩,⟨Z2273,Z6810,Z2273,Z2273⟩,⟨Z3359,(R Z7741 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z799,(R Z4844 u76 76),Z799,Z799⟩,⟨Z1753,Z5589,Z1753,Z1753⟩,⟨(R u104 Z2488 104),Z6940,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1097,Z5000,Z1097,Z1097⟩,⟨Z1968,Z5743,Z1968,Z1968⟩,⟨(R Z2769 u125 125),(R Z7393 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4471,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5264,Z1341,Z1341⟩,⟨Z2200,Z6720,Z2200,Z2200⟩,⟨(R u121 Z3046 121),Z7584,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4738 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1637,Z5488,Z1637,Z1637⟩,⟨(R u109 Z2330 109),Z6832,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3433,Z7799,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z847 65),(R Z4869 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5612,Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z6983,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5027,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5777,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2815 126),(R Z7446 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4530,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R (R Z5297 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2236,(R Z6762 u116 116),Z2236,Z2236⟩,⟨(R Z3120 u122 122),Z7615,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4778 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5514 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6853,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3477⟩,⟨⟨Z909,(R (R (R Z4903 u63 63) u76 76) u127 127),Z909,Z909⟩,⟨Z1820,Z5653,Z1820,Z1820⟩,⟨Z2586,Z7021,Z2586,Z2586⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),Z4926,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R (R Z2610 u116 116) u122 122),Z7179,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z261,Z4086,Z261,Z261⟩,⟨(R u7 Z1141 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5785 u63 63) u127 127),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z2838,(R Z7452 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4552 u63 63) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1391,Z5305,Z1391,Z1391⟩,⟨Z2241,Z6773,Z2241,Z2241⟩,⟨(R u62 Z3181 62),(R Z7633 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4801 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5523 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z6860,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R (R Z4965 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨Z2659,(R Z7250 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),Z4320,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5225 u93 93),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5846 u63 63) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7497,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4618 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1510 62),Z5436,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2257,Z6797,Z2257,Z2257⟩,⟨(R u126 Z3306 126),Z7701,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z774,(R Z4829 u76 76),Z774,Z774⟩,⟨Z1736,(R Z5568 u93 93),Z1736,Z1736⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,Z3594⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3868,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1072,Z4984,Z1072,Z1072⟩,⟨(R u104 Z1951 104),Z5723,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u20 Z2686 20),(R Z7322 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),Z5247,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u74 Z2169 74),Z6043,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7537 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4707 u63 63) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1600 u93 93),Z5464,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2282,Z6817,Z2282,Z2282⟩,⟨Z3378,(R Z7753 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z807 u76 76),(R Z4852 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1759,Z5596,Z1759,Z1759⟩,⟨(R u104 Z2497 104),(R Z6961 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3645⟩⟩,⟨⟨⟨Z163,(R Z4002 u76 76),Z163,Z163⟩,⟨Z1103,Z5007,Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2781 62),Z7412,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4490,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1364 u28 28),Z5273,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z6728,Z2213,Z2213⟩,⟨(R u121 Z3060 121),(R Z7590 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4745 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1650,Z5497,Z1650,Z1650⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6840 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3443,(R Z7815 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R (R Z5624 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u121 Z2548 121),(R Z6990 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z4931,Z961,Z961⟩,⟨Z1838,Z5667,Z1838,Z1838⟩,⟨Z2619,(R Z7200 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z268,(R (R Z4120 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2069 104),(R (R Z5801 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u120 Z2852 120),(R Z7466 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4568,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u90 Z1424 90),(R (R Z5312 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2245,Z6782,Z2245,Z2245⟩,⟨(R u62 Z3192 62),Z7639,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4811 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5537 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),Z6865,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4969 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u109 Z1902 109),(R (R Z5701 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2663 u116 116),(R Z7256 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4332,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,(R Z5231 u93 93),Z1196,Z1196⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2942 57),Z7503,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z553,Z4654,Z553,Z553⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨Z2261,Z6803,Z2261,Z2261⟩,⟨Z3337,(R Z7716 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z779,(R Z4834 u76 76),Z779,Z779⟩,⟨Z1743,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1743,Z1743⟩,⟨(R (R Z2479 u40 40) u64 64),Z6919,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨Z2741,(R Z7341 u116 116),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z335 7),Z4434,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5254,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u74 Z2177 74),(R Z6343 u116 116),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4729 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1604 u127 127),Z5471,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2291 u76 76),Z6822,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3386,(R (R Z7766 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5601,Z1763,Z1763⟩,⟨Z2507,(R Z6969 u116 116),Z2507,Z2507⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4014 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5759,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7421 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4509 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5279,Z1372,Z1372⟩,⟨Z2221,(R Z6754 u28 28),Z2221,Z2221⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7595 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z693,(R (R (R Z4750 u63 63) u76 76) u127 127),Z693,Z693⟩,⟨(R Z1655 u94 94),Z5504,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2360 62),(R Z6845 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z7830 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z877 20),(R Z4887 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1808,Z5636,Z1808,Z1808⟩,⟨Z2560,Z7001,Z2560,Z2560⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z4952 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,Z5674,Z1848,Z1848⟩,⟨Z2634,Z7215,Z2634,Z2634⟩⟩,⟨⟨Z290,Z4208,Z290,Z290⟩,⟨(R u71 Z1165 71),Z5212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2074 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2877 u127 127),(R Z7484 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z514,(R (R Z4586 u63 63) u127 127),Z514,Z514⟩,⟨Z1458,(R Z5422 u93 93),Z1458,Z1458⟩,⟨Z2249,Z6786,Z2249,Z2249⟩,⟨(R u126 Z3202 126),Z7652,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4816 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5544 u93 93),Z1712,Z1712⟩,⟨(R Z2426 u63 63),Z6871,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z4974 u93 93),Z1032,Z1032⟩,⟨(R u109 Z1914 109),Z5708,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2669,Z7274,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),Z4348,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),Z5236,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,(R (R Z5862 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7513,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4671 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1558,(R (R Z5453 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2269,Z6807,Z2269,Z2269⟩,⟨Z3352,(R Z7734 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z787,(R Z4840 u76 76),Z787,Z787⟩,⟨Z1750,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1750,Z1750⟩,⟨(R u104 Z2485 104),Z6926,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1084,Z4995,Z1084,Z1084⟩,⟨(R u104 Z1963 104),Z5739,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2761,(R (R Z7360 u28 28) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4466 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5261,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2194,Z6715,Z2194,Z2194⟩,⟨(R u57 Z3032 57),(R Z7578 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z656,(R Z4734 u76 76),Z656,Z656⟩,⟨(R (R Z1628 u28 28) u64 64),Z5476,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2323 109),(R Z6829 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,Z7778,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R Z4863 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R (R Z5607 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u57 Z2516 57),Z6976,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5020 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z5772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7442 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4516,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨Z3116,Z7605,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z707 7),(R Z4774 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5510 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2367 62),Z6849,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,(R Z7851 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u90 Z899 90),(R Z4896 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1816,(R (R Z5646 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2581,Z7008,Z2581,Z2581⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),Z4957,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1857 104),Z5691,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2652,Z7224,Z2652,Z2652⟩⟩,⟨⟨Z295,(R (R Z4251 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u120 Z2913 120),(R Z7491 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z535,Z4602,Z535,Z535⟩,⟨Z1470,Z5431,Z1470,Z1470⟩,⟨Z2253,Z6793,Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R Z7683 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z754,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z754,Z754⟩,⟨Z1726,(R Z5552 u93 93),Z1726,Z1726⟩,⟨Z2432,(R Z6883 u116 116),Z2432,Z2432⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,Z4979,Z1046,Z1046⟩,⟨Z1942,Z5713,Z1942,Z1942⟩,⟨(R u20 Z2676 20),Z7308,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4364,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z5241,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2161 u10 10),(R (R Z5871 u63 63) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2957 121),(R Z7522 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z602,(R (R Z4692 u63 63) u127 127),Z602,Z602⟩,⟨Z1574,Z5458,Z1574,Z1574⟩,⟨Z2274,Z6811,Z2274,Z2274⟩,⟨Z3372,(R Z7744 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z800,(R Z4847 u76 76),Z800,Z800⟩,⟨Z1754,Z5591,Z1754,Z1754⟩,⟨(R u104 Z2489 104),Z6950,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3632⟩⟩,⟨⟨⟨Z141,(R Z3983 u76 76),Z141,Z141⟩,⟨Z1098,(R (R Z5001 u63 63) u127 127),Z1098,Z1098⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R Z2770 u125 125),Z7398,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4475,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,Z5266,Z1355,Z1355⟩,⟨Z2206,Z6722,Z2206,Z2206⟩,⟨(R u121 Z3047 121),(R Z7586 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z676,(R Z4739 u76 76),Z676,Z676⟩,⟨Z1638,Z5489,Z1638,Z1638⟩,⟨(R u109 Z2336 109),Z6835,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3434,Z7800,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z849 65),(R Z4870 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5615,Z1789,Z1789⟩,⟨(R u121 Z2541 121),Z6984,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2816 126),(R Z7447 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4532,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5299,Z1384,Z1384⟩,⟨Z2237,Z6763,Z2237,Z2237⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7616 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4779 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R Z5515 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6854 u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3505⟩,⟨⟨(R u90 Z910 90),Z4922,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1821,Z5656,Z1821,Z1821⟩,⟨Z2596,Z7023,Z2596,Z2596⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31937 ok31937)
