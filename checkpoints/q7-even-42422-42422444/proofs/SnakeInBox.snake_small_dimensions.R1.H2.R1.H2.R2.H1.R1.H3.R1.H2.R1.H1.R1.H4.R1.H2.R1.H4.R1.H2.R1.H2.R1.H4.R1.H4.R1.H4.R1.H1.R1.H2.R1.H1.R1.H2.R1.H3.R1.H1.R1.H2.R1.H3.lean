import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s20393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080956277062582312) (lf 155653) (lf 155653)) (node (lf 35738356244535) (lf 1116998269160849472) (lf 35738356244535) (lf 35738356244535)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999)) (lf 11543756844)) (node (node (lf 14563860629) (lf 1053936879261270060) (lf 14563860629) (lf 14563860629)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577650871) (lf 8781442895090918227990) (lf 16577650871) (lf 16577650871)) (lf 126457528238156)) (node (node (lf 126456052383911) (lf 8265006136212335362102) (lf 126456052383911) (lf 126456052383911)) (node (lf 122609976533143) (lf 1130517865746268182) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260711) (lf 96764002959402) (lf 3260711) (lf 3260711)) (lf 7822239228152575868956)) (node (node (lf 62126769446953) (lf 1053944574500356154) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772459235) (lf 138003608223818) (lf 15772459235) (lf 15772459235)) (lf 3441009) (lf 7527046293573482151976))) (node (node (node (lf 319495) (lf 6863008545114027376684) (lf 319495) (lf 319495)) (node (lf 1581121) (lf 1117010363385823304) (lf 1581121) (lf 1581121)) (node (lf 62129856913489) (lf 4966268940) (lf 62129856913489) (lf 62129856913489)) (lf 102266795671606)) (node (node (lf 1286173) (lf 7527136372163099492404) (lf 1286173) (lf 1286173)) (node (lf 5436465223) (lf 9150666047623862812768) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 999903577189629978) (lf 3162371) (lf 3162371)) (lf 15435874394)) (node (node (lf 92919941079177) (lf 918834385582129206) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526426865737) (lf 1130500274499485732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359035) (lf 7305766433879904206896) (lf 3359035) (lf 3359035)) (lf 8265006121918684200988)) (node (node (lf 12282405043) (lf 1008911876090298432) (lf 12282405043) (lf 12282405043)) (node (lf 108203214782563847118798918) (lf 855758700151930888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3416479) (lf 8486313014205142695976))) (node (node (node (lf 253969) (lf 8412580083304722071596) (lf 253969) (lf 253969)) (node (lf 15302492357) (lf 8486457149184428113996) (lf 15302492357) (lf 15302492357)) (node (lf 2007219) (lf 96764002959372) (lf 2007219) (lf 2007219)) (lf 112162668904506)) (node (node (lf 2617548835) (lf 7822338320538517733428) (lf 2617548835) (lf 2617548835)) (node (lf 101553901350691461298487312) (lf 1130507969201946632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195149) (lf 90166933143588) (lf 3195149) (lf 3195149)) (lf 136354877866086)) (node (node (lf 10994736874783114616866) (lf 963870384271835190) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 52232909840411) (lf 138000520839210) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457353) (lf 972881980096708670) (lf 3457353) (lf 3457353)) (lf 8486421093999130017820)) (node (node (lf 34638307581975) (lf 8265096213702441074752) (lf 34638307581975) (lf 34638307581975)) (node (lf 62129454243881) (lf 74769609474056) (lf 62129454243881) (lf 62129454243881)) (lf 123155772080156) (lf 837761895707918376))) (node (node (node (lf 1220629) (lf 8486466138791496826924) (lf 1220629) (lf 1220629)) (node (lf 15436792007) (lf 8855401042256591503444) (lf 15436792007) (lf 15436792007)) (node (lf 2023543) (lf 855765298027413524) (lf 2023543) (lf 2023543)) (lf 128655746220096)) (node (node (lf 98967590600869) (lf 8855446060660679245876) (lf 98967590600869) (lf 98967590600869)) (node (lf 5973385237) (lf 16844931084) (lf 5973385237) (lf 5973385237)) (node (lf 3211543) (lf 8781442903887011250214) (lf 3211543) (lf 3211543)) (lf 8855193845887406506012)) (node (node (lf 3288719399) (lf 1053942376819408950) (lf 3288719399) (lf 3288719399)) (node (lf 105785658228184424664121374) (lf 1130534360165761072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424613) (lf 1026906483659063324)) (node (node (lf 4362510377) (lf 105561572720704) (lf 4362510377) (lf 4362510377)) (node (lf 1630363545429098570) (lf 7969741112153366380552) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 128654135607336) (lf 1035920280117641256)))) (node (node (node (node (lf 286739) (lf 8486529186987256873000) (lf 286739) (lf 286739)) (node (lf 69823350956087) (lf 1080976068271767624) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129856897071) (lf 891787497976676360) (lf 62129856897071) (lf 62129856897071)) (lf 12080185396)) (node (node (lf 1777813) (lf 819754093060210740) (lf 1777813) (lf 1777813)) (node (lf 12175328519692063703115) (lf 1035951066443415642) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1693419988264484952) (lf 91264431472666) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 14227816532)) (node (node (lf 3288670247) (lf 9150449851752004452406) (lf 3288670247) (lf 3288670247)) (node (lf 9076770979996205891734) (lf 137999849668634) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 104460584468522) (lf 3195179) (lf 3195179)) (lf 8412535038512355262492)) (node (node (lf 106114751766697) (lf 1026922978078392378) (lf 106114751766697) (lf 106114751766697)) (node (lf 1603338648727339076) (lf 138002668781648) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391859) (lf 8412490009113151242280))) (node (node (node (lf 9740205138888510980100) (lf 7822239236948668891180) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953567408) (lf 8456454216) (lf 12953567408) (lf 12953567408)) (node (lf 1657386792662138928) (lf 90166933094412) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 116560447045686)) (node (node (lf 1286292) (lf 8265006135112823734324) (lf 1286292) (lf 1286292)) (node (lf 6375989323) (lf 1053968765098475622) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 6979928090) (lf 3252619) (lf 3252619)) (lf 16643981402)) (node (node (lf 792726454291169416) (lf 954863182601158710) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 136904298930391) (lf 1130534359360454692) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162431) (lf 882802288954474544) (lf 3162431) (lf 3162431)) (lf 8855301932278463594524)) (node (node (lf 3557187605) (lf 1080969471201968192) (lf 3557187605) (lf 3557187605)) (node (lf 1108016365720846534) (lf 6124985639985762959368) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441023) (lf 7084369471799921393704))) (node (node (node (lf 647199) (lf 918828887084433452) (lf 647199) (lf 647199)) (node (lf 56630151028807) (lf 954875279644983372) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 104460584468492) (lf 2023603) (lf 2023603)) (lf 128655343566906)) (node (node (lf 1351717) (lf 7896161325630509187124) (lf 1351717) (lf 1351717)) (node (lf 15034097868) (lf 1130525561388253192) (lf 15034097868) (lf 15034097868)) (node (lf 3162383) (lf 792723701350400036) (lf 3162383) (lf 3162383)) (lf 136355146301546)) (node (node (lf 26941055131685) (lf 1053942375477100598) (lf 26941055131685) (lf 26941055131685)) (node (lf 745501) (lf 138002668585002) (lf 745501) (lf 745501)) (node (lf 3260747) (lf 1071965570347909190) (lf 3260747) (lf 3260747)) (lf 918820094346887196)) (node (node (lf 855784546461073558) (lf 8855392024062220468288) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66528037642341) (lf 74771756957704) (lf 66528037642341) (lf 66528037642341)) (lf 136349911810076) (lf 7527136365566029725736))) (node (node (node (lf 14295474325) (lf 1116987273641672748) (lf 14295474325) (lf 14295474325)) (node (lf 57729796874311) (lf 1026937269984641108) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147447) (lf 972858890352525332) (lf 8121147447) (lf 8121147447)) (lf 13690830920)) (node (node (lf 125356406571173) (lf 7084387493895012302902) (lf 125356406571173) (lf 125356406571173)) (node (lf 1098995421161226388) (lf 16442523660) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326231) (lf 891803992664358950) (lf 3326231) (lf 3326231)) (lf 8264916049926136627228)) (node (node (lf 4228243499) (lf 864793389076840506) (lf 4228243499) (lf 4228243499)) (node (lf 1843297) (lf 1130522266477199422) (lf 1843297) (lf 1843297)) (lf 3424615) (lf 1116978477548650524)) (node (node (lf 1405158271735988264) (lf 8855446067257749012544) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 137454793089250) (lf 792708304429465608) (lf 137454793089250) (lf 137454793089250)) (lf 98967589650476) (lf 918826689000734760)))) (node (node (node (node (lf 872488965) (lf 1053934680238014504) (lf 872488965) (lf 872488965)) (node (lf 69823216705567) (lf 1053958868151468104) (lf 69823216705567) (lf 69823216705567)) (node (lf 132507192090855) (lf 999873890375778312) (lf 132507192090855) (lf 132507192090855)) (lf 12080332852)) (node (node (lf 32437539397651) (lf 819754094268170292) (lf 32437539397651) (lf 32437539397651)) (node (lf 44535388921869) (lf 123153758814298) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056427) (lf 4966400026) (lf 2056427) (lf 2056427)) (lf 14228111444)) (node (node (lf 57727112241161) (lf 100061598515254) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332287348821) (lf 138001997414426) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375405) (lf 936857579513495594) (lf 3375405) (lf 3375405)) (lf 7822257242551085383708)) (node (node (lf 105564995944616) (lf 8855491099955487916090) (lf 105564995944616) (lf 105564995944616)) (node (lf 1099008066820260004) (lf 138003205652568) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375481) (lf 9150359772062875484200))) (node (node (node (lf 1376393) (lf 7084387488397454164012) (lf 1376393) (lf 1376393)) (node (lf 1613893) (lf 1117015860944044104) (lf 1613893) (lf 1613893)) (node (lf 132507057660081) (lf 108856349114380) (lf 132507057660081) (lf 132507057660081)) (lf 125356540198966)) (node (node (lf 4228112407) (lf 864790092957876276) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 1080992561886003306) (lf 7449862223) (lf 7449862223)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567)) (lf 15033417824)) (node (node (lf 32438747504683) (lf 8634031089679745056822) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101272277) (lf 1130512369261789222) (lf 15101272277) (lf 15101272277)) (node (lf 3522881) (lf 972874283515314224) (lf 3522881) (lf 3522881)) (lf 963856087936204828)) (node (node (lf 134152566751380) (lf 7896125303430559924288) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108016365720617126) (lf 675614713715015688) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 94568469331996) (lf 7896026211044618059816))) (node (node (node (lf 3288473613) (lf 1035922479140896812) (lf 3288473613) (lf 3288473613)) (node (lf 56630687948871) (lf 1117004865827717196) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859795) (lf 999917870841004044) (lf 1859795) (lf 1859795)) (lf 12885491776)) (node (node (lf 55528894341157) (lf 9150539922645040398388) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 137998775795724) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 999889284209819684) (lf 3293455) (lf 3293455)) (lf 6346436651858344083484)) (node (node (lf 1351106279510458404) (lf 8412724203990356328502) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 696397) (lf 138004682096682) (lf 696397) (lf 696397)) (node (lf 3244369) (lf 130849266532426) (lf 3244369) (lf 3244369)) (lf 8412670146501176623132)) (node (node (lf 1107989974220062870) (lf 8265105220901695832128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 57731139051561) (lf 7010501413119470108680) (lf 57731139051561) (lf 57731139051561)) (lf 100066832859176) (lf 8265006128515753967656))) (node (node (node (lf 1237015) (lf 8855464070661142249516) (lf 1237015) (lf 1237015)) (node (lf 57729259986953) (lf 8486511196778003169364) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798679) (lf 738672807227195414) (lf 7986798679) (lf 7986798679)) (lf 15301640264)) (node (node (lf 88859811084653856798556166) (lf 8412553067204515938358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232775721031) (lf 1130500273425743892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277083) (lf 91266445033510) (lf 3277083) (lf 3277083)) (lf 7822230220953321111580)) (node (node (lf 7449600047) (lf 1053944574500208698) (lf 7449600047) (lf 7449600047)) (node (lf 15101272273) (lf 138001997447238) (lf 15101272273) (lf 15101272273)) (lf 3359083) (lf 8855446047466539712540)) (node (node (lf 32439015923739) (lf 8634112159970596012096) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906726093) (lf 999873890375516168) (lf 15906726093) (lf 15906726093)) (lf 864785690750451719) (lf 8265096200508301541416)))) (node (node (node (node (lf 2483200005) (lf 6862999537914772619308) (lf 2483200005) (lf 2483200005)) (node (lf 105565935583414) (lf 117653784674376) (lf 105565935583414) (lf 105565935583414)) (node (lf 16108085482) (lf 8781650052977196253192) (lf 16108085482) (lf 16108085482)) (lf 128654940913716)) (node (node (lf 10404224882845128286226) (lf 7084387492795500675124) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 13960323268) (lf 1080992560946430042) (lf 13960323268) (lf 13960323268)) (node (lf 69826438225983) (lf 1071953475719790618) (lf 69826438225983) (lf 69826438225983)) (lf 136353804124246)) (node (node (lf 7046832169) (lf 1080963973643829302) (lf 7046832169) (lf 7046832169)) (node (lf 66526963769431) (lf 138003608223770) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244337) (lf 118753161986090) (lf 3244337) (lf 3244337)) (lf 7527136358968959959068)) (node (node (lf 131954281685160) (lf 1080966173606936634) (lf 131954281685160) (lf 131954281685160)) (node (lf 61029942616103) (lf 138004682096744) (lf 61029942616103) (lf 61029942616103)) (lf 3473785) (lf 7527082322370501181480))) (node (node (node (lf 9887652997286160605188) (lf 837764097147093036) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 55531042086981) (lf 1117024657037197384) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506990543024) (lf 130849266024460) (lf 132506990543024) (lf 132506990543024)) (lf 136351656640566)) (node (node (lf 1843357) (lf 1035926877187407924) (lf 1843357) (lf 1843357)) (node (lf 53331750395977) (lf 137997836304392) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 855774093314965540) (lf 3227913) (lf 3227913)) (lf 136354743648356)) (node (node (lf 58827831877675) (lf 963870381855916086) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376087627) (lf 1130522264866586662) (lf 6376087627) (lf 6376087627)) (node (lf 3227975) (lf 8191246185913173721150) (lf 3227975) (lf 3227975)) (lf 7896125283639350624284)) (node (node (lf 3691405351) (lf 9150503900445091135552) (lf 3691405351) (lf 3691405351)) (node (lf 57731273498697) (lf 7969669054559328321544) (lf 57731273498697) (lf 57731273498697)) (lf 10469572636) (lf 9150404808059149271080))) (node (node (node (lf 5436219409) (lf 8486421102795223040044) (lf 5436219409) (lf 5436219409)) (node (lf 98531217821735768159698950) (lf 1035940072937799756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 747678906970325012) (lf 2040053) (lf 2040053)) (lf 12885639232)) (node (node (lf 99517413531813) (lf 1053941275965472820) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107586627) (lf 16844668940) (lf 6107586627) (lf 6107586627)) (node (lf 3227925) (lf 1071947978161602598) (lf 3227925) (lf 3227925)) (lf 756690504137375772)) (node (node (lf 129754184655012) (lf 1008906380545622070) (lf 129754184655012) (lf 129754184655012)) (node (lf 53332690034775) (lf 1130517867491098672) (lf 53332690034775) (lf 53332690034775)) (lf 3318163) (lf 9150539909450900865052)) (node (node (lf 8120623157) (lf 1008911876090445888) (lf 8120623157) (lf 8120623157)) (node (lf 66527500509225) (lf 7010510420318724866056) (lf 66527500509225) (lf 66527500509225)) (lf 112161460944936) (lf 954855485617012776))) (node (node (node (lf 14429905047) (lf 8855473077860397006892) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745161) (lf 1035944470984310868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130775) (lf 891795194289405974) (lf 16712130775) (lf 16712130775)) (lf 16643981384)) (node (node (lf 127005875314855) (lf 7527136373262611120182) (lf 127005875314855) (lf 127005875314855)) (node (lf 122610110881991) (lf 1130500273559961622) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309861) (lf 855780690384781354) (lf 3309861) (lf 3309861)) (lf 9150395794262824747036)) (node (node (lf 35737416605737) (lf 954865381624414266) (lf 35737416605737) (lf 35737416605737)) (node (lf 7181475939) (lf 138001997692998) (lf 7181475939) (lf 7181475939)) (lf 3539307) (lf 8634112140179386712092)) (node (node (lf 137451705688242) (lf 9150639008433912496192) (lf 137451705688242) (lf 137451705688242)) (node (lf 16175177901) (lf 792708308187611144) (lf 16175177901) (lf 16175177901)) (lf 126455380754476) (lf 954855488435683368))))) (node (node (node (node (node (lf 286725) (lf 1116985074618417192) (lf 286725) (lf 286725)) (node (lf 35738356244527) (lf 954875276826345544) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129856929895) (lf 7674728314962298044424) (lf 62129856929895) (lf 62129856929895)) (lf 100067638165556)) (node (node (lf 1237129) (lf 9150666019036560490540) (lf 1237129) (lf 1237129)) (node (lf 58829979639883) (lf 1008923972731666518) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 855766397539041302) (lf 2039929) (lf 2039929)) (lf 131955086458956)) (node (node (lf 15436529831) (lf 8412580088802280210486) (lf 15436529831) (lf 15436529831)) (node (lf 9076798002144061571270) (lf 1130525562327777302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309863) (lf 1071953475719790634) (lf 3309863) (lf 3309863)) (lf 7896026204447548293148)) (node (node (lf 91880723694654925561987088) (lf 1080966172667232314) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15772475619) (lf 16845176906) (lf 15772475619) (lf 15772475619)) (lf 3457393) (lf 7895981175048344272936))) (node (node (node (lf 581639) (lf 7084369473998944649260) (lf 581639) (lf 581639)) (node (lf 4362592305) (lf 117656200593480) (lf 4362592305) (lf 4362592305)) (node (lf 62129856913457) (lf 130849265893388) (lf 62129856913457) (lf 62129856913457)) (lf 105565330604086)) (node (node (lf 15944730714125) (lf 7822284277342989189172) (lf 15944730714125) (lf 15944730714125)) (node (lf 6376005711) (lf 1053967665586847844) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 1071961172301299738) (lf 3187075) (lf 3187075)) (lf 128649974726663)) (node (node (lf 97318121824393) (lf 8265060179407863906358) (lf 97318121824393) (lf 97318121824393)) (node (lf 66526963769417) (lf 1130507971080994852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391803) (lf 855780691190202416) (lf 3391803) (lf 3391803)) (lf 8412580074508629049372)) (node (node (lf 12550840499) (lf 1026926274868215872) (lf 12550840499) (lf 12550840499)) (node (lf 108203214782563847118798886) (lf 74771756843016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359103) (lf 8633886966795087544360))) (node (node (node (lf 385041) (lf 8633941012189639344172) (lf 385041) (lf 385041)) (node (lf 15302557893) (lf 8634031101774372962380) (lf 15302557893) (lf 15302557893)) (node (lf 2056439) (lf 1071953475719790604) (lf 2056439) (lf 2056439)) (lf 12482986042)) (node (node (lf 2885984291) (lf 918833286070501428) (lf 2885984291) (lf 2885984291)) (node (lf 101553901350691461298454544) (lf 1130512367248523272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244301) (lf 1071946878649974820) (lf 3244301) (lf 3244301)) (lf 15436071014)) (node (node (lf 10994736881380318609451) (lf 1008906378532306998) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 794715) (lf 138001460477994) (lf 794715) (lf 794715)) (node (lf 3490121) (lf 8781650082664010203198) (lf 3490121) (lf 3490121)) (lf 8633995046589074866204)) (node (node (lf 93696104730988573316399126) (lf 8412670166292385923136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66527500755017) (lf 855758700152045576) (lf 66527500755017) (lf 66527500755017)) (lf 125354795368476) (lf 8855274917277769089064))) (node (node (node (lf 10182836931262867980292) (lf 1008900880974168108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15436792007) (lf 9150548947436481200212) (lf 15436792007) (lf 15436792007)) (node (lf 8523817079) (lf 7969849205141493235732) (lf 8523817079) (lf 8523817079)) (lf 131954281152576)) (node (node (lf 1026919682631073957) (lf 9150593965840568942644) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119311307415701) (lf 138002668584972) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 855775193632063526) (lf 3227927) (lf 3227927)) (lf 9150341751067296202780)) (node (node (lf 4228259887) (lf 1116992771602710582) (lf 4228259887) (lf 4228259887)) (node (lf 15034212566) (lf 1130512370872401982) (lf 15034212566) (lf 15034212566)) (lf 3457381) (lf 1035913683048022044)) (node (node (lf 8120705077) (lf 8412724209487914467392) (lf 8120705077) (lf 8120705077)) (node (lf 1630363545429098538) (lf 8191102041038283653128) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 131952670539816) (lf 1080956277062434856)))) (node (node (node (node (lf 548883) (lf 8855473075661373751336) (lf 548883) (lf 548883)) (node (lf 69823350956063) (lf 963886874261880904) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826438324327) (lf 8191246156226359771144) (lf 69826438324327) (lf 69826438324327)) (lf 112162266251316)) (node (node (lf 1777801) (lf 7527091336166825705524) (lf 1777801) (lf 1777801)) (node (lf 12175328519692063694914) (lf 1053965465221333082) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712122612) (lf 96760244813850) (lf 16712122612) (lf 16712122612)) (lf 123159530176596)) (node (node (lf 26940786663433) (lf 864791192469504054) (lf 26940786663433) (lf 26940786663433)) (node (lf 9076798002144061472918) (lf 16844668954) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244331) (lf 1071961172301299754) (lf 3244331) (lf 3244331)) (lf 8633895967397272535068)) (node (node (lf 132503030833321) (lf 8634112156672061128762) (lf 132503030833321) (lf 132503030833321)) (node (lf 1603338648727339044) (lf 1130534362313244752) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473779) (lf 8486276985408123666472))) (node (node (node (lf 79791760605864921497911300) (lf 819749696221659180) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4765294659) (lf 1035951066443415624) (lf 4765294659) (lf 4765294659)) (node (lf 1657386792259289136) (lf 91264431472652) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 117659958689846)) (node (node (lf 2080595991) (lf 8412580087702768582708) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 9150666050922397696102) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 130849266286618) (lf 3293443) (lf 3293443)) (lf 1032282)) (node (node (lf 92919873962120) (lf 8265096208204882935862) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101272279) (lf 137999849701414) (lf 15101272279) (lf 15101272279)) (node (lf 3211583) (lf 8781541988576371720240) (lf 3211583) (lf 3211583)) (lf 9150449837458353291292)) (node (node (lf 3557072917) (lf 1116998268757803072) (lf 3557072917) (lf 3557072917)) (node (lf 1108016365720846502) (lf 666607516607741960) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473791) (lf 819747495990444072))) (node (node (node (lf 647215) (lf 954857684640268332) (lf 647215) (lf 647215)) (node (lf 56630687899719) (lf 963882476483821644) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 108856617779212) (lf 2056419) (lf 2056419)) (lf 131953878499386)) (node (node (lf 55528894275619) (lf 954862083089530932) (lf 55528894275619) (lf 55528894275619)) (node (lf 16107839692) (lf 134699302060040) (lf 16107839692) (lf 16107839692)) (node (lf 3211535) (lf 8781442902787499622436) (lf 3211535) (lf 3211535)) (lf 15704506474)) (node (node (lf 26941055131661) (lf 1080963973643976758) (lf 26941055131661) (lf 26941055131661)) (node (lf 794709) (lf 138003205521450) (lf 794709) (lf 794709)) (node (lf 3342667) (lf 8191327255104513048646) (lf 3342667) (lf 3342667)) (lf 7896161312436369653788)) (node (node (lf 1107989974220161190) (lf 9150539929242110165056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 62129454227529) (lf 999873890375385096) (lf 62129454227529) (lf 62129454227529)) (lf 10470015004) (lf 7822284270745919422504))) (node (node (node (lf 14295670933) (lf 8412724198492798189612) (lf 14295670933) (lf 14295670933)) (node (lf 44535120453641) (lf 1080980466318393428) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800679) (lf 855766396733440022) (lf 8523800679) (lf 8523800679)) (lf 14227767368)) (node (node (lf 1368103) (lf 837769591081353270) (lf 1368103) (lf 1368103)) (node (lf 1098997070629994644) (lf 16845176844) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162395) (lf 936839987327483942) (lf 3162395) (lf 3162395)) (lf 6715425576528734748700)) (node (node (lf 7449468971) (lf 8412580091001303466042) (lf 7449468971) (lf 7449468971)) (node (lf 123710025179345) (lf 1130525565012131902) (lf 123710025179345) (lf 123710025179345)) (lf 3457383) (lf 85770363420700)) (node (node (lf 1405189058732671016) (lf 9150593972437638709312) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 137454927306978) (lf 855758700152176648) (lf 137454927306978) (lf 137454927306978)) (lf 100067101294636) (lf 9150503887250951602216)))) (node (node (node (node (lf 1409359877) (lf 9150666016837537234984) (lf 1409359877) (lf 1409359877)) (node (lf 96111964126363120197550110) (lf 1080980466318344264) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131957436268774) (lf 74773770616840) (lf 131957436268774) (lf 131957436268774)) (lf 123157382692916)) (node (node (lf 50031738724379) (lf 8264961099116549947444) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336231399437) (lf 1053968763756265562) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056379) (lf 130849266024474) (lf 2056379) (lf 2056379)) (lf 123159664394326)) (node (node (lf 3288670245) (lf 1008906378532159542) (lf 3288670245) (lf 3288670245)) (node (lf 48934106603593) (lf 16844931098) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522861) (lf 972886377069330474) (lf 3522861) (lf 3522861)) (lf 837755298638151708)) (node (node (lf 1080969475564863656) (lf 9150639005135377612858) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1099008066820014244) (lf 1130534362850115672) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408249) (lf 774711503340535848))) (node (node (node (lf 42334217707533) (lf 7527109346167288709164) (lf 42334217707533) (lf 42334217707533)) (node (lf 46734412128323) (lf 123153758814280) (lf 46734412128323) (lf 46734412128323)) (node (lf 132507124990160) (lf 4966400012) (lf 132507124990160) (lf 132507124990160)) (lf 126456051843126)) (node (node (lf 6375596055) (lf 954862082686779444) (lf 6375596055) (lf 6375596055)) (node (lf 1712209) (lf 1117021358905032810) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 747687703063347236) (lf 3383707) (lf 3383707)) (lf 126459138850916)) (node (node (lf 58827026571307) (lf 8855392018564662329398) (lf 58827026571307) (lf 58827026571307)) (node (lf 16711885013) (lf 134701315080230) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 999895881279586352) (lf 3547567) (lf 3547567)) (lf 1008892084880998428)) (node (node (lf 1098977826827436180) (lf 918839883140268096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076870067985174806694) (lf 7010438362724686807048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100066027552796) (lf 819747497198403624))) (node (node (node (lf 5435957261) (lf 1053936877918814252) (lf 5435957261) (lf 5435957261)) (node (lf 98530627489893313900199942) (lf 112158642487372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 118754235842572) (lf 1859763) (lf 1859763)) (lf 112163071557696)) (node (node (lf 55528894275589) (lf 8265105214304626065460) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107603027) (lf 16844537868) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 855775192826593318) (lf 3326223) (lf 3326223)) (lf 6641584557038233780252)) (node (node (lf 1351106279510458380) (lf 8486511180285328752694) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 696349) (lf 1130507971886301232) (lf 696349) (lf 696349)) (node (lf 3342673) (lf 999917871512141912) (lf 3342673) (lf 3342673)) (lf 8486457122796149047324)) (node (node (lf 9076653868811560468630) (lf 8486466149786613104704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642313) (lf 8191093033839028895752) (lf 66528037642313) (lf 66528037642313)) (lf 102265856147496) (lf 8486367057400671240232))) (node (node (node (lf 10256632915856606773254) (lf 9150611975841031946284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57730333810761) (lf 8855446078252865290324) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798647) (lf 747680006481952790) (lf 7986798647) (lf 7986798647)) (lf 15435874376)) (node (node (lf 88859811120682653817520134) (lf 8633913996089433210934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106488855) (lf 137998775828502) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 1071947978161864742) (lf 3293467) (lf 3293467)) (lf 810733700873879580)) (node (node (lf 1450033) (lf 102263037689914) (lf 1450033) (lf 1450033)) (node (lf 123709958062288) (lf 1130517868967493702) (lf 123709958062288) (lf 123709958062288)) (lf 3391851) (lf 9150593952646429409308)) (node (node (lf 1414164371814629418) (lf 8855473088855513284672) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15906726061) (lf 1071931485487185928) (lf 15906726061) (lf 15906726061)) (lf 105564659515436) (lf 8486457129393218813992)))) (node (node (node (node (lf 4630814725) (lf 7084360466799689891884) (lf 4630814725) (lf 4630814725)) (node (lf 12886466746) (lf 1008923970718318664) (lf 12886466746) (lf 12886466746)) (node (lf 16108085478) (lf 81368826675212) (lf 16108085478) (lf 16108085478)) (lf 131953475846196)) (node (node (lf 10404368998033204142098) (lf 837768492777685044) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15839396045) (lf 128651317035098) (lf 15839396045) (lf 15839396045)) (node (lf 1720444884563640414) (lf 891817184522125338) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 14362329174)) (node (node (lf 57727649128457) (lf 1116992771199664182) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526426882121) (lf 16845176858) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391797) (lf 6979928106) (lf 3391797) (lf 3391797)) (lf 7822284264148849655836)) (node (node (lf 1466419) (lf 954868679756546112) (lf 1466419) (lf 1466419)) (node (lf 65427989127207) (lf 675614712372756488) (lf 65427989127207) (lf 65427989127207)) (lf 3506553) (lf 7822230227550390878248))) (node (node (node (lf 9887797112474236461060) (lf 864785691287486508) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 125908377247941) (lf 954875277229064268) (lf 125908377247941) (lf 125908377247941)) (node (lf 811059) (lf 855780690384781324) (lf 811059) (lf 811059)) (lf 12214845494)) (node (node (lf 15101075613) (lf 1080962874132201524) (lf 15101075613) (lf 15101075613)) (node (lf 62127843418185) (lf 1130494775062216712) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293449) (lf 891802890870800420) (lf 3293449) (lf 3293449)) (lf 15301853284)) (node (node (lf 58827831894059) (lf 8265105215404137693238) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376087579) (lf 1130525563401519142) (lf 6376087579) (lf 6376087579)) (node (lf 3260743) (lf 104460584566846) (lf 3260743) (lf 3260743)) (lf 918820091930968092)) (node (node (lf 4228309031) (lf 918839885556187200) (lf 4228309031) (lf 4228309031)) (node (lf 57731273498665) (lf 8191029983444245594120) (lf 57731273498665) (lf 57731273498665)) (lf 112160655638556) (lf 819747499614322728))) (node (node (node (lf 1543675923) (lf 8855355984270085161004) (lf 1543675923) (lf 1543675923)) (node (lf 1753287) (lf 963886874530332756) (lf 1753287) (lf 1753287)) (node (lf 2007269) (lf 891794094777778196) (lf 2007269) (lf 2007269)) (lf 123158187999296)) (node (node (lf 125905692598437) (lf 1116991671688183860) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430150867) (lf 138000520839180) (lf 14430150867) (lf 14430150867)) (node (lf 3277077) (lf 792724798848761894) (lf 3277077) (lf 3277077)) (lf 7822176177757792567324)) (node (node (lf 15839133869) (lf 8634103147273783115830) (lf 15839133869) (lf 15839133869)) (node (lf 69825498701915) (lf 1130522265537675312) (lf 69825498701915) (lf 69825498701915)) (lf 3514795) (lf 954848891365916700)) (node (node (lf 4362526761) (lf 1035933474257322048) (lf 4362526761) (lf 4362526761)) (node (lf 108807751488355205353373736) (lf 7231871349203642138632) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 117659019165736) (lf 963862685005971496))) (node (node (node (lf 14362787991) (lf 9150620983040286703660) (lf 14362787991) (lf 14362787991)) (node (lf 99135754527527676485877828) (lf 1053958869493825620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712130743) (lf 82468338483222) (lf 16712130743) (lf 16712130743)) (lf 116561923440716)) (node (node (lf 12215189671) (lf 7822284278442500816950) (lf 12215189671) (lf 12215189671)) (node (lf 122610110881943) (lf 1130507970141470742) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162407) (lf 891809487940616234) (lf 3162407) (lf 3162407)) (lf 7084369465202851627036)) (node (node (lf 62125695672361) (lf 954865384040333370) (lf 62125695672361) (lf 62125695672361)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (lf 3244399) (lf 1053928083168247836)) (node (node (lf 16778772667) (lf 1053947874377547840) (lf 16778772667) (lf 16778772667)) (node (lf 15906676941) (lf 8781442887394336833544) (lf 15906676941) (lf 15906676941)) (lf 128654404042796) (lf 1008898681950912552))))) (node (node (node (node (node (lf 548869) (lf 92367433187368) (lf 548869) (lf 548869)) (node (lf 35738356244511) (lf 112156226453576) (lf 35738356244511) (lf 35738356244511)) (node (lf 69826572574827) (lf 7969876220142187741192) (lf 69826572574827) (lf 69826572574827)) (lf 102266661453876)) (node (node (lf 1777815) (lf 1080958477025542188) (lf 1777815) (lf 1777815)) (node (lf 58829979607107) (lf 1035945570495938646) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147481) (lf 8191210135125922136086) (lf 8121147481) (lf 8121147481)) (lf 136353133035596)) (node (node (lf 1384489) (lf 8633941017687197483062) (lf 1384489) (lf 1384489)) (node (lf 8191327264458147414166) (lf 1130534358420930582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326247) (lf 891817184522125354) (lf 3326247) (lf 3326247)) (lf 819740900128636956)) (node (node (lf 91882494582086001678942224) (lf 1116994970223067194) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1876069) (lf 138004682096714) (lf 1876069) (lf 1876069)) (lf 3482023) (lf 774711500924616744))) (node (node (node (lf 1122313) (lf 819749695013699628) (lf 1122313) (lf 1122313)) (node (lf 175926223028272) (lf 128649974726728) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856716849) (lf 855774093314916364) (lf 62129856716849) (lf 62129856716849)) (lf 12214403126)) (node (node (lf 1946378261) (lf 7896071253637961613364) (lf 1946378261) (lf 1946378261)) (node (lf 7449747535) (lf 8855491124144743727206) (lf 7449747535) (lf 7449747535)) (node (lf 3195139) (lf 108856617779226) (lf 3195139) (lf 3195139)) (lf 15704342618)) (node (node (lf 97318121808009) (lf 9150503894947532996662) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709622509781) (lf 137999715745828) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473723) (lf 855780693203468336) (lf 3473723) (lf 3473723)) (lf 8486367050803601473564)) (node (node (lf 12550856883) (lf 1035933474257174592) (lf 12550856883) (lf 12550856883)) (node (lf 108203214755541699262988326) (lf 999873890375270408) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3383707) (lf 810740300359565352))) (node (node (node (lf 253959) (lf 9150449846254446313516) (lf 253959) (lf 253959)) (node (lf 125358554316997) (lf 8855392030659290234956) (lf 125358554316997) (lf 125358554316997)) (node (lf 2023651) (lf 104458571202572) (lf 2023651) (lf 2023651)) (lf 125356808634426)) (node (node (lf 2886000675) (lf 8265060178308352278580) (lf 2886000675) (lf 2886000675)) (node (lf 101553901350691461164236816) (lf 137997836697608) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3260685) (lf 7010555471708161441828) (lf 3260685) (lf 3260685)) (lf 1080992560946429959)) (node (node (lf 10994736881380318601250) (lf 1026920777310224438) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 745557) (lf 138001997414442) (lf 745557) (lf 745557)) (node (lf 3195211) (lf 972885278631592004) (lf 3195211) (lf 3195211)) (lf 8855355975473992138780)) (node (node (lf 105015642841255) (lf 8486457142587358347328) (lf 105015642841255) (lf 105015642841255)) (node (lf 66527500754985) (lf 882780298318921736) (lf 66527500754985) (lf 66527500754985)) (lf 128653330300956) (lf 837761898123837480))) (node (node (node (lf 10182981046450943836164) (lf 1026915279752085548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729259987013) (lf 963886876946251860) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147495) (lf 891794095046443028) (lf 8121147495) (lf 8121147495)) (lf 136352327729216)) (node (node (lf 125355869667493) (lf 1053941277307781172) (lf 125355869667493) (lf 125355869667493)) (node (lf 1098997070630109380) (lf 138003205521420) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277079) (lf 8191210143922015158310) (lf 3277079) (lf 3277079)) (lf 7084324429206577840156)) (node (node (lf 7449485359) (lf 864793387868880954) (lf 7449485359) (lf 7449485359)) (node (lf 1835231) (lf 138001460576318) (lf 1835231) (lf 1835231)) (lf 3359079) (lf 1053928081825939484)) (node (node (lf 8120606761) (lf 8486511185782886891584) (lf 8120606761) (lf 8120606761)) (node (lf 1126030764565946594) (lf 747672311913824264) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 136350717116456) (lf 1116985074618269736)))) (node (node (node (node (lf 548899) (lf 1035920281728499752) (lf 548899) (lf 548899)) (node (lf 69823216705591) (lf 116554273030216) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438324303) (lf 8781541966586139164680) (lf 69826438324303) (lf 69826438324303)) (lf 116560312827956)) (node (node (lf 118757323341960) (lf 7822239241346715402292) (lf 118757323341960) (lf 118757323341960)) (node (lf 1679437) (lf 1080987063388209242) (lf 1679437) (lf 1679437)) (node (lf 136905708437720) (lf 104457765732378) (lf 136905708437720) (lf 136905708437720)) (lf 131955623329876)) (node (node (lf 2751782921) (lf 954863182198407222) (lf 2751782921) (lf 2751782921)) (node (lf 9076798001593970114710) (lf 138000520839194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260715) (lf 107757106135082) (lf 3260715) (lf 3260715)) (lf 9150404801462079504412)) (node (node (lf 132504104607917) (lf 8855473085556978401338) (lf 132504104607917) (lf 132504104607917)) (node (lf 1603338648727093284) (lf 1130525566756962392) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539315) (lf 8633850937998068514856))) (node (node (node (lf 9740205152082650513412) (lf 8633895976193365557292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 5033746499) (lf 1053965465221333064) (lf 5033746499) (lf 5033746499)) (node (lf 132507192107185) (lf 96760244813836) (lf 132507192107185) (lf 132507192107185)) (lf 12214550582)) (node (node (lf 4228112411) (lf 8486367063997741006900) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 1117019159881777254) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 999917870841004058) (lf 3318163) (lf 3318163)) (lf 125359358771296)) (node (node (lf 96768366002312) (lf 8412670160794827784246) (lf 96768366002312) (lf 96768366002312)) (node (lf 16711885015) (lf 1130500274633703462) (lf 16711885015) (lf 16711885015)) (node (lf 3244351) (lf 1071953475720003632) (lf 3244351) (lf 3244351)) (lf 918820090991411228)) (node (node (lf 1387137825643986964) (lf 105561572573248) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1071983720075411622) (lf 675614712641273864) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539327) (lf 7527091329569755938856))) (node (node (node (lf 9961593105864873607174) (lf 94564040376364) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 56630151012419) (lf 1008918473160212556) (lf 56630151012419) (lf 56630151012419)) (node (lf 2056403) (lf 118753161986060) (lf 2056403) (lf 2056403)) (lf 136351925076026)) (node (node (lf 55528357437477) (lf 8265096207105371308084) (lf 55528357437477) (lf 55528357437477)) (node (lf 16107962577) (lf 137997836943368) (lf 16107962577) (lf 16107962577)) (node (lf 3244303) (lf 7305766427282834440228) (lf 3244303) (lf 3244303)) (lf 136355548954736)) (node (node (lf 24741897609229) (lf 1116992771199811638) (lf 24741897609229) (lf 24741897609229)) (node (lf 794701) (lf 138003608223786) (lf 794701) (lf 794701)) (node (lf 3178833) (lf 972886378143219782) (lf 3178833) (lf 3178833)) (lf 954848888949997596)) (node (node (lf 1107989974220161174) (lf 954868682575216704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 62129454227497) (lf 1071931485487054856) (lf 62129454227497) (lf 62129454227497)) (lf 94569274638376) (lf 7896071247040891846696))) (node (node (node (lf 117110136348821) (lf 8486529189186280128556) (lf 117110136348821) (lf 117110136348821)) (node (lf 57730333745223) (lf 1117009263874228308) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523800663) (lf 82468338352150) (lf 8523800663) (lf 8523800663)) (lf 737352)) (node (node (lf 56628540153895) (lf 7822257256844736544822) (lf 56628540153895) (lf 56628540153895)) (node (lf 1761367) (lf 138004682096652) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 972868784883318822) (lf 3195163) (lf 3195163)) (lf 7084360458003596869660)) (node (node (lf 4228243495) (lf 8633941019886220738618) (lf 4228243495) (lf 4228243495)) (node (lf 15101321433) (lf 138001460822078) (lf 15101321433) (lf 15101321433)) (lf 3539303) (lf 8486511165991677591580)) (node (node (lf 1531963) (lf 8634103152771341254720) (lf 1531963) (lf 1531963)) (node (lf 16175177963) (lf 891787497708011528) (lf 16175177963) (lf 16175177963)) (lf 837764092583575559) (lf 7896161319033439420456)))) (node (node (node (node (lf 1409392645) (lf 1080956278002286632) (lf 1409392645) (lf 1409392645)) (node (lf 106115691405495) (lf 1117009263874179144) (lf 106115691405495) (lf 106115691405495)) (node (lf 131957436268774) (lf 8191327221019652587528) (lf 131957436268774) (lf 131957436268774)) (lf 125356405981236)) (node (node (lf 32437673615379) (lf 8412535051706494795828) (lf 32437673615379) (lf 32437673615379)) (node (lf 5167996941) (lf 1080990361923141722) (lf 5167996941) (lf 5167996941)) (node (lf 2056429) (lf 855780690384781338) (lf 2056429) (lf 2056429)) (lf 125358687682646)) (node (node (lf 7046766629) (lf 1026920777310076982) (lf 7046766629) (lf 7046766629)) (node (lf 66526426882133) (lf 138002668584986) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 1071965570347876394) (lf 3178801) (lf 3178801)) (lf 8264979100320919928860)) (node (node (lf 131953275011240) (lf 1053944575842664506) (lf 131953275011240) (lf 131953275011240)) (node (lf 1892455) (lf 138003608305758) (lf 1892455) (lf 1892455)) (lf 3424633) (lf 6862999535715749363752))) (node (node (node (lf 42333143932933) (lf 837764094731173932) (lf 42333143932933) (lf 42333143932933)) (node (lf 55530505183301) (lf 1080990361923141704) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507124990128) (lf 118753161723916) (lf 132507124990128) (lf 132507124990128)) (lf 128655075131446)) (node (node (lf 6375858207) (lf 963869282075738164) (lf 6375858207) (lf 6375858207)) (node (lf 62127843434573) (lf 1117024657439916144) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178761) (lf 8191102056431446442020) (lf 3178761) (lf 3178761)) (lf 128658162139236)) (node (node (lf 32438613270563) (lf 9150539923744552026166) (lf 32438613270563) (lf 32438613270563)) (node (lf 16711950553) (lf 137999849963558) (lf 16711950553) (lf 16711950553)) (node (lf 3457347) (lf 1071953475720249392) (lf 3457347) (lf 3457347)) (lf 1116978477548503068)) (node (node (lf 134152566636692) (lf 8265060184905422045248) (lf 134152566636692) (lf 134152566636692)) (node (lf 62129454243941) (lf 7231799291609604079624) (lf 62129454243941) (lf 62129454243941)) (lf 102265050841116) (lf 8264961092519480180776))) (node (node (node (lf 3288473609) (lf 1116987273641525292) (lf 3288473609) (lf 3288473609)) (node (lf 98531217785703672605851654) (lf 8486511192379956658252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 675621312932266004) (lf 1728691) (lf 1728691)) (lf 116561118134336)) (node (node (lf 88253503491431971867082756) (lf 8486466143189543338036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704933443) (lf 137999715434508) (lf 5704933443) (lf 5704933443)) (node (lf 3178773) (lf 891803990382428198) (lf 3178773) (lf 3178773)) (lf 6715371533333206204444)) (node (node (lf 130304007577765) (lf 8634085132875273601078) (lf 130304007577765) (lf 130304007577765)) (node (lf 630813) (lf 1130512369932877872) (lf 630813) (lf 630813)) (lf 3359063) (lf 8634031075386093895708)) (node (node (lf 4362526773) (lf 8634040102376557953088) (lf 4362526773) (lf 4362526773)) (node (lf 66528037642281) (lf 747672307753074696) (lf 66528037642281) (lf 66528037642281)) (lf 105564391079976) (lf 9150449844055423057960))) (node (node (node (lf 10256777031044682629126) (lf 1026915281496997932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933703852041) (lf 9150593983432754987092) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986667575) (lf 792716001010860054) (lf 7986667575) (lf 7986667575)) (lf 15704342600)) (node (node (lf 88859811120685952419553286) (lf 9150422830154240180278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 972868785957175334) (lf 3195173) (lf 3195173)) (lf 8264952078723155656732)) (node (node (lf 35737416622125) (lf 918836584605384762) (lf 35737416622125) (lf 35737416622125)) (node (lf 1859683) (lf 1130522267014070342) (lf 1859683) (lf 1859683)) (lf 3441003) (lf 1008892086894460956)) (node (node (lf 1414164371814629402) (lf 1035933475868033088) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16175177957) (lf 7010555456314998652936) (lf 16175177957) (lf 16175177957)) (lf 11543314476) (lf 8855392010868080934952)))) (node (node (node (node (lf 73735) (lf 810742496966901804) (lf 73735) (lf 73735)) (node (lf 12886466742) (lf 1035945568885194824) (lf 12886466742) (lf 12886466742)) (node (lf 16040935654) (lf 82468338319372) (lf 16040935654) (lf 16040935654)) (lf 136351522422836)) (node (node (lf 10404369013426501156891) (lf 8633913994989921583156) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 15839371460) (lf 131949851967578) (lf 15839371460) (lf 15839371460)) (node (lf 1720444884563640382) (lf 104458571202586) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 15033172058)) (node (node (lf 7046766601) (lf 100064014434358) (lf 7046766601) (lf 7046766601)) (node (lf 53332287332425) (lf 138004682096666) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522871) (lf 999917870841004074) (lf 3522871) (lf 3522871)) (lf 7896071240443822080028)) (node (node (lf 3959857203) (lf 963875879145504832) (lf 3959857203) (lf 3959857203)) (node (lf 57731273252903) (lf 74768535617544) (lf 57731273252903) (lf 57731273252903)) (lf 3187075) (lf 7896017203845363302440))) (node (node (node (lf 9887797121270329483268) (lf 7822284272944942678060) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 125358554316997) (lf 8265096220299510841420) (lf 125358554316997) (lf 125358554316997)) (node (lf 1666396739890462770) (lf 96761989693452) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105565599039546)) (node (node (lf 1843393) (lf 1116991671688036404) (lf 1843393) (lf 1843393)) (node (lf 62128917192777) (lf 137997836435464) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 90164919877668) (lf 3326217) (lf 3326217)) (lf 128658296356966)) (node (node (lf 58827831861283) (lf 8634040096878999814198) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107586635) (lf 137999850209318) (lf 6107586635) (lf 6107586635)) (node (lf 3293511) (lf 1071961172301398078) (lf 3293511) (lf 3293511)) (lf 8265060165114212745244)) (node (node (lf 4228309015) (lf 7896161332227578953792) (lf 4228309015) (lf 4228309015)) (node (lf 66528037642343) (lf 738665108095582216) (lf 66528037642343) (lf 66528037642343)) (lf 116558702215196) (lf 837761894499958824))) (node (node (node (lf 1812111379) (lf 9150503889449974857772) (lf 1812111379) (lf 1812111379)) (node (lf 1884359) (lf 8265105231896812109908) (lf 1884359) (lf 1884359)) (node (lf 2007253) (lf 81368826855444) (lf 2007253) (lf 2007253)) (lf 125357211287616)) (node (node (lf 125906229469349) (lf 98964502954036) (lf 125906229469349) (lf 125906229469349)) (node (lf 14363033811) (lf 138001460477964) (lf 14363033811) (lf 14363033811)) (node (lf 3293461) (lf 8191147093527231856678) (lf 3293461) (lf 3293461)) (lf 756690505345335324)) (node (node (lf 15839109284) (lf 1026920779055136822) (lf 15839109284) (lf 15839109284)) (node (lf 69825498701911) (lf 1130525564072607792) (lf 69825498701911) (lf 69825498701911)) (lf 3375461) (lf 963856088204754972)) (node (node (lf 8120705079) (lf 1053947873035239488) (lf 8120705079) (lf 8120705079)) (node (lf 1925227) (lf 7305658325498614562824) (lf 1925227) (lf 1925227)) (lf 11275026472) (lf 1008898681950765096))) (node (node (node (lf 1237141) (lf 1035922480751755308) (lf 1237141) (lf 1237141)) (node (lf 99135754527527676485861384) (lf 8486511197877514797142) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781975) (lf 7010555464011580047382) (lf 16577781975) (lf 16577781975)) (lf 13690945612)) (node (node (lf 15436415143) (lf 7896071254737473241142) (lf 15436415143) (lf 15436415143)) (node (lf 119311441649815) (lf 1130512368188047382) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211559) (lf 96761989693482) (lf 3211559) (lf 3211559)) (lf 819740898920677404)) (node (node (lf 62126769446957) (lf 1008908577555562554) (lf 62126769446957) (lf 62126769446957)) (node (lf 6913024067) (lf 138002668585034) (lf 6913024067) (lf 6913024067)) (lf 3285391) (lf 6862963506918730334248)) (node (node (lf 16778748082) (lf 9150666030031676768320) (lf 16778748082) (lf 16778748082)) (node (lf 15906676909) (lf 7305766411889671651336) (lf 15906676909) (lf 15906676909)) (lf 131952938975276) (lf 1035920280117788712))))) (node (node (node (node (node (lf 286727) (lf 9150593959243499175976) (lf 286727) (lf 286727)) (node (lf 69823350956091) (lf 1008918473160097864) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826572574823) (lf 8191237149027105013768) (lf 69826572574823) (lf 69826572574823)) (lf 105565196386356)) (node (node (lf 1220745) (lf 7084369478396991160372) (lf 1220745) (lf 1220745)) (node (lf 12175256455500821782594) (lf 9150666042126304673878) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8121032793) (lf 855775192826560538) (lf 8121032793) (lf 8121032793)) (lf 13691240524)) (node (node (lf 2751782949) (lf 8855301946572114755638) (lf 2751782949) (lf 2751782949)) (node (lf 9076798002144061571222) (lf 137999715434522) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162411) (lf 104458571202602) (lf 3162411) (lf 3162411)) (lf 8264961085922410414108)) (node (node (lf 91882494649641645491159056) (lf 102263037837370) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 57731139018789) (lf 1130525566220091472) (lf 57731139018789) (lf 57731139018789)) (lf 3359091) (lf 8264916056523206393896))) (node (node (node (lf 9740061023700435124228) (lf 7527091331768779194412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953575601) (lf 131948912263240) (lf 12953575601) (lf 12953575601)) (node (lf 1657386792662138960) (lf 972867685371379724) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 112162400469046)) (node (node (lf 1946378253) (lf 864790090541957172) (lf 1946378253) (lf 1946378253)) (node (lf 5302214727) (lf 9150639029324633423974) (lf 5302214727) (lf 5302214727)) (node (lf 3219847) (lf 1071965570347876378) (lf 3219847) (lf 3219847)) (lf 16107044954)) (node (node (lf 96768366002340) (lf 918834387998048310) (lf 96768366002340) (lf 96768366002340)) (node (lf 14564384981) (lf 1130525563267301412) (lf 14564384981) (lf 14564384981)) (node (lf 3522875) (lf 8781505959779352690736) (lf 3522875) (lf 3522875)) (lf 8633941003393546321948)) (node (node (lf 1482805) (lf 1053947873035092032) (lf 1482805) (lf 1482805)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191)) (lf 3408255) (lf 6863008542915004121128))) (node (node (node (lf 385055) (lf 864785694911365164) (lf 385055) (lf 385055)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 972881979022753804) (lf 2023635) (lf 2023635)) (lf 126456320278586)) (node (node (lf 6644097059) (lf 9150503893848021368884) (lf 6644097059) (lf 6644097059)) (node (lf 132506252353741) (lf 1130517864806744072) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453)) (lf 131957099724906)) (node (node (lf 1417261) (lf 1035927976699183158) (lf 1417261) (lf 1417261)) (node (lf 745549) (lf 16844931114) (lf 745549) (lf 745549)) (node (lf 3244363) (lf 108858631077958) (lf 3244363) (lf 3244363)) (lf 9150503880653881835548)) (node (node (lf 105015642742935) (lf 8634031095177303195712) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731273269289) (lf 891787497707880456) (lf 57731273269289) (lf 57731273269289)) (lf 131951865233436) (lf 864783492264230952))) (node (node (node (lf 12147990677) (lf 1035922479141044268) (lf 12147990677) (lf 12147990677)) (node (lf 48933703852103) (lf 1008922871206723668) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147479) (lf 972858889278668820) (lf 8121147479) (lf 8121147479)) (lf 12885934144)) (node (node (lf 125356406538405) (lf 1116991672091082804) (lf 125356406538405) (lf 125356406538405)) (node (lf 1098997070630109332) (lf 138003608223756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293463) (lf 891803990651093030) (lf 3293463) (lf 3293463)) (lf 774704903854850076)) (node (node (lf 3154468903) (lf 7822284280641524072506) (lf 3154468903) (lf 3154468903)) (node (lf 1827030) (lf 1130517868430622782) (lf 1827030) (lf 1827030)) (lf 3408231) (lf 1080949679992815644)) (node (node (lf 8120705065) (lf 8634085138372831739968) (lf 8120705065) (lf 8120705065)) (node (lf 137454927315179) (lf 8781397851398063046664) (lf 137454927315179) (lf 137454927315179)) (lf 11275321384) (lf 92367433039912)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855491090059883266088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 69823216705583) (lf 1008922871206674504) (lf 69823216705583) (lf 69823216705583)) (node (lf 110620845065368920025317422) (lf 936823494653067272) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 117659824472116)) (node (node (lf 32437673631771) (lf 7896026217641687826484) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436448843) (lf 1117015860944044122) (lf 5436448843) (lf 5436448843)) (node (lf 16712106200) (lf 108856349114394) (lf 16712106200) (lf 16712106200)) (lf 136353669906516)) (node (node (lf 7046766631) (lf 963870381587365942) (lf 7046766631) (lf 7046766631)) (node (lf 1777753) (lf 138001460477978) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 108856617779242) (lf 3309867) (lf 3309867)) (lf 7084387479601361141788)) (node (node (lf 132504104607913) (lf 1035930177333149754) (lf 132504104607913) (lf 132504104607913)) (node (lf 1099008066820260036) (lf 134704670769240) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3252619) (lf 8855211866882985787432))) (node (node (node (lf 9740205152083120300038) (lf 819749698637578284) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97322144410151951708749891) (lf 1080987063388209224) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 132507191877809) (lf 104457765732364) (lf 132507191877809) (lf 132507191877809)) (lf 123157516910646)) (node (node (lf 6375596059) (lf 9150449850652492824628) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 9150666053121420951658) (lf 7449731143) (lf 7449731143)) (node (lf 3482023) (lf 118754235842586) (lf 3482023) (lf 3482023)) (lf 136354475212896)) (node (node (lf 96768365985928) (lf 8486457137089800208438) (lf 96768365985928) (lf 96768365985928)) (node (lf 136904298930389) (lf 1130507971215212582) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8191327243009885143088) (lf 3350935) (lf 3350935)) (lf 954848888547246108)) (node (node (lf 134152566751396) (lf 7822338327135587500096) (lf 134152566751396) (lf 134152566751396)) (node (lf 1108012517094375590) (lf 6124994647185017716744) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 16643981319) (lf 7822239234749645635624))) (node (node (node (lf 1140957193) (lf 1026915279751938092) (lf 1140957193) (lf 1140957193)) (node (lf 56630687883331) (lf 1035940071327088716) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056371) (lf 6979928076) (lf 2056371) (lf 2056371)) (lf 12483280954)) (node (node (lf 55528894308389) (lf 8855392017465150701620) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 855774094120435748) (lf 3260687) (lf 3260687)) (lf 16644030584)) (node (node (lf 26941055082509) (lf 100064014581814) (lf 26941055082509) (lf 26941055082509)) (node (lf 794653) (lf 16845176874) (lf 794653) (lf 794653)) (node (lf 3211601) (lf 972891874627551306) (lf 3211601) (lf 3211601)) (lf 8265096193911231774748)) (node (node (lf 1107986125593821334) (lf 963875879414054976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66527500738633) (lf 738665108498317320) (lf 66527500738633) (lf 66527500738633)) (lf 98967321215016) (lf 864783493472190504))) (node (node (node (lf 116560313417877) (lf 8634103141776224976940) (lf 116560313417877) (lf 116560313417877)) (node (lf 48933166964745) (lf 116556688998484) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800631) (lf 999881586956779542) (lf 8523800631) (lf 8523800631)) (lf 15033172040)) (node (node (lf 88858040197222780681601030) (lf 837769592289312822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48934106587159) (lf 137998641610772) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244315) (lf 999890383050194982) (lf 3244315) (lf 3244315)) (lf 7527082315773431414812)) (node (node (lf 7449468967) (lf 102260621770810) (lf 7449468967) (lf 7449468967)) (node (lf 15101321425) (lf 1130534361105285182) (lf 15101321425) (lf 15101321425)) (lf 3342697) (lf 8634085118581622439964)) (node (node (lf 34638576050203) (lf 1026926276613275712) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906726117) (lf 74771757088776) (lf 15906726117) (lf 15906726117)) (lf 102266124582956) (lf 954855486019764264)))) (node (node (node (node (lf 2483134469) (lf 1116985075021316136) (lf 2483134469) (lf 2483134469)) (node (lf 105565935583414) (lf 116556688949320) (lf 105565935583414) (lf 105565935583414)) (node (lf 131957436268774) (lf 999873891047030792) (lf 131957436268774) (lf 131957436268774)) (lf 126455917625396)) (node (node (lf 50031738740763) (lf 819754096684089396) (lf 50031738740763) (lf 50031738740763)) (node (lf 129756332400836) (lf 126452293746778) (lf 129756332400836) (lf 129756332400836)) (node (lf 16779215084) (lf 96761989693466) (lf 16779215084) (lf 16779215084)) (lf 131955757547606)) (node (node (lf 3288670217) (lf 1035927976699035702) (lf 3288670217) (lf 3288670217)) (node (lf 53332287348809) (lf 138003205521434) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 114354578604074) (lf 3211569) (lf 3211569)) (lf 864776895194464284)) (node (node (lf 131954281685164) (lf 9150666026733141884986) (lf 131954281685164) (lf 131954281685164)) (node (lf 61029942616135) (lf 1130534363252768862) (lf 61029942616135) (lf 61029942616135)) (lf 3449251) (lf 810740296735686696))) (node (node (node (lf 42334217805837) (lf 8633913990591875072044) (lf 42334217805837) (lf 42334217805837)) (node (lf 55531042054213) (lf 1117019159478976584) (lf 55531042054213) (lf 55531042054213)) (node (lf 1085498367919390896) (lf 6979665932) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131953610063926)) (node (node (lf 1581213) (lf 1008905279020531764) (lf 1581213) (lf 1581213)) (node (lf 62128917192783) (lf 137997836189704) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211529) (lf 747687705076613156) (lf 3211529) (lf 3211529)) (lf 131956697071716)) (node (node (lf 58826892337187) (lf 954863185017077814) (lf 58826892337187) (lf 58826892337187)) (node (lf 1117015867454570708) (lf 1130517866820010022) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162439) (lf 7969885257028256448574) (lf 3162439) (lf 3162439)) (lf 7822338307344378200092)) (node (node (lf 1499191) (lf 8412634137495366893632) (lf 1499191) (lf 1499191)) (node (lf 66527500755045) (lf 675614715862499336) (lf 66527500755045) (lf 66527500755045)) (lf 105563585773596) (lf 8633895973994342301736))) (node (node (node (lf 5435957257) (lf 8412634126500250615852) (lf 5435957257) (lf 5435957257)) (node (lf 98531217821735768226848774) (lf 8855446073854818779212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224480056518695862450) (lf 81368826724372) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117660629778496)) (node (node (lf 88255274414891845003001860) (lf 1008905279020679220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107619411) (lf 137999849668620) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 91264431505446) (lf 3195157) (lf 3195157)) (lf 7084306414808068325404)) (node (node (lf 11812577444) (lf 9150593966940080570422) (lf 11812577444) (lf 11812577444)) (node (lf 1826911) (lf 138000521052208) (lf 1826911) (lf 1826911)) (lf 3277151) (lf 8855392004271011168284)) (node (node (lf 3691421737) (lf 963875881829974080) (lf 3691421737) (lf 3691421737)) (node (lf 62129453998121) (lf 6494001586253917896712) (lf 62129453998121) (lf 62129453998121)) (lf 92363808899079) (lf 864783495888109608))) (node (node (node (lf 84023517546408279781031942) (lf 8634112148975479734316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729796874249) (lf 1026937271729553492) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130791) (lf 855766396733571094) (lf 16712130791) (lf 16712130791)) (lf 16107044936)) (node (node (lf 88859811120685952352403462) (lf 864791188845625398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151126) (lf 137998775959574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227941) (lf 999890383721447462) (lf 3227941) (lf 3227941)) (lf 8633886960198017777692)) (node (node (lf 62126769446959) (lf 918836587021303866) (lf 62126769446959) (lf 62126769446959)) (node (lf 6913040483) (lf 1130525565549002822) (lf 6913040483) (lf 6913040483)) (lf 3457387) (lf 1026906485403975708)) (node (node (lf 1414162721943142426) (lf 8855491103254022799424) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16175177933) (lf 792708306174345224) (lf 16175177933) (lf 16175177933)) (lf 11543461932) (lf 9150539916047970631720)))) (node (node (node (node (lf 188423) (lf 8412526040109193527340) (lf 188423) (lf 188423)) (node (lf 12819316918) (lf 1053959967663112264) (lf 12819316918) (lf 12819316918)) (node (lf 1974385) (lf 2818785292) (lf 1974385) (lf 1974385)) (lf 12080627764)) (node (node (lf 10404369013426501148690) (lf 864790089333997620) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5436465227) (lf 136347898544218) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563509310) (lf 972881979022753818) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 15301640282)) (node (node (lf 97318121824421) (lf 7822338321638029361206) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526963769429) (lf 137999715483684) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178809) (lf 118754235842602) (lf 3178809) (lf 3178809)) (lf 864776896402423836)) (node (node (lf 3959873587) (lf 105559156654144) (lf 3959873587) (lf 3959873587)) (node (lf 61029808136231) (lf 747672307484426248) (lf 61029808136231) (lf 61029808136231)) (lf 3219847) (lf 8264952085320225423400))) (node (node (node (lf 9887797121271134814221) (lf 864785692495446060) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 14228750533) (lf 8412670172889455689804) (lf 14228750533) (lf 14228750533)) (node (lf 2056437) (lf 972874282441244684) (lf 2056437) (lf 2056437)) (lf 12482838586)) (node (node (lf 15033958556) (lf 98964502806580) (lf 15033958556) (lf 15033958556)) (node (lf 101553310987325458780586000) (lf 1130500272620437512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 972867685371428900) (lf 3178765) (lf 3178765)) (lf 131956831289446)) (node (node (lf 10994520702001000833058) (lf 9150548930943806783542) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 6107521051) (lf 1130534359494672422) (lf 6107521051) (lf 6107521051)) (node (lf 3342663) (lf 8191327250706466537534) (lf 3342663) (lf 3342663)) (lf 8412634117704157593628)) (node (node (lf 3691307031) (lf 954868680159297600) (lf 3691307031) (lf 3691307031)) (node (lf 62129454243913) (lf 747672307484540936) (lf 62129454243913) (lf 62129454243913)) (lf 10469720092) (lf 7822257249148155150376))) (node (node (node (lf 1812127763) (lf 8412670155297269645356) (lf 1812127763) (lf 1812127763)) (node (lf 15436792007) (lf 8634040113371674230868) (lf 15436792007) (lf 15436792007)) (node (lf 2007221) (lf 792714903244111892) (lf 2007221) (lf 2007221)) (lf 126456722931776)) (node (node (lf 125906229502117) (lf 8634085131775761973300) (lf 125906229502117) (lf 125906229502117)) (node (lf 1744981) (lf 138001997414412) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 792724800862027814) (lf 3162391) (lf 3162391)) (lf 8264898035527627112476)) (node (node (lf 3288719403) (lf 9150639002936354357302) (lf 3288719403) (lf 3288719403)) (node (lf 69825364451415) (lf 138000521297968) (lf 69825364451415) (lf 69825364451415)) (lf 3391845) (lf 1008892084881145884)) (node (node (lf 8120623145) (lf 1116998268757950528) (lf 8120623145) (lf 8120623145)) (node (lf 61030076604459) (lf 747672309900558344) (lf 61030076604459) (lf 61030076604459)) (lf 125355600674856) (lf 1026913080728682536))) (node (node (node (lf 10134659209) (lf 8855491092258906521644) (lf 10134659209) (lf 10134659209)) (node (lf 58829174317131) (lf 8634085150467459645526) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781943) (lf 792716002755739670) (lf 16577781943) (lf 16577781943)) (lf 123158993305676)) (node (node (lf 126456052383911) (lf 864791190053584950) (lf 126456052383911) (lf 126456052383911)) (node (lf 122609976631447) (lf 137998776221718) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227943) (lf 972874282441244714) (lf 3227943) (lf 3227943)) (lf 7527091322972686172188)) (node (node (lf 62125695672337) (lf 1035930175722438714) (lf 62125695672337) (lf 62125695672337)) (node (lf 15504023779) (lf 138003205521482) (lf 15504023779) (lf 15504023779)) (lf 3375473) (lf 774711499716657192)) (node (node (lf 1564735) (lf 1080969472141819968) (lf 1564735) (lf 1564735)) (node (lf 15906480301) (lf 855758700957646856) (lf 15906480301) (lf 15906480301)) (lf 136350985551916) (lf 1053934678895706152))))))
set_option maxRecDepth 524288 in
private def p20393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35745ae41e9965a2d04062816f020a00840db80ef09fe12a42668adb00a60a94026881f161a02bc5ae8503095a14f4152802106ca0d9c1b682ed06022d6c5aa8267073e095a003c04509262bb43c6800703d2087c0e380f91b3e36643c74879892221e4442887e8f1f1e3c56841e9808a001c0b5878d15da124c10d821f044206dc0e380f903d236645688b2102922b540908ab71b6a0a941588ae31aba2b9a6ccc14b1643124430085fb081617e20f4c16b020a125456d8af9003e07a46ae843716b2014c152804d1b32132c55f84a7024214245908b5f029a030c210814110f22216205888483d32be40b5810516ba0ac46cc81e9157d366600f8011009e36620f4c1050242021c0f440078f1a01145a08ad91b6e01440b281050926369410d821f044206dc0e38af7000e36d40a78abd02422c7a6dbc493043e071c6ce478d808a124c3c68b4115b20594028821f036e071c57b87c31b4a36744ffc01f13fd369615282b116922bc66ae8b4c8f87017c585478d95e201140b58aed092a124c248821b043e06dc0e3878d15a236946db843715c610940188ab7022e203c09c87c29b6f357457382b1016636d40188ab69b6b007c02a8117009a132426684a3095212d42718db3804e00040394da58b9a0464575478f81562b4a3c6c14b0f1a052c24985f70bde024c05b85b08f1b369424a84910f1a1e4c20284350f1d36c601c81830982145e2cf851695e301142498adb043e06dc0e38af115f2007c0b58d5d16b2014c1528b0d1b3e36ae02f89fe95e32be40b58b5d05622c34059801f00be36c42718dab0952028c2668af1009a013c0438abe9b6302cc0694dab89c2129c276809b06822d5a4ffcdab009927de2c784e293e712444ff89f7081627ca6d7c4e31b5b163c2664dab899e36a66b380729b4f045c08c8acc9b4b0414586811700622ae26d1cda3163202cc5794da3815602bc5814da1800a0952003c1650306215428a8007003e128c57b850702820f7c57f4d9f961a02ac57c4d9d961602ac57b41e9961a2c8457c8af100be007c0d581e900e6147c6cdc59d09bd3666013804d109b213425a4d9785ea01da6cac57d09e11e2e248878d0f26102c3c54d9382c20084249804d10aa133411084a9043213fc0db80ee9b2302ac0394d8f8026009a6c6c083039d362e2ce84fa808b01145948aec9b13167c2764aed892a056a022cb51008a2ca45b0814b15d935ce2ce85369aab13b45ccc59f09952ca62498875844e086a439c1b7043d161e272857d0a01160e039802709af137c2ce84b481c7167c26b4045808a04142c1858701c62ca408a8b988b0f01140828583089e10fc07281ae808b01142fb432f8b4a161a022cb5110ca01141108493043e06dc0e38b3f004203140b380ef09f6128c28a822716c2060c5b0805501062b3a022c493008a086a065cd5d1715011658280450b060cbc249821f036e2c7402f80d301962e1424882850bf5032e02f80ca81a7007c03940cb8442007c26f84e10946129c28f84a510e603a40f480d31652032c00748738442069c0f440d381d207a40698b2890e312b4281486d8b4e15ce2d0857290d7140c02684ad09a12196249821a903335745cb404589262c740558b051032219410f8515036e071c2518b3f09f601145a84819963a02ac5828583065e01f4082844f087e20640d880e29033124c227843f165206cc067881d012e2062432c0470082124c10d8221044e060c5b04045808e011442fc0c501dd21560c18853809a213e28a884d8b3a13222c1c58310d9212e1548b848b4735cc24e45838b46110c21f848a895f12bc2c1478988c612746aa84888b471254248844b087e0e441c787890b4621344298b850502212411d83451095168e5cc83c307a60f6424a884f159e00c46b085a3086a21e2427cb9904e22dec12e85a30b991e26225843f092a0e445cc88550f121e44018811d159d1e262d1887b173212541df8883086a09740928b7b04e22b3a2d1c44b088603e41d544b381ba35c2197c1ff10ea21b4197887308c612742d184b30b221e245c984871731207e2278443039d1e2643a84630896110c1878489103e0eac07c878907b2213a197c86b10ca21c4197885e90e3110c21f848c90db124c10f48418922107240fc87503fe21b4235849110de102c24e85a309661644432844f087e12241e283bd0f1221c46c3884103c6207c0d8806b10bf0d1442f4d87892a12440c7851d883a10d2258c4b10a3936161998d769b0701e40e7451b8b42146a6c0c0671aff117c0d081b09afb11e422c832d091935ee22e82db064e01a41734d7988ba068c03581b090d721ac1a188649aef11642464d7588b211dc24545558b4a155214bc3fb04760a5a6b9c4270b4616942bf4d7188be06ba6b7c1851adb13ec2ce851483fb124c0fe45298b3a14a26b5c25d08fa096a6b4c53b1acf15f42724d65834606ba6b1cd5d1abd123e22c848e932b124424989949ac30494018430b8a6e16742a643058616111c1824d5f958a0d045644d5d86de0d926adc5930abf16842af4d5987fe125a6abc455088e03e40e74d558b22350e2d285a29a7305f4215493b9a8634e41cf8ce4921f355448783231275355618c831b12251ec66aa81dd03ce1ed418c87b09aab35540ef88fd063224026aac7cd06321f4213dc24b04f5) (ReplayFast.packedGroup 6 0x17c0394aa383de04fa4fcc5a70a47168429149958afa14322fdc5fb020a00c44ca8ab893e7113c22181ca932b265458d49f1828200e44d3c50f0ab2131a4cac11d0bf5264e21f844f0361257e0428302909b213401448df885e106244ec34311bd17ee24885fb0bc116562cb859491031344026486f833a07d2421c2210922124c4af8993132920b621289908da3124424988371102081c42145fb905a1b4424a849102b617ea416c6d11652227421f844f0896110c24a8491161e20b40c5818912be21bc1038ab10396047c07c8b1b07222aa41da8aa290df2274587882d0312257c0c5844f088621bc43bc0f9039521be248841513e62c72416cb0f113a10fc227844b088612542488881040e0834421882d031e21fc0e5811f01f22c6c1c88877076a21ba4afc49112be080410689fa92bf12444b08207120922762488493106e06244b68865113a2c3a368c6d112bd264e10488f292bf12442498648913b265421f844f08861244249820911e6072c08f81af091622740f1899291cb061c20f841290832ca4586449f88da0d7424f46d18da2124c10d822716162c340a58ad28da31b44587478b96ca0aac5b746d1961607fc098878b0da208441038841087e113c221849111ca049408f8ab903962c242458b1b003a217c4af8503090e156458b84e7010a02245778af291cb10fc2278443092208a448281cb01f227c42458b1b13f20f0c4d34841960e053456946d18922258436881ff089e110c24881cb023e2c34114822313f51e2e248820d040227ec36881ff0452047c0dd8b088da310fc227844b092a12445838d7111ca03441c88aa2894705cc42084a3008a001c368878a8f0b2c2c1ef8b128da305cc25180071082042408b80311575128e22784430926087c36881cf0f0a042408b84a28f0f357c55c478590821732368c4930436087c4208491038e10740b983a70f061b440188da68f0712542488d5d0efb10e420c46d18f0a124c3be879308861134186878306be2c6404986d101760d0c3c34d8782322e52420c493043e210422784431b0e073a6dfc083025936b6225844309220ebc20e4d9782be05845954d87810605cc096484182e607a424884931082087c07c8d8708291f0e00f8b4d168a1f0c0598d969083124c10c80f910812c7e1548b3495df01cc02f805b15dd141e2ce850695372c7c54d8ad89b4b008442f80f5073e2d126c9c58f09fd1e2e225844307561e2a58fc14f02962c7a6c7c58f097135be010810b1b1d2e361ef8b3495db0aac59a4ad5803e01346d78076954b016402645218b4a14824f9c49113e227cc20389fa9537052456a41e983d2001c43ec493089e110c0e7821e881f2cd41cf8b7083d3001c0f4840f1669214e2cf84c0830b214c0c2440f808a103c0f48399170521ce0db885e83d3103c003804503d22c241cc8b1a8947020c55d41e9808a07a41ef840f067e125424884a2895b350c2ae44a996e6207c5c344a795be207c573432f887a0cbc2ae44a39536101c21a8a9883d3103c02281e902ca0414003849309222cac5858021073e2d1440f8873168e2d3415580af0682013426484cb099a128c25384a90a2a151427f84ad01de06dc10c8221030e101c2018a9a895b2d1c155800d0516102c355440f808a07a40b28105000e12b440f840f16562d3458582b110f3207c5a680af004215ec026887380aa1b160418abc8af7008424984cd095213fc43980f4881f12b440f804503d205940828007081e15ec1ef84fd16121b1459d44fd804203145ad814109fa219e2cf85088d8b0114003810503d212b4207857b07be1244225844306820eac549457b903e2c4c59a8b81015e03141588d9300aa020c562440f903e0594082814b081e05fc2bd8b13166a2e04057802116b60ac443546a39b5a13fa2bdc49107be2b9c2bd802110f21a8a2bdc105055636fa207c81f02ca041443382ab07be103c2bd84a909fe1b1459d887b80422d6a362c105092a10d424886c515322d6c43cc3411611219e0a58ae090c3101454b4851966a2b145ad80551add12b60f4804510a23684256485180aa014443344ad95da12b4003844308960ecc0f48105008a12544288437154a21840a58adf15c609ac433c083156d2186248887710fa101443c48519b4a05942268443087e35746df814b10ce21f44288085091a0c0c43d886106be0c6c5c64dbf95ae2b4c5738dbf16b512b60038da5008a07a40b2810501062cac5a28abd055e015456c84ad04de02145a5498f892612444c78405131512b600884ad005603c425a800d094614dc12a4da185560abc5b844ad89f6140c25184ad096a14f46d04dbf89fe02bc2548dbd899a01326ddc04d0992133425184a9096a14e46d0cda1005536e60268255099a36de2c785389b532d3c2438b4a954b3694221844b0766125421b8aa49b4b00840118b30954b059424984911b4a0a942128aa5152a263409c81850a2a128c26484fb009a2d6c04b8b089b4b2cdc5b98b5b055e140c256853d04aa36661168b7c96b703140784b219b52140257cc22d05ea09620f4c49303d2087a40fc30106cd1e3e0418af883d3001c02281e916b22cb45a080c502de041401081b701de13fc25484cd089e110c3c7881f039d22161558b56903f2b6c6ae8b5d056201340278083157d1e3e58680af0f1b)) (q (ReplayFast.packedGroup 6 0x109440549999bb6263e157833b06ce0bb46f5801d16c6207c57d805f015601346d7807492e337ac26982b30efb1254248877c89a70acc24a8b2915ba0a6c5b68b65052209dc33442af867637ac4b884d3055e263c0038550931f1e0c19d42af89a625c46f5833b003a203c5b782af167205bc29c858f099a013404b8d5d0886091c22583b3092a2cdc21b839f1319203e1238dac8aa335745b344d392e20cec1b2836906ce0bb46f5801d054209ac4078e3d16de001c5a18b5302d6109416185510aa6163c297853909a6095c02680971331203e13582a112e20cec1b2836906ce0bb46f5801d1c7e2dbc0b7898f012e0134718880e931f110c123844b0766374c4c74e3f84d6007471e4971867637ac4b88e3a9c6f0d941b38443092611345a48b4306d6087c0e3830892e337ac71b8deb003a0cec1b382ed06ca0da41358e3d16de0a842488493045a094c29b85390b3a163c2a684cd057e0a441408e3f009a025c4b84e3f82d62b6271ec2a10922106420e841f06170e541854e3b9aba38ea59cc2af048e0d9c1768365003a2ce4116840f1c6a095a59cc2af06ce0bb41b2801d04a60964137839f1671263e157898f0617095c18582c2901f0abc12384cd0b1e14e420782569017202c407840b102938ee5948b669c6313342c78539099216742a6826b003a08b47058253073e0bb45968363084a38c271bcb2916c9374e1cf899916592636249898f131905be0b2816f1659153e008822d052200ec26184c10b1e167c29c854f1ba537ae19d8deb009e015c7104e2d9aba2d62710cd5d15c537ae71081ef067637ac2f78e3716e2207c71d8dcd170a0a947164e3b95fe07fc227844309262cd40e981c10c4138de7108deb03de124424982830c912dce6ae8b729c670b1c21c45ef83de091c15382a11b4217bc5be4deb9c4205a4056833b003a0134266858f09c638cc19f8b71103e37ac57f4b0186ca0da4580878296f30d9c176801d1bd238da580c173092238146e68419083e0b0c13b8b78895312a45804e39803a0e54078810b02222d7a71bcb7b103e2c1270cc0ad1c31383e00e84910832107421783951c1e2e22719ce2102d202b400e804d099a163c29c84cb0b3e07bc19d833f06ce0d941768e351c66094a71ac26f04d62dfc1b58b7c9c6713b40058349013138c61b482c29c5f09bc5c94e2b803a12441b3836505da094c12c826f072a10745c5836b1725374e00e826b04a6374c15f4e218676388471582a5055638b66ae8b7c9c5738840b880ad0676007402684cd0b1e14e42718b471c3a2d1440f8deb15ed3876116801d06ce0d94176825304de09ac70e4e29803a2cc440f8af51bd737ac1b34e258006009a59ccb3906d62cda56ac171015a007402684cd0b1e14e45a38b2b1c4a2d1440f8ad515ed389600e822d073e096417683669c430cec6e88b5095ab0d9c02f81c105da2b526e8c0ad003a12441b283691c42373420c8b451c4a107c6e88b4f0a6e14e4138859d0b1e153426682c3009a058c7014e21815a386c7118e211c4a207c5958b4115ee042c713c1c10a0538965a282a7168d388e0b1816d16593886056801d009a13342c785391ba22d1470fc36705da02b440f8b2b1c322bda6e8c36705da00742488b47045a374412c4e1d96920dac5a54e1b86ce0bb4056844b088612440b98419083a0ebc40f8b471656380c57b816d053e386602f81c115a9266624a849109260acc21284371332102c4c84e17873e262a5b7c04516dd00f6008803c9c2b06ec59a4e139b1e142a708c055054e36ea19dc33b067e2e026b6c10b030e35b442f4e0f822203c2705c29f003a08b47054e0d803a382e13582549c0f01540278ada95c3381c02645ef892210642178b57092a124c570815b029617ba704c2a300ae007413582c306b2095a703c4cd1b1e00aa702c491083237345aa842f16e5380e5a0842f169138065828b6f00be37fe0f7809e9bfb2bec57f8dfb850a0a2a6e5c4991b9537e6269804c96072c0c1a08afe9bef2c141558afe9beb2d146e68df29b9337240b4816b16c637345b74dc996862d146e68dc89be72d1c1558b509bdb37246f64df196d60d045b24def968e0d045a64ded968605ac5b74b1d803a01d23c2c5fb0f0a2c72145c3df051537260b48dc89bd70bb46f4c05f00e9379e1ef833f130137362488dcc850b05a40f7800b001a027c14281449b77046c138801d1b7536866d08b7b054e2e126f2c4c90099378e6e781631685213e427804c9bc32c2c06280f09bbf0aa4589484f909e061a6eec2a916c9376e6ed816f02e22cba6edcb3f02da2dba435c3df130103c643580f08b430f7c5a145898b42162421e4dd980aa140a6e3c4931b8e080410489869baf124c47f89e1041a25a26eac1ef0425374e176836906c537461ca841c9b9f05a40af8b529b9b0e9c20e4dcb87be2e026e4c17116a136ce0de8b648b0706f45a14503803a12ec2ac850301de002400185828977007425d84e71b652c86590885e90970ac442546a38d4603d26e3c493129e081c4774dc582222db2277c05f015607bc0e08099155227dc2774843908625b25ccc00f009a2e6425244d189a204fc6e1c5590a1d357e6af8b1c9b8314e41294d5f83de2d4229fc52f0a7d3556265804c962f07bc0268d5501312bbe5a081ef16a52ac66c784c29553) (ReplayFast.packedGroup 6 0x2bdc11687c305ea13a429f8252851f124454e8a9908162a520b7c425022e2002005cddb02de0112002c165092205cc002800b051e0cec6fa8e0509a62dbc355840d0d49134e0b2836086770a3c12382a716fa093c6d0428f85420a9414f8b851b9a2dc2005c28f001602b45948e3b0951002e594800b051e00140b98165003a38146e4804d099a163c271825710fa0cec1b0c49301e10cee5a882c316850a2e24981ef0932261a005cb29051e059400e83611bda013426584cd0b3e163c2a285390b420cec005884d06ca134c71a822d051638aa19dc01d051e0d846f6804d02ca124c078833a86c305cc00e8491083210741278e03072a2d9c6cc8b8902d209c46dc433b899e15f42ab84cb0b3e15140b28b5109320d845a3822d069a0a1a147c16509260a3c05680ab165212a457d83670602190c5b18add16ca023c2a7428f965200140b2801d041e372402684c9099a16742c7854d09c60a3c19d825710fb0594249853706ce03c4435c2ed003a2d141808de915ed14de2488493169a2e5c0f7886b17010cee6e68b0116ed0a3e00e8005041e372402684cb0b3e15140b2833b0a6e0a3a19dc00502ca124c6e68b6301e22d12107c165003a09ac107833b1bda0134265859f0a8a1684005c4cd0b1e14e4265859f0a8a13b40b2801d109a0d9c176825309a6002c6ff484d82ca2e5c5a6828b17010cee13586a306762daa351c26b003a0d9c1b282ed06d238f219dc16509260cec5a6420f82ca00741078ded009a132c2cf85450a6e16865a18b6f05162d9229bc1650926190c35584991abd083e1598165092a083c56e829b16ca0abe148867c841f124420e839502ca007424986430d560abc107804c851708b4145428f96862dbc1478b6489a713342c785391c3a2d1a254c0ad015e2daa017c01d005d103e29b811d0b3a12d401742af899a163c29c84cb0b3e13b47058e0d055e2d92002cb2900090a8e351804c84eb059c42f40cb8aa22daa002c00501962d9c0b2824f04af2dbc5b284910b421a92127c49111bd032e0028165089e110c248825704ea093c1518b73103e074c6fb80cb15da07044a7840d12910a8e1238da084eb09d44258b9705562e0213ac491083210bc5c382a916f9095e056800502ca007413a824f1bb60134266858f0a72138c12b8b391c5209d400280ad003a05941278ddb009a13342c7853909c6095c59c836705da0d5c70c8d5d0951095e1b382ed06ca00745c58b7906d638bc12b4275815a001413a81650922124c15182bf03de26046e58986857f2d340b282c28547059424980f116a109d62488419085e2cdc5a4816d018a383a04ec285013a0d54143400589a600140b28275054a0a7c1278b8484eb02b40028165003a0d9c176824f1bb6013426584cd0b3e163c27685090a8a14e427182a304ea2de4714881f1c3237f456a427586ce0bb40b2824f015a007402684cd0b1e14e415184c90b3a15341b283691662386457e82fb16ea09d415f8b7105222b7a151c01d04d6095a127c4931c3603c60f78642801b027c0008028800b059400e824f001a00145b58b2f16c602bc5b280f11bb62dbc02684c9099613342ce859f0b1e12d42a284e3131e002c4b8827504b62da417682fd00ea2bea078c491083a0e545b68b4304ee059c078400d85460a7c5c04005849e05940028ddb109a003459d8b3f05871264355400d815a007402684cb0b3e15140b28493058609d4006840f03de261c4b780ad02ca132c2cf84ed1c0202145c9440f899e15f42ab84cb0b3e1514056816510fa2d42006c0ad003a0134266858f09fe003412e8395037603da161c4cb0b3e13b4264859d096a02b40b2801d081e07bc04f8001058525be145896e881f05945a8840f169921362498b7716f612644c381ef168900160b28491092610741ca8005109a2cf45958277067521360568165003a05b402684cb0b3e1514078827717060a1c1488aea81e3043400e804d0992167425a802b000603c2002c0ad003a00144cc8b3d04ee2cac42681690099213600e884c93330034056801d02da013407884cb0222167c5c184ed0a120a145a7428f87be0a3c144498f85162d0a4b8c01d000a3714015496f89322e0243ecb4d09320d8415c8287168d103e24c8a2885870434015424f82ca007422584430922091c150826b1b5a376c1d9824f16d62cbc5b780af073e013454b8a9309921334202859d0b1e153429c82c306ba095a127c2471b5a376c13582a1003a02b402684cd0b1e14e412b84cd0b1e14e4265859f0a8a110c123844b07660a840b2824f1c1a21f4207839f05162caa43ec16504d6124c5a8833b83de25ba127c22d049e2e045c28499152d095e123825304ae08b42078b84855f02b40b2800b045a027c0f78b4682cb0cec6f5816500aa015c2a88b291c59059619d887d02ca0abc3c1800682cb059419d8deb1c7521f643e833b06ce113c22184931b06087a43ec87d080237ac3c5899890fb059419d8deb16de38ec3c142af867637ac2a88165855e0cec1b283671bd621f44b88b6f054a2d540038b5302ca263a5aacb291bd60cec1b38365055e21f44b88b6f054a37244c749718886124c2268dcd16c6087c0e3832b061121f6157833b1bd625c45b782a513322ca40f4880b103e21f2405c2b3092a10dc225844309222cc45aa83b30216))) (q (q (ReplayFast.packedGroup 6 0x1408d80450236001c7118005161a2c4c5888b0900aa042c0b2836706022bcc0588e2682cb001458580c50bf62c340858055003a1244249800b1632377c71c820f0826107c0c281390672261a08dc007000a12445868b1302c61df420e8395163638446ae800a813f373c6f18b40800f001c04ec0050f09001e1278005162a001c127800500af1254569829b055e2c4a025c16d1655001e0028b0f049e001458a80050096001c022cdcd1621001e248824f000e10741ca804502d200142fd801d092a124c5848b1316360a6c14f82810222190434382111bc1012e248824f000e106420f841d072a01140b48005003a0a84351800b009a1324266859d0b1e153429c8e09163101266b984b4808b0014585400b816a2c62002c0051c0e2ca4002804f00162b72006cb2f16de112c221849107662d8c1cf8a928017124c0b280f1000a013c56e8005009e015c710800b057e2d42005c00b049e381c002400b800a001e02b804f15c500160b280050016012c0068049008a001c0f4809d15da37cc085825280930034005816f000a059401284910926086c10f841d083208840db841f0092155c12b80f91aba046c04f42578096357404f80cb163e2cea065c01d1ad9027e5ab82a916b901265a48b4705522bc2006c00b02ca1244249800d0092212c04f80cb03de26044c3840d1031032e005878b0093003400580491b9a134c5b182a716c9012612b800d00160124025801d01960a246ee8b2f16d62d8c085836706020bb457d805f163a13942be850105090a260b2800504d727cc114824681970034005816f055a032c2f7800a84af00140b78b5900162d5c154878c848f371c6eb400d80160034425809f10320aac6ae8b80813f002c0b78b8b05562df204ec88516c100360058b43168e0aa46e88b4c801700140b2800d013a027c022800703d2002c123811704a70074012849109261f0440287ff081604e41ef840510a1091e002809d013e001c00581e9008a00340b2801d0896110c2488b2b021620143ff840b0ffa0ecc43c8d9d0af6013204fc09d001a059401284910926087c20e809f01f2046e6d385dc813f124404e80050926003404f815f048e1df420c841f0436088400e8d5d167a2cec08d80af109d091e006809f02be0274249821f036e086c110801d0922042c42f84fb0b3a14540c38171883e106204fc09d0926087c0db81ff02de00745a7809f1b9a071c71b8b4504e2094a04fc00d02de02745a48b4f0236124420e83950926087c0db801d0896110c5958d5d075e365c15188791b4502760b2809f013a0d8412b409d813e05bc04e801d001a00146f1804d0992167428a816516a22d0c6f184910452088c08b89dd13c210140c3409f82de02740068005013e378c248817109a610746e6839516c636ec5b64171892210746e68395168a36ec5a7409f82de0274006801d02e2376c02684c9099613342ce859f0b1e12d427684ff048e09ac04f8b63165e042c142cb5b072a097204fc1650922124c0f78981013e2e3459f409f82de02740b281ef013e000400e810b004d09ae5a1817102ca2d4456a82c30a6d091e0b7809d003a05c46ed804d099a163c27f800d048e09ac0f78b2f16de042c1cf8b5a84d705942498642848f2d0c595816502de05c4221844b048e0ecc04e801d1bb60134266858f09fe0034085824709262d446d2839f12fe083454b417182de0274002880f02e2373c2698b63165e031471c825c841f007402684cd0b1e13fc264859d0a2a1244085885f1c7208244724171968605bc04e800d02ca0074227844302c60134264859d0a2a2cac085826b083e061c0e58dc6813b02b42a884a8801b00140b28491001a02745b0800703d22cb45ab8b4107be04343ff409d801a05bc0028b59003a12442498b5f043e10745a081b7072a02747028b2d1aba04440b38b5d015e0a8a04ecb57092210741ca8b5f003a09c4116840f04a900360028165003a2d4c056800d16c205c402684cb0b3e13b4284854516ae37ec5a0400d800a2d4c056816f013a38145a0800d04e22d7a04ec00516a602b40b2801d1c460134265859f09da14242a28b5716822bbc04e416f800a0acc0b782a5053e1df45c2416f856600140b284950b4210dc142804503d205bc10780050b420a14003804503d2202c00582b3092a10dc00e8289009a02bc6cf881f16b90a26265859f0a8a2d042488b5702ca0f7c1448a9905762892142c2b3000a12542d08437041e059400e8493061637b427480ad009a13342c784e3050a109419d89830a6e07bc4358366850b16846f6801d02ca0acc0028495086e0c2c27480ad009a132c2cf85450a1213b4264859d096a124c14244e989222dbc5a184250a9d0a165c28b511abe0a14274898305760a1a19dc42509322a72185c2b3000a12542d0843702ca0cea135c4910831083e159800502ca112c22184950922091c2d08437041e001c02283b30f860a3c596839f10c22a4a107c2b3000a12542d0843704d6059400e833b041e02b42548b6f06ce0d9421287c305da0da418547c3884a0a3a2d0c2b30aaf00143be400d803a00146e7804d0996167c27684c90b3a12d40b28aef0019153e5b283df153113a60b2801d0926027c4c18001001200ac0bd813e867712442498aef16c226044c384051305094e1238b4d168e) (ReplayFast.packedGroup 6 0x2dbc1ef804480e7207443481e3107d015e006800500622b02025c005041e2b02006c007087e113c221849500e6025c0f7804b013e0484245822902b2059402b8d5d08721e0c08d8083039a0034108411b8922124c5af811b16c238b4210899082cb124c5ab816f1649015e227843f035e07bc0b2805709262c9c0b7c223029220c20b2cb5d00af0d040c2404b812e07bc039844f0886124c04f8165010607340b78057042200340258afe8423124c5828223037a23a20b7c44f0886124c0e682470f062c0c0b78b57009736cc025416f89260d041088b5d1b0e1e9a0b2c0730451027e04b81ef00e600142498abf013e08a40b2822312d105960028d630ef9027e0028abf158a125456781651aba10dc0b74097800e01cc04f80ad000a125455e8b41168e025c0828121045205641118ad915360144368883f0be20a0c42a4097800a2af40398b41087e113c22182290446020c57b81cd0116021c2c1848d036224243d481e5110d01ce0038073012e07a40f780050922124c5628de7159d025e003800503d22af2039c005087e113c221849300e62e0c5628b4703de020c57f808b16fe12346d981cd090e23d2039c00700e6083c04b4211837a2c0a107c123006107a609181d3889e110c07d80830399025e0f78096830b124c4b4898503c6226a0b8c0671325025e002824f158e12542498ab705360a443204073800e001455e8dcd168a10fc2278443089a020c57b808b0b062d2c2468309039a0bcc6d4893e808b2dbc5a18b53000a2b0424a8491024210d45b68b2302b2108c0a4887e800f01140038b0d04522c24587844f0886072c11181bb0c4501160038005092a01145608b65165e2d4c010816102e2074c6ae8551086e025c0398184812f2dbc597844b088602ac57d881f07662d8c3e1839f012e26320e9c1d302e32cbc5a9816100420014560820f02e202ac0f4417186ca0da42a88059053e0614264859d0a9a05c4160829115b9083e5b5844f0886072c1a08b2f000a2b0421f808b16d212345b68487129a06fc0f4c08315f501ce266858f09c6020c57d805f037e01ca0e9cb6b06822dbc5a9844b0886125421a83ab16da108c1474171892205c2006c491092607bc006416f800a12442498abd158e07bc1ef882c82cb001455e878705162b2202bc4910926046c5778842808b001c2278443092601145ab8b4703de072c1148e150097088c4744045800e01146ae8057009607bc0038e23015a1254248849302b605940a58051106a17b441b834105062cec02680c509a1012e6ae804a80af357402b409d899e0132025c09d16b901160038045165607bc5968b2b166e1254249815b05362b5c148814b10650116003804502de012a0c2c29f154905be1b382ed06ca0db41ab80211c461254248849302b60a6c0c281ef02de2d64571814b106e20d4140883282df0084056829f03a62b6c5728059009a38642668ad10b1e05bc25341d3853e07bc249805305223864419814b0f1d06161b382ed1c4602b45a08ad916922d2c028829f009a387c2668b450b1e05be11682671b81015e04e8b4c80971254249815b0536012c0f7816500ae2d645c3814b068220d20b2cae7013b0d04135405789260a44419897502960d045ae404b889e110c2498ad9169a2d241a0829112ea294c10681cb1241011671180ad000a2aec5638abd157e008402c829f03de031402684cb0b3e142409f814b156d00361ef88428017008427740078896110c2488493000e002c3c280ad015612a45b28b2f16862dbc57d881f07be0ecc5b1800d073e025c4c5400b80962c3c058800b008a2bca025c0ad015612a457d8045903e36b2003c007089e110c02281d300961e1402b809d16ca2cbc5b78afb07be06fc02f8021000a2b0424889491be20d9c176807709ca15f4280885f01e30414018409d889e110c0e980f103760272078c1ef0926188204ec1bd15e9015e0258785089e110c02281d3000e2d0c5a38b2b15ee2d440e082ab00ae0d9c1768e191aba2d240298ad880af2d346f78499129d012e2278443008a074c24a824f013a17ec5878b1316122bcc58a81c10096015a04ec24f089e110c02281d3092a02746d680f106ce0be414d816516ca15445b68add16d20a44139866882cb124424981ef0c42190c324864105023852078c24f089e110c0e98495053603c45b28df116ce0abc56e40f18922124c0f786210c8619243208b030502070459a409d849e113c22181d3092a12445a18b4716562bdc0e086350c5a012e14d82810c4d0116022804b0f0a020c002844b088612442498abb15822b1456781ef07be26043c3881f0766385c561404b808a00146d6881f01062ae400284930f0e03c45604045800a1b12003c00702d2059c597400780962d0a002c007000a124c10f81c7008a368c04e8b290f05032e2be84da800b05940028b09161a00140228041008e001c2488493013a2c2c10d821f044206dc0b880ca808b011400380051616057c4204045800e05bc249821f038e06dc0028b13013a2bcc0b28b0d1b6a0a9c022416f82de01540038005108105be0b780051612059c585416f82ca00145868b13161205bc154829f1632357458a416f82160014003801d092601342668b0b0b1e13fc439821e82cb2ca4003c005161e001c04e411b96ae2d041ef8b60800f)) (q (ReplayFast.packedGroup 6 0xe04141404d80aa324421e804c818f06ac01c80630602130a026c05518660db4648804d03fe020c0438c7b018e317207ac383075d031e00a80a300ba04240b081bf0516138427380e31b1221c403180650136026407780f51a3606a416981f3018e0e6c137443d8156046e0418c7a80ab0db40628161087a052c0a0850b1b26363c08d810904ea06fc636807d00aa020c5e4443d8236308221bc08318d910960df828a872305341c84421833a07ca1f2c24307f60a6a1b6cc8906da335a150c459092d09be17582a082370db4084811a84a301f421141e9818a362c28380ef028a015e0db805680ab01540f480270022306a08dc25100aa0db4062815f023601f4211814b00220f9208dc25100aa0db4062802102be0fac137814b1836108c02e801303d2021425a84b71b1e31346c58507051e038c43d814502360e54126841384ba312a08dcdbd011e046a137c0c502be0d5c0a083950a16363c0f4826f010a3152137c05503d200bc633826f04ba31921b0c3610a1509461b6825100a22e8c041842284c701f460d425186da0314010815f08422e8c0a5835702820e542858dc313ee131c209807d176e02ac02f807511020bb412882631811104e5d1821108262eaa210c0870106108c0a5842088470fac60e4421818a057c0a08dc3098e0fac62a8c1d002a028c01c4413802a00e2207c08700fa0fac5db440d98aa0fae0df83e984ea161c14543e784ee33c21f2c1411c26009a1c8c017018627c21b6cc2b029601441b68391010e3164051805d002a00e4261830113ee020c639828b03ae018a1b6cc2b00a2052c0af836d18b2028c00a8db10072130c6c783e5004e2f7a1f2cc2b18b2005402880a30072130c4fb830100ba020c0318c7303aa0a2a1b6cc2b00a2052c0438bdf0022009c25b885306d90ece008838f072706dc10e4391822e2f7a1c7c02709ae0a2a185c0c30356050406a830b0a1506f605181bc86db029c01c43619b2609d20dec05d0379074604181c9839211240e842a380420a8a0dec16903790aa61548af886af059c27e402b803a00aa013c01d004d00b600e802c8053007401440ef804203ba12ac02304a90966011825881e7008407940f7804203da07ac02101e901de00f807680eb007c03a433b8b2e15a219cc5970ac10c2e2c784f68603163c26c42f98b3a3792147c59d051d0bce299853085d714cc29342e98a66144a173c55b0a8508be2c2822e85cb16142bb42e18b0a15aa161c5850a810b062c28562857f16942b842bb8b4a159215ac52f0add0abe29785528557156427c42918b3e0a42152c59f09e90a862c6843c853f162c21e422f8a6a08ba007c4ab001d0a46252800e851f1284007421383de02b40b4821284eb008413a428b80be007c6c8428988b60e420d9c45f03650a1622e82e6850712441f4427388b60e3a135c45b0725099e22e82ea84af1174172425388ba0ba2127c49107cd091e24883ea841f12441f241b188be06c20dac45f036907ee22c848a83f3124c0fd41eb892607e20e9c4771aed061e22f8d64800b001455e4185800a2b3202bc1ed042d013602b804d19c6341c0628c9d1a46058403e8c61188a01440a58015014627c208dc2e100c9042e1fd8496809b015c0e981eb030a3244619807d18ba028c66b8bef0216015401080ad0026058c6b784b5096e12e42ce859f0b1e13242608519009a00ec107811b030d083e146841f056a0b2c68b418580fa058c0c28c5719122f2461080c502960504285858f097207a20c2c07d02c602b40f78185018a0514285858f041d08465d580a3174506166158c59029601740518143030a02620f5cc9719b633f40f7816d018a0514285858f03d5083e0b181eb89fe00840dd809710bd07a602a8d6e83a7020c02b41bd815a07bc0d7c1af013105be28b850880af015c0b78ce31a46341c6418c9d00be02ac0b08021037e0424590416f82de325c66d8cfd18fe07bc0b680c5028a142c2c784e3013d05be0f481d302c603140b781bd18d905be062802102c607040f581c1018a00840b181ef02de05120f5cc21029605040b7c16f0a1507a60b18cd7191231cc61580ad03de017c0a581430a1e156427980990146021c62c41d3992231ec0e0809f09be167428f811b021207ac0458d19090e346a0b7c58f09fe05ba0dec1ef028a142c2c784ff0042058c039816f8212217a04fc0ad00420704554405780ae05bc64e405780ae336c66b8bdf191231cc03980ad00aa00740f781631552137c27284e30b3a15f42c784b5013e1434296814302f2375204fc01d097615642878e250289015e039816d013e2f2464b8c6d00aa042c02b409f82da008405681bd03de03140a2850b0a12163c2cf84ff0a56217c04f8dd4837b33f40b680ad18f62fbc0858dd8835f05140c2c99509e1025e084809682df338c6918bff1906058402a810b02cb02ac0df85028237088c67e409f8446025e0868bf680e706ec0de8c7280af02c4281404b9652001a022c52f0a9500362ce84ea800f001421f844f08861254003800d16262ae45858785008a2c3402581210f06122c1148b0702b206bc58c8149067201ca025c00503a62ae2022c00d000e00140f48ab8801b001c002843f089e110c24a800d15822d945a1804b16a6015c090848b04522c8c0ac81af029201cc1a08b6b0f06) (q (ReplayFast.packedGroup 6 0xaa010c01f05ea0aa46b48076803301cc641401587061062009c3ef035100360b48b1680170084005800d17de013c619400d810e00a4010800b1866004c64880410086013462e80a3002a089c023805d0182006426a800d1b16026402b80ee802b002c6488c3318ba028c00a8021008600a4026811b1a0e01740e0809f09c2139c071887100c603bc0d380c1197a04940b280e08027043c68d400b8042002c0278c210042002c027804300520134009810d04a1004e0098111189d004e60d802f188a089c00981e9096a00b402a8422805f0434017400b80420104014800b1792050c063803b037e10da01dc2750a02359c0418c6d00b6034a005c02100520134005803b010e084c207803b818a0104021803b1756084402e81af03da21d201dc08301e2010c211816b028231540b08d6118e100be06281ef03760d840a2402180520084648802f021a00ec62e8c330022009c25a8d9b00fa035a01dc10d192201740098027096e214c071807f00ca30cc1a8803a80ff028c619402f804200a40268bef00fe02545f78c91186600bc1138191010e324461980cb028e317400a80390986020c4fb80d7884a31ea065c0a3010e3172017c125197a346c0798c7b005e005c06081ab0146006426e80cb0556131406b803b070a0e1c14682411a1903ce0928cbd0182346c0df842509ce21c40798395073a0974687416d834235c203fc04d00422fbc014807f012b041c023407f8042341c0268bef192200a40dd8095197a049403f819102cb0494041808703920db43db407f809a00840148c911a0e025465e8125186606ec03f4095837605b406080ef0a02359c04f811a80ff02dc04180870392317405186d4808f358465e401980ba0062017c07f18b90086014804d008e00840178c21021a00440b380c5004e12d46c5850704ea05140db81ed043d00be086802e80ab313c13882791896313417e825a805f059c11381e9096a009c008801304c6108a010c047004200a464e810d1842004401384b51b160152010c04700520434023802902ce03140108165005e02b46228011004e12d425b8d8b0a0e214c071827510f6051423981f1011e025403e803b051e31841be806505aa08cc14f822f073a34ea017c029008e05940b380c5004200bc0a281ef03e231140088027096a12dc6c582f910a6038c13a887b08e6092403e8c6084930034126402f82ce008428588671b1e364c6aa8027005e21ec0088249072a104a126c05d01460a3c04d803b00ca0df412682d9046609ba0b2c167018a059464181ef028a142c6c78027002230720b2c16702c9011e0268047044e0e6a109c10f182506f62178c0e82d7028c043840c8283089c0b380c50156017c0d781ed042e06dc1f4828b020a13840c88867028e0502023c029001632740238bc88287043c6544047984210dc0e080b1008e031e0438c56808f059c0628021002a016c06984e109ce359c1488871013a03dc126839504ba3292005c029008e031410980c717fe06f40058142818f031c06281bd001605aa109c167018a028c1098bff042207bc0a2850b13ee027c03e8bb68427084c0438c608427059c06281ef028a142c4fb809f02d7020c0438c5482872edc03e8baa818f031c0418c82818f03c41f54055837609d2023cba30052059c0628c4503de051428589f7013e020c60e4029809a322466b80c717be30ac0a18213009e00441138055055e011c0b58cf3005212d425b800d10a600e4098809900be0b12157c04d19ae031c615814300aa089c6448bdf0426013c008839119660abc25b88530072051c0c88105009e32241d982c580fa31ca02ac22719122f7c109804f0022316402e8055008e05ac67982c50053009c0148105033210bc678827719d501566448bdf18b20174109804f00220b2c25b885301c60152165c213009e0e44659822700220aba162c4b5096e00344298099026200e2157cb351666009c08282ae8427013c00880a318b2089c03e8c73042612d46cd83930515050e0638bdf19ae338c615804f02860044644843d096a00a425f803b07ce33ac1468b351666013416582b18862125a0a1cc8919ae031c5ef8c2b009e004402681430427084c01342af8322055424b4213823a33c20a1c0a318b2028467180ad03de05a4027801d096a12f4283852905f20abc0a18147006e084c0cb841f19e20b14675842f19e60ac4677836f017d0b1613b82c506d202fa109c221042601f4039443d83de05a40068507087a00240a2443d83de02b404c439b8436087416fc1a503f9031e02680c705be0454678436d82aa0a0c22983810362039a185c41b08320c061c18282818f013466b8c891856022c041808718e63164063804305be058600a8160818f028c02f8ced018e32cc0928cf1091e121c2f240c7802a053406342df9ac232ca04bc3f7092d01360268c9719b60c045fb809719fa0fac63f82df009e30f216fc0c5004230f40088027096a12dc42980e300fa317c02e80a3051e019401d82df051a08cc11f8d28860303c40268cfd19b6325c1f5808318fd05860a6830a803300640d5806280ab00ec1a88064809b01540268051186501361b68055021232440b0804d17de059463d8c330022009c25b885301c601f462e805d0146018c01c81a70356051c65e812d01c109be117829e8353) (ReplayFast.packedGroup 6 0x277a2b4c569151e0d243b9456986860d3c3b4456583ce1e72225c44b1161158e19383028ac3158437a834911ad15861a1834f0de5156e03482528ab315644da834713b115661a1834d1365155e6ad848884e701a413945558e3e0d0c390455387ee10da030c23100c2094a2a8c551136a0d543904551869a0d3c38c45018a0223141aa86f48a030d341a786ee82c3102c280886d02c1153e22483ae8a9b24a41a1892a8a97247c1a389288a8b15141a183490e9d1516533834f0e99150e4df8343138115061a389ae8a730fd421b42a187ee0a8229ac3530a6914de1a187648a6b0d141a5875e8a670d141a888c28a630d141a8834b149914be0f387a48a5b0d443a3452b86a21d0a24dc35d093514a61a587068a4f078c386452586f6102c1d0451f869e233228cc3231165145e0d2847f039d14561a587728a270d2c37a450f88fe07ea212c3cf084914361aa8a3e8a170d54460450986a21cfa283c3510e31140e22481fa8a030dec20583e089ff13fc2808737069a1d3a280c34f06aa28f227fc35106960d4c39e44fd8eb20d5452344ed935e0d5438d44e189b2234427689ca89b3138426c44fb83aa255a27cc1e50fa113ae0f184ea897f078c25f44f783aa2492254c4a90dd913d60f087ea89e707943e444f1862a0c8450f44ef83c624d2276c1d5126913ae0f0880689d307544a644e786460c6c53f44e583ce1e6a271c1e303ca1f5a270c1e309bf076447d44ab83c612aa26ec1d911fd136e23782090939136645181dd111912e625c88aa8997132c45444d783ba224226ac1070745131e26388ca89a70ef421844d1863e0c8451744cf87a61222266c407077a1e22265c1dd112513161bf84c4899311ac203849a898f0d0c46644c588ee0ea2261c1e103aa1eea260c3190646282a1b0c1df11250d7e1af8360897f079c36943a184960e8225dc4050f110b9617285ab093912e60ee8894896b101c0b044ab83b2240a254c1dd0dd50c4618e831f06222882225c1dd112d0a2e18e831f1179058e44481dd117900060b18000801b02b400640cb876a032a13ac46b08950596145827481670c9c0b2402181660082253c45303d509a613882688553008c15444a5876a035a01ec04f00791286120825682df033c0b740cd8776033406b40f788aa073a062c0c501ed12661a2835306a21cea0f4c1e9193d1236238846708da2ab2245c47f06fe0ea222bc457077a0f543f044578fca0f0451b444d83fa087a065c37701ae101c06543b180be02ac5cc427384e61144129426984d20ec2225c407074110fe203820902c1059624081648763099460142e786fe0a2213ec27d05ce166a1d6c3770711057e1d8844507590506068838c81330fd41394015875e00541d8403986fe0eba004c383048d000e02e80a3013500060f7814b0006026400080090281000e2798d951b8613145518003007105060af814081ef059c07b443d88be356221bc493092d10c62328488884b08dc211c3790711104e2318488881f0ffc0ad440d873607ea1f5c3390b010fa636083c10bc90f9e1fe80df02b90f960c480d902ad0bde2aa82f687670f9414c439b888a11dc16a439399a606fc63b439181760d242e443878d5e0d0c35443818d5e0df61a5868e86db0d2c3444361990a06fc672435986b21a741ae86aa86b30d641af86b086530cd46bb40658652019216cc2d9016e0d841a480bd0d390d8605e85c085fb350c24e42f980260fc415742d9816e0d3c1a185be85ab0a0c12383ed08350b2e06e82c788a635c2162c3f704dd0abe121829c853f0d541a4867c8523036c0ab418d831a0932147c32500a90a2e0a68149187509d6612814b198909be163829a84c70de41c5416f879a0e2a013c011004d0216042816f00f635f4128c5c906921aa2126c3f902b507de09c81f707c60926172852484670f2c33c422f845e18ec1038622845f0804113c20d0ccd0856100862680530a9c0144085810a01ec10a832702de089c1a285bc844f0d2410ac08500f60cac0b782118b7e0d3c34e408580f605bc03e8055010a1a241a985be83d3318c0518c46810b01ec03e805502de0214108821703d216cc3148623012618ec1038215193d084605e8210842b0c84312421182de0842109c3490b8108461a481f1868617020f6c2cd053507a61a481dd0b6d06ce31c86650307075430e416f80fa02a2042c07b010a05bc032864c82df05bc2da818300ce18140ec8620830705bc2da80850c4202dc31e8183036206be0ea8604830711246bb81dd0c9905be1a4864282d7047c07e416580f20b6c12e830882c311ac24e4117822e2fe40868cde822f0464084811717c905162148143895e16620a0c14b0072269c09f411b88fe115a088c15f030605bc09f40f3842a03be0d281ea81c70cd424740d786ee0e2a069c4070939032e1d180c78576157205ac067036102c603581b0813f11240d8409588f607ea03fc405093901de1f6849680e703246b8406588f235da031c1a303f9016e1c0841c809306840244057831e10d202ac2db050901360d081b28093120403c81cc808f120403c8327060d010e06c816c8083068c0f5403b80da06d2017c5950ae9006600c8073037e338a016c02f015600b2017c02f18d602cc650402f816202b405a8c6e805b02bc0568c84805308b413882550092))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec23b88590772212239bc0dd07d7140c6b842cb878a0fac42c83b7077a215c42d80dd07ea0b2c14443eb87d60f1406e853310b60f4c42443c5878a209c3c0873703be217239bcd750f0221641e38848878b0f1404a885c878b0f140d084b307d50f163c083c510b211fc3c081fb10ba0f6442443eb90ae0f3c4244389884e0fac1c4470b811604ba267c06b036902260fd848f089202240d844ad879208dc190838d1ab6133a160c383075508a60a281ff0451072606e816c80b7063c299843500b60a220accdbf039104fe25a84ad094901161bc82c102b20e2a01fc22d054e008c0558df91aaa01144338853050e04fc049803e8a8b0074570412981d204a2063c0c7074905660648158845305cc11440cb88d6032a107c3ed041d14d629a85448b2f11ec194457b81b60b9a2a9c0d91ae10c16385835312610b1e1988284844b05f411242b181b2061a04cc70b06922522016c3f5013200b406e82c6805b02e401642739aa6352c1388c14805b165c1fa802d047609ca050c7370ab500b62cb855307ea026405b845b05360d9410d800701421e1c05482b100fa021c096802d0af60c443cd80f9060915ee1b2821b0af60d6426f80f9060a195c30781e30d31137e1c084df0696156a2a9c59708b6154a2cbc0b90b2d16961bf859f88fe03e42bb45598ab2156a2cbc45b07ea125c02587b28ab315640ee858e8a8315044d98351137d15ee6288d1d1a5e32b469f800180a200022adc57b099513d623f83ae89e7167c2d244eb80d202a204cc09907ea056c246c3f508b61e5218ec1a509f506a62468782813306a403681a9063a08ec2ad823b08a2026218ec0b9016e0c742758597069a13d218ec31d017213aa18ec31d03ce078c1a68798863b0d3427941a983521f041fa80e105cd06a63e080b7035202e418e47858f0a079c3cb4785913e07943e341a98f7606a4271c3f504dd06a622d83f5086e02dc0d484e30f4e1ffc3fe44e389c60c4c3c2835109e51ffe1a884f589ea231a3fec351137113ce27988a08f7702dc27587bb016e15962b284ea82a304e40a847738ee60c54190899c8a830d142a0406d80da02a2107c411041d05960b28cf9185e053c65c47eb8fd633fc61f814d198d1fae3f58149029e30d23f5cc27029632fa3e6c209040e20823e1c20703e91f061fa845b02e2125a129c06d04a61ede22a81b08b3f167c19187b68f770d2c3d347b983be1f2c1a587d08f47079c0ee87ba8f0b078c3c281e70f46102c3d047b7921a244c18f891a8f670b2421c44f988fe13e23c5c20711d51e163c58785040e1e223cbc1e30f2d0afe15f83e28f53080409c89608acb0d2c18944e58aca22940f287cc86270c4c27288a2858f0b1c144456583c615923cac04b092d1e160f181e70f2913ae275878483530fd40d4452f800e125a271c52f09c6205c0f08a0085170a2c0f1878e8f17079c0f187a107861e5a18ec78f0516078c145878f0f1613ac0f0831d0fc90c1603c825d06091e9e3c589ca8f4b01e40e4479d80ce06d23cdc28b0f1e078c0ea85a58b4a24d23c7c5191356272c18e89ea8a331464190831f13411e364b3820d11f51e2e3fb81e111a1045e08b811d0232043c5eb4787811202a2297c52f11cd13e610d81ca88af115c3f18a35078a28e2275c4eb09f227aa3c2c8e30f3e079c454478388ca2a12369c6d313591df61908345144d13c62788a110636297a3b9c99b063626f23b2c76506420c5450c476594b60c6c506475f889235da1f0c37907c11d3e1a2835112411d361a284d68e8707744ee42d385a60b444e74145880a0514209473f93920774499473d868a23421d0c403074112e61a589c2895712ac25c473b8686252239bc34309ad1c1e03881c885ef0bdc2c846f58f9e07743d946d383c622fa225c44b03b2078c48546d191ce28040ea896289ef13dc4dc44fb8902360a197c32f01ad137627d88e289af13740f184d689bb137445344f789ee231a274c4e911b513be0ee89c689bf137c0ee84ef1119137e26f88a28d8b0d144a146b18912356c13146a3847208dc50442fd85fa15fa344c4ad04c516161ad858485cb0b94343c37907c519061a586408c530d2c3144641868629a2314c3431195189e1b283068bf705ec21445f1919a0d1446b44c986ba13222f7c1d513c117b60be842885770aec2bf453387ea0b9a135c3f504d514c629885ec898f14cc26345ed8bda0d341a18a3a8bdb28f41a38a668237116c1bf811a8b6b11a4232892e8b4b255c18e891a8b4307643da45198b422702145c28b117a238c18e88d08517169414585188b4b22dc19088cc8b430c8c4cd459f92560c84489458d86960d144ec44c1898216340ea81d70fa913060f181e503b21ea2189c1e303ca1f2a188c313062213042cf43138b4a168418945a594ba29d418d8a0e8b430c541908a1a862728c41898a808b3f298c18b8a148adf01a4199856f050916761bd840307c5166e20c83a88a5f14bc4584597869a26e22cac2bd1a71163e1a68343124116363dc81e11211162e199848e803f007c6d5458788fe03e41bf83aa8b0b0d744e7458388fe21da2bec37f04b915ee27d81d903c624022bbc25b075d15d60ec894e8ae3250c1a389228adf111c6c2456b913a236229bc34f0a6d10ee18c8323143d06b621d81ac89f713ec4f544e989d2) (ReplayFast.packedGroup 6 0xb6433286cf041206fc091812102ae05942ff41bf84121b240af81bf0802193426d85a70a4615cc0fa83e103830cfc35441bd837a17920dfc1eb094e153a0dec63905b2059e0ed8664819f022c2474015812a0052061c6ad06861a7a00ac0030d7200c406186cd076a1b0423f80f90029030e35c80c3041e01c2061c00300621b3c36480c3019e03bc326820702ce06842a985ff0272074407c86c1034b10742058d0a82cf03bc326816701d20494126416782ce062c0ab41678bfe1e0c09c8cb8819f0884062c2df0435030e364800300621b3c33280f3031e063432685ff0272030c3c180e90f2a1b0420e840b1985030e00180871afd02be0f0861c80e3207c360400380e2000c05780950d8102be03880750772025433c4075812a1ae2038c003034a0084006839d00bb07ec360400d82062f545df800d083a0b54229844d17b20b640f5802383de18f431082090c9d00360818bdf054e2e7c5df8bd50046014c5f383970d821af4127824707e60fc42298d770bf21a04226805d006e00cc0068bd880bb2efc02e805f175202045d74021888a1124081844d03d6003c16a86350d7a1b2c324839d041a2f62007c08502060f7420e800f0042014c1ce86330d860834323405397aa0f7c5f3402197d60f7c600400f82062ffc5db8bdf0f0e07043194003801e000c224847f0899000e029800300e2003c1ca81a50186005405783a908a2114c1c1830d089a06dc07c80c50042304417a86970bb60f3434a402180420f7c60c8075179900860108bc0818b178435a83cd0d8d02be061801500a6000c038800f034a0c2c20c83f3015e11540e2830d018a087a057c44d01f202ba061c053000601c40d280c308a20c340fd86a90d320bd4608833f1795030e029800300e2003c0d283af018611540e2830d043a087c0c680c580c635d43c180e90d320bd45e940c3875e003c22680f903f6209c35c40af83f61ae42f283cd0d99000e0018053818a06941b28367018611f4067805306d6090c134867880a71ae40578052819f0b6c1928308818b0d9c17f82fb06ca030c35c80af0942014a057c2c508f5014e34786b9034a091434282390cf209b4602400380062f045f78bb117e20d0406740038006033c0298ba3173a0d045d24053801e033c0d280c51792304415680af00a6113403d8d7d08aa1124367830306b60cac3574053872a06dc23f81c702be03d45ef810f02ce0a8c0288053037a2fda062c00f019e06940628281037e01ec23f81c709ea0e0c0fd86c8837f09cc067c0cf00f635f435440cf88fe07ec35440c5834a08b4153800f072a033c0df82870a8e36dc6c9825904aa0bb4132807b036e071c0628bda837f08b4153839504e601ec0df85050a7e09541328bc50682301a139c22d054e0e54176847d04b214f443881bf089a11544af40cf834a003c1ca80cf001e0e540d28241048609cc29e8871037e113403d84550892158a139c22d054e0e5412c825505da09b403d847f038e057c07a82c507ee0d6414d827317c610bc199810f025a17920dfc1b7038e03145df834117c5033e11682a7050e151c6db8d9304b20954176826d00f6090c0db81c7018a2f8419986a880070e540d28bad17362eec5db8341055a02bc11680cf050e151c2a48db71b2a096412a800305e209945d38bb9176a0b8c12140cf976e2e6c146829304822ed2007cd75001d030e1b2806506cd01d6055805f05ea0aa429d8d6700e9005e3d48600801f1b3c0d28023019e1874020864d105a18e4042820d17662e845ff8bc317d6017c0df822d17b203ec082883517a2005c061814d001e0aac06a483597d62e8408f80d917ea052c2ff482d8d7211fc4168826819f1ae40d3883508fe03bc416864d0bca039c0678bd1177a07bc5e748358c72075416c866490670754332482d81f20ebc22981ca904f17941e886788043017c0108bf08f0317f436381390c9506ee0f78bfc834b06ec6ba88270f02069405e821a834b209c0fe81a5017a0872413cbc717da2ff40fc81ef0c9911ee11986cc837706ec23d88218d72207e1dc8678903b1a1414086a88f030d945e387810d5111ee0fd839b08f610740818819981a0e645ee41bb8d820254081863317ba07ec224844d03762ff240bc01317da302460683df0d92131435e480f81b21e72405c3cf08ce1e620b7c6ed0e5205bc36b480793820d3c38d47998aae108a389c3cf0f31145628a87588e231c4c1a483450e211c4e389835312f11c5638a897d069e1c4a38ac34906861c523b7c76b069e2a422aac555069e0d244ec45378a6e1dbc1a48a8a90031bbc1a886f0807b2ac401e47ff869e29d23a6c74d09c11ff60ea891a86c307941b047db83c6183a3e0c0b70a691eee19087da8d131a2403f404582e601123d9c0db07fa0a221d0c3bf0741151600885448f4f0b6c3cdc48100f20c22023c2db008d1e6621283210aad07ce106819f03e515ee1fe857a841f0e0c107402b809e00aa3cbc797023204540878cb08f2f1e5c083811319bd1e5e6648109196d1e5607c8126873f1e1c6788d47073e35423c3c78719ce0e5c6794787873a0e646a440f5883203d420d47838d7217fc068861c8f03302c1a08c0883eb067c0fa411181860524088405787ea015a1e2c3c511f2078c44543c583ba076445042cb878a0b2c42e873710ae)) (q (ReplayFast.packedGroup 6 0x33ec616827100b50056110801900060034007801d004a1b3401085ff032e05f401186c1076a1ae400986c9082e100c6968d2b1a0632646218015054e08b409c8133026e013c00883b10c9a32040e380ee804711fc07c803902510086001800d001e1b3400c801707fa036c17380508033000c006800f0c3a18e44198003001a003c05b8250802f08cc35c400f812a0b640118d7505b2025410e8019001e0094081812d02560084047818b01d2004c20e80530122027400b864e813b081c10486208123326c1ce8c86811f025416c8019004a040c096812b00420874007841b032e0554127808f0c6e075430d40218042185a047c105076a0efc047861f0c9e1b2c35d819d06f6100c06d81f70c01023e2038c931946329c6118cab02d2082c02dc2a7009e1512007c2d9001e0254011c667003218f410d80850c4607ec106847708f2040c1b3865706be1962007c2d90032086c00780230c0a081c04a80850c0607ec23b847902060d9c307835f0c21008e04a82d90032086c0fd847708f20e6c081841d06ce008402987870046075449d83410c5900860ea8632801f003c30f4019803208740fc4019818a03ba007c09503aa18ea006c003001a025416c821d03f6112423c81eb023a0d9c03d821d01f617542e885e70ba617742ed820106bd0036001811d0bc9001604780911731000e0018013001a0014007805b01fa008416f80950d921b042f2864d0f2e00641f385ff0272107402940198bca1874070818d00310086002805b00420032041c3fb03d9016e006809500b5017632181390d49014e0298399072e335202dc003001e0a4400280130d921b042ff837b00b6199402e809d0c9a04e404183f5086a10041f1857905d20bac057861d0842049c11180c902a102be06e8126813b0b7c006405d80b61994001800f052217fc00286c100261b2402e84170d9a100c0be8d0318862fec0a6812119950176001800f002600141fa851c80b7000c00782910bfe001436080130d920034079864d02720174001800f052217fc00986c9001a03cc3268139000a1b0404e812100b6105c36684031a0630e40a78cc280b70fd402d409d8006003c14885ff00261b2400680f30c9a04e400280830137107402b4083800a1b0400180130d92105c366840300a734541ce8cd8801f003c002800d0006004c04a86c90d8201441fa818b0bfe014c1448453088a07f4326813900ba048c6c6405d97da0e5c20e8bf280a7000c006800f012a001436080130d92047c092841d0d9e1e1c2058053073a3032028c095007f1b0436683bf0cf1003e00680950006179400680050042003c332819107ce02ba007c0050d82000c00986c901fa0034079818d0c9a17fc09c8031001d008604a8020800b0034001837f09ea03e400280950bca1b3401ac3d70cf10016001800d09160dfc27a803f006a03e4009845b07ea01440c8809501e61b242ff864d0272001424b4051800600341bf84f501f20f9c0c6850f003d00fe01a80f9007e0fd4299815b0026038404a80630d92179432685ff027204645f4403f8026106200fc01f0bc900d607c8030803f187400cc1e10cc900360018019001a0b641bf801f07ce1ecc07d803908ee06ca00fc197032214cc06e8d750365003e5f6839d17a9003601a81c50006006400f8013083a00340078816806b000c00c82d9003e00d4041850303d500d616c821c803f007c1fe803101b60572010c3e90d99007e01881030026049400f873700c618e436485ff0c9a02140e282d9027219941008392803f0b640cb83f5051211140fd81b28033000c009801903fe007c0108031043a113420e819b0892015c0fd86cd0c721b2436786c1096a11cc1bd81610b4e162419e86a88043007c00c844d001a112402e401f8032000c009845b06fe071422684490a72166a00cc00300260b6400c80210b5e18e43648665019e0214326801f04022f0c5f58ba117fe2fd45d9813b027204f402882a7045a02ac02f803f013a2e641408d95006a026a067c2d90cca033c31c40838cca18e4360810301061934067c0630305020e00f8201073a2f62010c00300320b640108d75001a197a010c0030032004c6ba841d001a020c1fa8434801b000c009841d02062064010800c8107107435f86c30c661af420282091801003e0018013001e008400686bc803f2fb40dd8bc6801b0e740064019810607e406781a5010a004c0d78207037a007c018873702ca04840ea80190c3204e4308833f1919007e0098635027230bc6828d07191a33e463b8051054e05d4055801e837b033c0de85eb07ce0a4430181e10ba106f60188737052207542f441af8c7606bc30083e70522130c30f41af8402004c3658139185e33e40a781791972179c0ea80dd0c3d069606781f90c4200c439b81ae819f07e416c863d05b2188c06780130cc217cc09c866103f6199c23b820d034a197a067c62307ce0a4430381d70ba9020e16c86650c72020c0ed85e48107004c364863905b2199414885ff0106040c09085330d9a07e40be864d040204e467c408385b218e4093866501ba060a00acce1073a34aa001c003002a033c35c881f0d8206f433c83cb0d9a020c0df41c585b2085a041c679043a113410f818f031a02f422a844900c617fc07486af0106022c3f58309062e1a620dfc20f0c72) (q (ReplayFast.packedGroup 6 0x5a00cc029002e000c1e98018805300a401b8651005202dc00e8046805300dc019801d0026005c00183d3007e186c3318029016e171a014c02901e6016a023c29f0b7100fe00183d907860f4c2f1857b0d7d00de0018033014e0f4c0f1861a80670074009801700c60f9c03582d9006e065c10b8085008e00fc054803500660b2c2f585b1050208040498c9c806b00d42f940478026000c36383d300bd00ce09c80330d0618dc14082011a0d005e02380630c860b6432c8053013a005c353801307ce00dc35285f7032e085c042803280a7000c03880cf0bba011c06e8052819f000c1ec866c818b0094055c067015100ce09c817d0066085467c405f802619d2019c13919fa322c63a8c2d19f209fc055805f0066080c10089fe806f0f9c0cb801300c6000c6c080c50d06198c2e387810bfa00dc24381e7186a178c06e870a818b36040d0800307aa0f4c06280cf01aa05f406d813901c230b401b85b881c312cc2ec40db80c612cc2e940d587ce12cc2e640cf802612cc2f040c58966175204ec0470006005c35383fb07aa027406e85dc815f17a40f185f2814f078c304400f8006003c33883c30d65027600180170d4e0b9c1de86a080a7000c299805281370a7c2df409183c6196a047c08f00060f3c1e986b6811f000c33b83c90ce102060ec863080b7076431b4047808e016c162869d06da000c00e80718d3e0f3c336405b8c22000c14f85bf016e016a023c0470005016e0f1865880a71a841e1866c80a3078c32a40478d4e0f4c336403f8006018c32583d30c7d00a62fe878100521a0a00ec3fb003900d62db86610cb2194c31e802b827200a601b8c33183e0a040498648804b00941a98355069e19ec162868a804b16f41a8834b0b760b142e04023868e0d0c33482c50cdd00861a78349053e0b1434e401d84760a7200cc3450cd5005e00186a707921a7a00ac0150cfe0d0c33e4015868e0d3434e40098012039a007c003079e0edc339400b8692170a004c18b01d1000e00580150d0a003c35480090d5e000c164867904b60ae416d832700aa095c12080130d920a046a78279010e303a00ac00906ca003c00a800908ba000c6b5825b059a0b6c193804707ee0c1c21b8084802b002c14b829b0d720fdc23d400f80120e04005c0031aea0972004c0030012019412d400980120b1434283470d51002600585ff001202ec2e486cd001e056c0c480350bc9003e1ff83550d0900361f983008017002405d85c9001e03cc32686cd00161b24009801680171b3436783dd0272101420c8c93014e30e2004c00f018a000c006800f00121994077864d0d921b343678419080a081c69e81c11945002633286cd07ba0c0400483f307e20e9c16f85ff032e1a1400586cf043619340be82070031003e366800d000618e400783dd060200241f983f1074e17fc342800b0d9e00543328197043a05f41048019852a30ea00ac0bb00230d542e4400f8d9a000c33c86a907ae0f2c2f286b90afa1ecc2ff83910cca065c0be86650d9218e436686cf0832087420282091a4d003612e8003801e00340018095034212cc00a88210d81000e00a800f00c60034001864d0c8e1cdc32283b90c7d000e006800f05b2005400180250022199400c865e80230054007800d0006009411080110032003c00a8103001a000c012812b01ba208200cc063042e040c095801901b202440fd847907360d9c20e839f00a624ec1a0805d0bed004600780630442085c00a8103001a041400180250d8218cc100812b002203642fc8139081a1af200acd750029006600c82270c45006604e82010c7500561ca800f00c600340828003004a193400a8639003200742a982d90bfe0714332820100121b2409c8011985e00440278d070052341200ec44908a60ea200cc003004a003400780150c72018c3268395034e041400c814707ca03641f38665042e055c0ae86b90402062c1f983ff0d9a1b2434283cb0042007409e82951a0d008640e8c44803b013c008802b096e0a9406a8ccd0052333a00cc0850c72193400e82d90bfe0714332820100321b340cb817d192a33e46908c3b1a4631f409a8131054e08b4027801107610066200820f0d921b3c09c81f313f2136a00ac0630c9a068407c855302be13d4096812b0bfe10041ba838302e60324364815102720afc288400f801a000c012800f003200543328021007e11fc07c802302be063c07a403f800600340078021002a1994012803f031e04bc0748013013500fe001800d001e00fa010c00d0032000c00780150cca00940c4818d052204b436686b901f20ed436040158032000c006800f004a0054010818b05221ae4038803981f204b2010c01900060034012802108fe03e401c80e902550086001800d001e17fc00a841f00320414360808f070a004c01080810d9205cc16f864d0272014c028842f00b609c413b8d10811f000c006800f10410206001800d001e1b042ff8019070a004c364802102e605ac040813905be1932040c015083e000c006800f0c3a00640db810500a2013c008805b04f209c465d8d13191e06ac1c78c5b010231e202dc01107b600ac15a84bc80a30dec0a98c310a220e5c15f40218006003400786c100261b241bd801507ea006430e810505be193409c843508020f8c2bc82eb08420814101822319fa) (ReplayFast.packedGroup 6 0x279c4ea818312d904462418233020a000c17d8063040202f410f822108c609dc0388081860a24c44ad879d019212b2038c4130b2615cc23184bb080a051404080710d0e05fc358817d0272044213bc0030826164c100823905c613bc1a28742844302f4100806300be0c0c17f8300843f02f4100806306420c0c231821f04ee23b4414893111f6081c110421f89de118c202827903ba259c41e878d043d09e60ee82788607080449b81dd017a2732180c345129d08e600184130b22350c23181dd04710bfe00184690912164c17181dd13f50b8e291855f084a0b8a17dc055015614d217bc76f06860d243ba42f585ea0d4c1a2870485eb24a41a48700858f01ac3db82c685e318ac0ee865685db26dc1a689e285d70774036855485d31c241a4894485cb24b41a5895085c7077407042d7840e12ea16ac54d06961b12165ca7b06a61dea164c2c913790a3e147800308461e642ae852101c20c54164c3530e390a3e3938353138d06f60de89bc8473020411c42658b660d3c317420180d60a3a070c0e11399005e100801704c90b0640083530a150a46148852b0ea90a461a98355148506de14881b6857f0c7c18a88d2856b077425c89e285530aa415a42b98556077414442b58a1a1d42100c0170ea500fe01f8351124e26ec1008976855b0ab43ad83510e910ab61a9835514910aae27683530a0d0a06140892b069e1c02154c3530a11028e3d180a281c320f44b380e1138d0a9e1aa84a885130a2448f83550e010a261a983510dfd014e14480530fe10a9606e879c85470d541a48920853f0f141aa86ec852f0d541e2429583c61bea149c353068a1d9a148c35306a21d12144c35306961b7a143c3530375013e02786fa850b23f40f1888e85030d4c294405f80be27ba13fc3530e4509e64e18321134509de48a8321125909ce1bf8576848f091c28f86f084b3096452a835114e106fe19181be84e30d241aa8a4e8127024c4e88315138109b60f1850084d30d2c3ec41f583ea2692132c3510e8109661a5834d1481095e0f188d484ab29a41a48750849b10ec516424786a6144a122c353068a1d8211cc9ed00fe27ba11ac23511ee077c3e3423583ba079c3d54205869624320d6c205035908ce33c822d85b218940ee8650844f0fdc7194221880a087e09c82e484170d4c37e4045880a01120d4c20b0e5d049e0d488f70352049c4b241a983520804028891c809b01ac026421d80d635fa10bc6fd069224420b1c16306aa0d3c50341638e660d3439641038206058c47b81d9113d0856091834302d1083e51583191439082e39a83150e6106b60d68a0282c7078c0b141af835e26a2102c35306a21cb2101c45f00ed07e6064826283ef07fc437415d87fe0572022c4af008a10a20fac1e3117107ce22e807683df0dec1d041438856050c24441eb8aae0e320e3c3bb075907162018426816301ac05884550509070611a80da837f2a842688a7282430484018418180c6086a0bcc1790302220a0bbc46702ed06de0db8756837b0b5c4df41bb837606f437d81df0e5506f60ed81e70e1906ee36a86e303ba1b5a0dbc49906aa29120d9c8130f2205f43ea41af83c622ea0d2c1a50e8a0d3c52b402f89a600bc2ce41ad86aa0d44397414989fa0d4c296413b829204ea0d5c44908a60eaa0d4c05112e5028e48581df0fad013e29386ea8003028c0004027809e009a0d2c34d06aa1dc20cec80706a60d2c3904085878a13da040c0810109060e106849e82ef11a42318940815b11b424d4001815a00020bac3270f4d05ae241816a80bb12440018b83163635745ca834109262ca45af849502b6128c02e8b4e82d7118c0d4416989ae13a207bc44701ed0156035805482cb05dc204842882c30f4423a824b06ee03b41d2415f880e168a0a8c56b017205420a9c2f70911054646c83490ded053e12f8d4c829b0f1c0768ce882930524555840b155d05262028407154d04f622586d082772ab455a84031565039e20380e6826f1d7c6b84135833e1622099c0c90f3904c6068855f0a3606b41c5412f8462202a096c207093d04ae3518a13046a2912094c42d092d049e100820d1359049609c859c8247156c26e411f823e0ed41df87de823f1f841e58808820726ac48d81d51179036e06d83cf0aad01de248807681eb118c355409d813a31046148149186d03be22384550399039e1da837707110156193805481c304e40f940db879e0e3206ac51506a61ffa067c3ff053502a622984450395027604e8d01029a332204ec14f02963302049c319063e26f2047c7f9040e1efa042c95d13de08044c440818102240c106896a8103082410388f080e301c44118831041a211a038c7cd105e080441c405f83ba2572004c00902b9016e20882c080a70d2c1a786da80a308243c5403f926e25ec10089cc80330cd41968362802f0d4c1aa8a408017078c2e74003801600640018483005a005c00e8024806f086c3d240178032002c00b8003090600b400740338c16078c329402380a21832007c021068e16ea005c00300160f3c00c8023002d002e001800b0c2a003c0f1865c801f00cc00586150032000c0c6818f01d2003c3ca80808067002c30a800303ca177a005c2d9002e000c32e80331b02002a019c1dd0c61006600c808e805318dc0ee866280330064014868d068a)))) (q (q (ReplayFast.packedGroup 6 0xb1c16c830f066a02c40a481b7007e0ab4266801681630b640e281d3016206fa0e2c1b505b20cd419881bf857205220dec3ef050506d616c80be82973424692814b1891063e1f6824e807f0aac01f82090511060e017814882fb1d1c1a48a5082bf0aa40db8017027e0ab20adc46b02bd04ce1ff81ec825b003420c40019a6232bc68f8d4118d200046294047808e1222086cc17021a33da015c6750cd218fc2fa85b9005619b2023c59905c2011a088c77d031d040e3fb83530dc503d61a983450ed1017e268805f1425026e53583490ead011e02380f50222026c09681030a4a0d243a4412d94960d2439c4111868e0d543b5875d0a4a1d8a04dc2710e81003e007809a8207294c5028525149d03163ad834914dd00a60628355005103d623380f506920d1c39c40e1837e26cc1a487188143028437983450de102861a983491195026636e83450db5021e38d8349137d0206122825480cf1db41a48a8880ab1b7c1a487fa809f119423389d2805f00bc0278099017200bc027873b12a9013e0178081009e015401780b9003a021a027c02f00aa013c033808185ea02e402a4067866208040358267046202e41748217010224e41a48702809f12ac017848300ce013c3a640698e9e152a027c4831af6013a033c055005e120c1428467039e120c033804f82fa013a033c483066235ec034828504ce04440814055805e019c02a801d05a9015601784830142038402a84f281c302840178003025a0a04172879d01921ac423280e1069624044a981e700421ed2070c02f11f6079c070412d814200bc036826480ab015448740a189060282070c02f0f5e00842da4067805e163c2b8402f83ba00ba022c19902b500be33081dd00ce120c0c18055008a04b40f4813303be0384143806703060154022812d03d204cc0ef80e100420d4c39486e50e1e1c9438b8139064200ba099c12d00ce04cc0c18055058a0672096c0b9030604b4152806700aa1ee2096c04500ce04cc0c1805508d206d40e281e9058a077c07081bd04fd03863e5802101c2092409641e980c6060a0e2c1b500ce07bc0c141b58172060c3ce80c9000611a4033805509061e3c35882b4808b060c1f3800300ce04cc0c180ab07fe01540f882c5008a09fc001818300ce04cc02a83ff03e20b140f4804480ff0d4c0e2404588d2272402289cd0b5601fc0ef81b50f1907c60338183015607be02a819c83d311a40dec7130459060e0de81d90305073e27087130205011602289c2837b019c6bd80b90906137a099c1dd026500261fc800902b504ce2a0813300ce35ec10081bc837f0d541a3871e826707742a881dd0266019c6bd8518836b0ac43e5413383ba154409980671af606d415287b8835306a44d7834d138106d60338d7b09b206a61a58351136904ce0d482ed0aa211a400181330d6106a6241855880cf077403341a383460c8418d88c8834722d418a88b28337120c3a5831b0351063e530831b142505de191831b14f9031637783470de501ce15f88c906322332033c48300ce05dc039818f0346077c0df846900ce05dc039819b031e068c06e81870ee6008400184890b320f9c17082c9018a0d4c0da8716838b0d1438f41a3866201ac1f382670476068a0dec1d9053d06d639480430e49066e0da817700e6066c0de80670906077c0dfc1bb06a61f2a0dec0dd04d60b1411f41b5836a066a03dc03100f5066e039817700ce076437684e3052d01ce03381bf00e61c8c1a989c280e7000c234818f037e06f403985930ee61222039c3790abe1624131819b00e501164e48045139906f616981bc837f063c0dac2c702ed068e0318034831f076403381838dda05f61a484d680f70cc403d808c82ef1554033c0b900cd0316062873f005e2712033c4690006120c0bb809303be019c24485930abe05f40c1834b09c20a943e540678006120c4e089d102461f441688067036206d401082a5033603244f289e306f60cba0c1c483069613844e181f9036905f603381d90696228a0bbc1d900da181a097c6fb06aa23e2096c83d13922714092896681b30af40e240c592ce04e441e408785461bfc1a3870481030c6c405404388e207ba014c3491185008601080290aa6113c21e402980420364267880f0102008402180d9099e203c15c40218042037417383fb03920a942678029010302f427f402985ce0fec15c4021805200840408d7f031e021c01c40818102008616c8029004202e406282c5057103160358331058a09041334021804203140144021805201b401081f10b7d00a603e802882230c6c097402985b200a202fc483037d00a6014805f00fb11fc0d080f9039e01f46bf408188fe03e40d08181039501c60c18a23062a285a02fc4830466044416c806300be05dc0828003034601c4096817d010204b40be8177047213bc11b84ad01921e740ee828e82fb0864035833100da192411781e90b8904b60018177091216446a1817d11e62554482812d1279068e18d82f080bf05dc0d182d900bd068e00181a31af2061c05a80c9030612242c9855f0596098c53b83530eed060e18d832114c9017e0bb818300be087c11082ff126e1c4c4b04221843201ac198806d0b96193c11781e8843f000c2448599095e087c17582fe843f256441785951215060e18d869a82ff08a425d417d83ba) (ReplayFast.packedGroup 6 0xd0c18c875c8023000c20985930a46157c066871501a2014c09880d7059e115400885c100ce02940fb85828023000c20985911a860d3c1a1875d00221d8a02dc0ab06860d143f8401181f20042029c55f026201840a040458b1a150a01cc149062a1eea013cd81004e079c0ce4027802e014a008c003093e0d740ff8707018d003624485930abe1e640a0815080130b640068009002e00441ff82c50089004616c80091b02009c2418010804f00341638008801b0314004c009017a009c00681bd016e0022013c009016e009c0ae8080804f1174001802702aa35840c28496804f002405b800d081e016a006c009031a000c0828189004e03e43ca80c9001a00e427d812d035500e61ca814709060c4419b8cf51a3e0d5c358846308ce2a0c1a58a64801b00240c48027007203e40e881ff0f2a03240c6800302be003405b812f00be14dc0bf82f680bf12140a986890305009e0048189004e055c03f818d00060324099805f010a04ac0f54027801206340998009004e01fc0d48003010a032403784890b26157c252825880df01e4187808b0242023405b806e811701e407b825d0f35009e004802707fe01fc241800306220cdc5c88b8f092d009e03f84830622000c19b818d070a08f46a2812b016e009a03fc18d026602dc059818d034a009e04080c902d6062400180270912164c2af84a502c607040d6402782a6009c065813f01d607fc0ac402782ee083a004c00b001203e40da800901f2167c16f821b0151002600480b9004e02cc03f4027801202e4013808b09ca0024001878504c20c6c1258d4d066201fa013c00901720024013818b044e05e4013818b07f210d40f9841c804f002405c804f0012000c01384e50f0a0c6c24485930abe022c1bb824b02de024c1a9831281270cc40a7408b8336078c0f387a0804f013c004814700060e140828029051a0ffc157829d05360cc411882b300e6009c0d786d301ce07d2013c31b18a61224013827c80e71f6c32b403d8462036a004c483001200f46bd8565020a002401e8d7b00f212040a3800300e60a340be8093039a21946ac8b8f15d2022c0138aca8127113c2208d5880e7002401e8d7b0a6100f600480b3012500260018385009e0384275800900e6068c24480cf081e166401e82b302e612bc21540e181c20e1400440e1826603820b7c4bf02dd03166c080c4837b014c0f28246836f03e40dac7a5063a086a042c46308ca0212077c55503c61582050c21b01dd00f605081e3007902864f4834b139101fe05081e300fd024e0ce81e3048d01ce04981e300e5049640681250f8904f605b8076822318a42f84085810a2962051c4830146005c09e407789060b640888017037601dc0ef81dd06921f3a03bc26502220b64163807682230b6426b811103b207741a486ec82230b6426b811106920a5203ec1090195015602a834f00f904be097834306921dc2097ca8d069e1d9a066c0cd06860d2437440cd90c60d3c373408586a229e2040c08105b200a2040c16d05b2033416c8085025e02043e4412f85b2021424183550375021616c812f05b2120c00b82a7010904be0ec81e3025d06ce1bb83390676135406b41ad94aa0d3c3a041a98312055a058c3770161068e0d481e3098d066e3e981e5115903861368550801703840f3800a81c3181c0f285d4805303840f180288307139c126404f88ce119412b804e82fb120c14541798556078c1604125824a20420a9c15306320c8c511415382a628ca02dc50103ca016a0afc2db064e120403c862682a70c6c54141498fb20c6c3f6413786c216843cf41118dd60d2444840f5897613343bc403d919e0d2c4704027807a009a069c77303c6068a047c7f90f961fcc04780d30fe903760b6802e819b077c0f3812e805f004c16c802e813302640d940c788ce054a062c21d0a69004600b804900fe079c008409982f227f40bc8098816311cc07683bb018e0332055c7ef06961fea04cc17b108902060ee87ac80fb0d0c36e405b80aa0d0c1a687e8809302641a483530fdd011e125814c807f0f5c22b40218d1e0d143544017802e025401f40178042005c0438017058e15a2010cd81007d0046008817c802f005c0e4803e802f005c0238021007e11fc07c805a808f00fc02381a103f9011e01f821d002e011c1fb826f007e360429a4047807e087401f804705b2086c0244047807e3604001807d008e1d940d683210692066a023c16b008e0a4203ec203002f00fc10e803f00fa00fc0d081fd007e0b6400b80718302012200bc2d9007e000c00b80ab1b0202040b580c501921dcc278807102221a2410387108157018c062803f1b020b6429a80b101921c4403f80ab040e057a00bc03f043a005a062c16d007d005e01f8d81002d026e1bb83a2802f018c01f81a105b2005c07c84f8802f0b6400185350e2201fc04d80ab05ae081c266801701622a4c1a48778815703141a980aa81370a4c04d40ab868a1daa03bc07700fd00fe055803e80ef077417a403f80c606d4071803f036a0b1401f81b5058e0b6422f814900ee00ba01fc1b5007e02c416380e305b200bc04340b1858e0be2043c0f514da0d243ac407f80fe021a01fc1b5058e0b6401f873701ba35c422981bd030500fe0da82c705b206dc05882ab007e0a240af81dd019204dc0a441b7836a)) (q (ReplayFast.packedGroup 6 0xd5404b8920803f0cd400f404f800216141ae81db1271012e0868cf71ac2018201ec00113b6076c4a3403b8002253c01e880505b200ea022c58b0087038c009403d807a2a7c00b88dd0b160254537894f06a61dac05b85ee807b005c46e80010ae900ee0ed89e0804b004c000813d006e118c24180771af6009400b803b04a6010c064803d046500960008483027a009424183430065010e00087b0807f000403b4039800206ea01bc001014500d600084c0806700040b4403182e20a82015c9a1008e2742014c0290046238a014c561000202dc2654027800204da012c001027a048a011c01f091d00866bb801f8666004a00ec3f5003a0dc42468438803b0fd422d801d06de10e4219804b025100761b983f508b6125c02e845b07ea14ba00dc1db000d004e3e08045002600040ea82d48027044400b805b0002076c16a400f80020852003c001000d001600084aa80070b64001800f0c12001407189a1069e1c5c1a5856f1335003e304800103aa1892002c001000a078c3fe4005800223dc0ec89aa80070004001891d0002000c00b823512361eac0098913001e001448a804d0035001600080030026244c00b87ab001e08d448d83e7000a0f0400d40058002000c009891311ee003c00b823512362094002801b922e074c1998204800b0004203846b0009004e0008003002e08d4071891a800b00440ff804100a1000e0008017046a004c0ed87e50006038c3ee4003802e004c0ed87e70026076c00b801d0fc2003c104843f0b5a0bcc00183e7044a1dfa001c01303b6005c00e87e1001e10fc2d584af0b520cec2d385230abe101c10484730bae00043ef8003023e0ddc1d680c902b6026c214816504ea08ac00d81870f3a0adc02c81b901821ef436c80050f85007600b8001046a004c0ed87e508ee35dc00b833304d1004e0008017046a003c3e389ab0026268c4d6804d134a11dc19489a1003e35da009c00f00260f9c41d4013802626840008017046a26ac00e801f8666009a00ec001002e08d44d587c7135a11bc0e989a5080e0f044d680170f8e00042fd857f1a8612740ff8041024d004e0008017046a26ac03283351aee112405a871706a6266c035807a801f000448c800f05b226a2007c00f03aa22ea007c01705b21f8c4d4800103b62462006c0df01b900260008888800f25341a18957069202e438640038fbe1f8c3d587c70fc21f9c104813e80030004249800705b2086a000c00d05b201c4006801705b2007c2cb8009002a0684000800305ba046a001c001001a005c16c8d810012007c2cb801507ce004c0c081a101fa072c2308003058a003a001c01701fa096c018819100c6000c01f81170072010a000c2d9001a005c004801f0b2e00541f38191002606046c08063000601ac00e8331006a00ac000802103ce0c6c2ed402180061b3c32685ff040e052a00fc0c5001900562ef865d03ce1ae2006c055001a00546be800b036e0b7c02940159afa002c03c801501f2145c01b40158166017c6be8024801b015400685970016002403a85a500120154006859700ea0054010800301a6013c0378073004612242cc82c306a200cc1fd83b3053a0acc118827b0c2e078c32f40158b2e002403a801d017200a4128400d80aa003404a800900ea00b405f400d80aa002400a80570026002c12d808500aa0032005c00b003d015e30a85df03c2197200ac00d08fe03e41398009012a01d2006c01500ae004c04a800d00bf019c02f40758c2a19740f186b8802b005402b400d8d821b2434c86cd0d5e003433c4055817a02dc04a807500aa020203ac01500aa002430a85df03ca01d202ac0bd00aa03e46ba847f0006015c0098587080201f403c87a51aae07fc20c815f005a189c18780870f121aac1a2869080fb015c2d2805480af00240614055817a0154009841d00ae0054041853080ab025400486b30d72015400486ad02be190202ac0090d5a000c34a8319086216446a186bb015a102c26484010d6a063c35b4015803a0052021c4890b22350c2cc84af05c2164c2b98017011e01f41a986d900861b8201fc41503260264081813b00aa00fc03f408588321312040c1bd01a9010e07a808104461c9416480430e4d02062148145080e1de203fca3911062a1c5558997155e092c03f400d877e003203fc1391a2901f63c98125102901860848d3280ab105409d8d34809b0f34235840703661604214811300f9009e1a5899a8013009c004804c80a70cac03c825d01421e6a026c59701720942013c09500120e1a012c6af04ba05d41be401185fa17b2006c0d90576010a004c00900060e1400680e5002205b4005802501760204162819501390046008800d016e0e1400480e502da0152012c5cd03ca17a2008c38500120034072800b009a009a006c011017a0032008c0110012005c006838501d202dc04082430532009416640118012003405b815f00220184029869280c30c64109869c802303cc05b80170ac2004417b400d870a002400b80e90006018403f8023001a0c84037400d804602bc1c280e90172020416282f9032e1fac195807300de119c11b800c80ff01fc0db80b280ff0cc400b80af0172020416281970fd601cc18d806f814e1942030c01700be0184033c34b0045018627580ee80bf0244309405580aa07942b04053869e) (q (ReplayFast.packedGroup 5 0x140038024800b04f42418005002e0052001c003001215bc0218003801202dc0018001001600cc00b86f480170b644ef8001129a07540ed88db002e200a004c2110016002407180328017000403b80bd008a15a2004c00b002e0024014801700060122005c2d90002005c00186f48013000c4014007817201da001c003020a000407d400381e2045c001810505b20662001c2d9000e000c0ef8166800f0224001801f000e077c0ed8001002222ac457889f116211646ba8d7d08de22b445280ed06ee092c0b080b10ace15b440d855f09620fe400488a3066610dc12f82191132067c106813503860bbc69b4009846e071a003c00303be076c00f810500020b6400388af1aea35f44568101114a097c023889e800f000c0ef82d903b6001c00e802713d5001e16c801d0006076c08280011aea07ec0148d7d0202110c0068261000e002401589e48013116c1ae89bd06a2042c4d84007935a27d402389d68007000c00381e70016000416c88f68007002c00080090052243400c80030062082a00cc0090052000403440098016007c004400b8016006400380b9007d0066071800a801b04140008d75091e040400c801a8017008c16c8105000e000401281e70016241c00a8901005a0d3c01c400b85b2008c01083d7020a00040058007006e079c00684631202208c15e832302f6050a010c2d9020a008400a8025000d00a66c2806b013d00860008013004e25644a88d85009a11dc4a9401f808a041401a81a70023004400f848f0042075c0ef802906921be2014c02103ae02ec014402786860042010c021003e000405d848f0022009c1a4870c804f02ec00081e506921baa010c01f091e009a00fc01f004200ec0eb8027802204141a18026807700840f281d70022000401d4021802200040148331007a077c010403d802200f4014c011068600a201ec3310e7900ee19883451269009e000802712ad00861a2888c8037006c08781070096334200dccf7022a047408c8cb517c6358466e401185b2000402988ff03ce006c00889450042250c02883288043000402988ff03ce006c0f08891004211240d8806b007500861b4802080770d2c49440118002014c47f81e7003635d4029800111fe0784448803b020a079c00d803d00aa037c07f882b0022252c00e848f1afa250c00c804f12220f1c02540118002014c47f81e1112200ec23583c1080e00440ff8207008223ba02ac053000223fc0f0889103ce0fac00d405383be076c4ef81fb03b6077c4ef8105000211e423b89cf01fe00f44cf824b04c20532028c03b08ee00f402684490886000422c894b11fe078444880b50e0a) (ReplayFast.packedGroup 1 0x10006004a000c58b0001000e071800180020014003806d0005001e05c800e800b02dc0004003800202e4009400180060d242e48001005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20393 : (runProg 6 (evenMask 217) (s20393,get4 s20393 0) p20393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h64 h69 h76 h80 h87 h94 h100 h109 h116 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s20393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5169 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1554,(R Z5652 u127 127),Z1554,Z1554⟩,⟨Z2825,Z6855,Z2825,Z2825⟩,(R (R u69 Z4252 69) u127 127)⟩,⟨⟨(R u76 Z576 76),(R Z5309 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨(R u121 Z3060 121),Z7247,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4536 69)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5436,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2233,Z6216,Z2233,Z2233⟩,⟨Z3503,(R (R Z7641 u85 85) u116 116),Z3503,Z3503⟩,Z4956⟩,⟨⟨Z1200,(R Z5562 u109 109),Z1200,Z1200⟩,⟨(R u121 Z2538 121),(R Z6664 u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3828,Z5062⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5208,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1606,(R Z5678 u100 100),Z1606,Z1606⟩,⟨Z2884,(R (R (R Z6926 u70 70) u77 77) u101 101),Z2884,Z2884⟩,(R u69 Z4316 69)⟩,⟨⟨Z652,Z5341,Z652,Z652⟩,⟨(R u7 Z1984 7),Z5850,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,(R Z7367 u77 77),Z3317,Z3317⟩,(R (R u69 Z4632 69) u109 109)⟩,⟨⟨Z999,(R Z5456 u109 109),Z999,Z999⟩,⟨Z2256,Z6360,Z2256,Z2256⟩,⟨Z3589,Z7698,Z3589,Z3589⟩,Z4984⟩,⟨⟨(R u121 Z1265 121),(R Z5591 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2634,(R Z6722 u70 70),Z2634,Z2634⟩,Z3875,Z5083⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5241,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z5712,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2953 121),(R (R Z6990 u70 70) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4380 69)⟩,⟨⟨(R u1 Z814 1),Z5363,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2054,Z5996,Z2054,Z2054⟩,⟨Z3373,(R (R Z7510 u85 85) u116 116),Z3373,Z3373⟩,(R u69 Z4704 69)⟩,⟨⟨(R Z1046 u5 5),(R Z5480 u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2310,(R Z6452 u85 85),Z2310,Z2310⟩,⟨Z3656,(R Z7792 u116 116),Z3656,Z3656⟩,Z5007⟩,⟨⟨Z1358,Z5610,Z1358,Z1358⟩,⟨Z2673,(R (R Z6767 u77 77) u85 85),Z2673,Z2673⟩,(R u69 Z4096 69),(R Z5107 u109 109)⟩⟩,⟨⟨⟨Z440,Z5280,Z440,Z440⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5758,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z3018,(R Z7139 u101 101),Z3018,Z3018⟩,(R u69 Z4456 69)⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5400,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R u46 Z2149 46),(R (R Z6080 u70 70) u101 101),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3424,Z7587,Z3424,Z3424⟩,Z4918⟩,⟨⟨(R u7 Z1135 7),(R Z5505 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2425,Z6532,Z2425,Z2425⟩,Z3778,(R Z5030 u109 109)⟩,⟨⟨(R u28 Z1405 28),(R (R Z5631 u109 109) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6814,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R u69 Z4176 69),(R Z5133 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1560,(R Z5660 u100 100),Z1560,Z1560⟩,⟨Z2832,(R Z6863 u101 101),Z2832,Z2832⟩,(R (R u69 Z4268 69) u100 100)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5315 u100 100),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1895 u5 5),(R Z5818 u109 109),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7326 u77 77) u101 101),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R u69 Z4560 69) u109 109)⟩,⟨⟨(R u28 Z975 28),Z5441,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2239,(R Z6244 u77 77),Z2239,Z2239⟩,⟨Z3519,(R (R Z7658 u85 85) u116 116),Z3519,Z3519⟩,Z4960⟩,⟨⟨Z1219,(R Z5576 u127 127),Z1219,Z1219⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6684 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3835,Z5067⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5212,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5686 u100 100) u109 109) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6957 u70 70) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R u69 Z4332 69)⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z5345,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u7 Z1992 7),(R Z5865 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R (R (R Z7386 u77 77) u101 101) u116 116),Z3322,Z3322⟩,(R (R u69 Z4644 69) u109 109)⟩,⟨⟨(R Z1019 u116 116),(R Z5465 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2274,Z6400,Z2274,Z2274⟩,⟨Z3606,(R Z7706 u101 101),Z3606,Z3606⟩,Z4988⟩,⟨⟨(R u28 Z1291 28),(R Z5595 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2660 u116 116),Z6735,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3883,Z5089⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5247 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1771,(R Z5716 u127 127),Z1771,Z1771⟩,⟨(R u121 Z2957 121),(R (R Z7007 u70 70) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4408 69)⟩,⟨⟨Z864,Z5373,Z864,Z864⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6020,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3382,(R Z7520 u116 116),Z3382,Z3382⟩,(R u69 Z4716 69)⟩,⟨⟨Z1077,(R Z5484 u109 109),Z1077,Z1077⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6476 u85 85),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3666,(R Z7822 u101 101),Z3666,Z3666⟩,(R Z5011 u127 127)⟩,⟨⟨(R Z1388 u92 92),Z5614,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2677,(R (R Z6773 u77 77) u101 101),Z2677,Z2677⟩,(R u69 Z4116 69),Z5116⟩⟩,⟨⟨⟨(R u76 Z479 76),(R Z5290 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1824,(R Z5762 u109 109),Z1824,Z1824⟩,⟨(R u57 Z3022 57),(R Z7168 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R u69 Z4472 69) u100 100)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5418,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R Z2187 u110 110),(R (R Z6094 u70 70) u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3430,(R Z7616 u116 116),Z3430,Z3430⟩,Z4930⟩,⟨⟨(R u7 Z1143 7),(R Z5513 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2454,Z6588,Z2454,Z2454⟩,Z3787,(R Z5034 u109 109)⟩,⟨⟨(R u28 (R Z1415 u12 12) 28),Z5635,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6818 u85 85),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,(R u69 Z4192 69),(R Z5140 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5189 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1569,(R Z5668 u100 100),Z1569,Z1569⟩,⟨Z2852,(R Z6871 u101 101),Z2852,Z2852⟩,(R (R u69 Z4284 69) u109 109)⟩,⟨⟨Z605,(R Z5319 u109 109),Z605,Z605⟩,⟨Z1928,(R (R Z5822 u109 109) u127 127),Z1928,Z1928⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R u69 Z4588 69) u127 127)⟩,⟨⟨Z980,(R (R Z5446 u100 100) u109 109),Z980,Z980⟩,⟨Z2243,(R Z6268 u77 77),Z2243,Z2243⟩,⟨Z3527,(R Z7668 u85 85),Z3527,Z3527⟩,Z4969⟩,⟨⟨(R (R Z1229 u72 72) u87 87),Z5581,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R Z2608 u116 116),(R Z6696 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3858,Z5071⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z5222,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1712,(R Z5691 u100 100),Z1712,Z1712⟩,⟨Z2920,(R (R Z6975 u70 70) u85 85),Z2920,Z2920⟩,(R u69 Z4348 69)⟩,⟨⟨(R u7 Z722 7),(R Z5351 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),(R Z5870 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3339,Z7490,Z3339,Z3339⟩,(R (R u69 Z4672 69) u127 127)⟩,⟨⟨Z1025,Z5469,Z1025,Z1025⟩,⟨(R u76 Z2281 76),Z6424,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3619,(R Z7728 u116 116),Z3619,Z3619⟩,(R Z4993 u100 100)⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z5599,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2664 u116 116),(R Z6752 u85 85),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4056 69),Z5093⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5253 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1782,(R Z5730 u109 109),Z1782,Z1782⟩,⟨(R u121 Z2961 121),(R Z7031 u70 70),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R u69 Z4424 69) u100 100)⟩,⟨⟨Z882,Z5380,Z882,Z882⟩,⟨(R u57 Z2086 57),(R Z6036 u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z7564 u116 116),Z3388,Z3388⟩,Z4904⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5488,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6492 u85 85),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3691,(R (R Z7842 u101 101) u116 116),Z3691,Z3691⟩,Z5015⟩,⟨⟨(R Z1392 u92 92),Z5618,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2682,Z6797,Z2682,Z2682⟩,(R u69 Z4132 69),Z5120⟩⟩,⟨⟨⟨Z493,Z5300,Z493,Z493⟩,⟨Z1828,Z5769,Z1828,Z1828⟩,⟨(R u57 Z3032 57),(R Z7209 u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R u69 Z4492 69) u100 100)⟩,⟨⟨Z940,Z5425,Z940,Z940⟩,⟨Z2194,Z6128,Z2194,Z2194⟩,⟨Z3446,(R (R Z7621 u101 101) u116 116),Z3446,Z3446⟩,Z4942⟩,⟨⟨(R u7 Z1149 7),(R Z5528 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u80 Z2498 80),(R Z6632 u101 101),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3801,Z5039⟩,⟨⟨Z1464,Z5643,Z1464,Z1464⟩,⟨(R u126 Z2806 126),(R Z6826 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4201,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5672 u100 100) u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6882,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R u69 Z4300 69)⟩,⟨⟨(R Z620 u5 5),Z5327,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1972 u70 70) u101 101) u110 110),(R Z5832 u109 109),(R (R (R Z1972 u70 70) u101 101) u110 110),(R (R (R Z1972 u70 70) u101 101) u110 110)⟩,⟨Z3231,(R Z7352 u77 77),Z3231,Z3231⟩,(R u69 Z4616 69)⟩,⟨⟨(R u28 Z988 28),(R Z5451 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2248,(R Z6284 u77 77),Z2248,Z2248⟩,⟨Z3547,(R (R Z7674 u85 85) u101 101),Z3547,Z3547⟩,Z4980⟩,⟨⟨(R (R Z1233 u72 72) u87 87),(R Z5585 u127 127),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2620,(R Z6712 u116 116),Z2620,Z2620⟩,Z3862,Z5077⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5234 u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1729,(R Z5705 u100 100),Z1729,Z1729⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z6981 u70 70) u85 85),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R u69 Z4364 69)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5358 u100 100),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z2041,(R Z5968 u77 77),Z2041,Z2041⟩,⟨Z3353,(R Z7503 u85 85),Z3353,Z3353⟩,(R u69 Z4688 69)⟩,⟨⟨Z1032,(R Z5473 u109 109),Z1032,Z1032⟩,⟨(R u46 Z2297 46),Z6436,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3645,Z7779,Z3645,Z3645⟩,Z5003⟩,⟨⟨(R u28 Z1343 28),Z5606,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2669,Z6760,Z2669,Z2669⟩,(R (R u69 Z4076 69) u100 100),Z5100⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5263,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1791,(R Z5746 u127 127),Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7101 u101 101),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R u69 Z4440 69) u109 109)⟩,⟨⟨Z901,(R Z5393 u109 109),Z901,Z901⟩,⟨(R u57 Z2100 57),(R (R Z6056 u70 70) u85 85),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3415,(R Z7577 u85 85),Z3415,Z3415⟩,(R Z4909 u100 100)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R Z5493 u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2402,Z6516,Z2402,Z2402⟩,Z3756,Z5019⟩,⟨⟨(R u28 Z1398 28),(R Z5625 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2686,Z6809,Z2686,Z2686⟩,(R u69 Z4148 69),(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u76 Z529 76),Z5304,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1838,(R Z5782 u127 127),Z1838,Z1838⟩,⟨(R u121 Z3047 121),(R Z7231 u85 85),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R u69 Z4508 69) u100 100)⟩,⟨⟨Z952,Z5432,Z952,Z952⟩,⟨Z2220,Z6192,Z2220,Z2220⟩,⟨Z3495,(R Z7634 u85 85),Z3495,Z3495⟩,Z4950⟩,⟨⟨Z1193,(R Z5543 u109 109),Z1193,Z1193⟩,⟨(R u57 Z2512 57),(R Z6648 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809,Z5047⟩,⟨⟨(R (R Z1495 u85 85) u94 94),Z5648,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u126 Z2813 126),(R Z6837 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R u69 Z4236 69),(R Z5156 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5170 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1555,(R Z5653 u100 100),Z1555,Z1555⟩,⟨Z2826,Z6858,Z2826,Z2826⟩,(R u69 Z4256 69)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5310,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1885,(R Z5801 u127 127),Z1885,Z1885⟩,⟨Z3071,(R Z7259 u101 101),Z3071,Z3071⟩,(R u69 Z4544 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5437,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨Z3505,(R Z7642 u85 85),Z3505,Z3505⟩,Z4957⟩,⟨⟨Z1203,(R Z5563 u109 109),Z1203,Z1203⟩,⟨(R u121 Z2544 121),(R (R Z6668 u101 101) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3829,Z5064⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5209,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1611 28),(R (R Z5679 u100 100) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2885,(R (R Z6931 u70 70) u77 77),Z2885,Z2885⟩,(R u69 Z4320 69)⟩,⟨⟨Z657,Z5342,Z657,Z657⟩,⟨(R u7 Z1986 7),(R Z5859 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,(R Z7369 u77 77),Z3318,Z3318⟩,(R Z4633 u109 109)⟩,⟨⟨Z1002,Z5457,Z1002,Z1002⟩,⟨Z2259,Z6368,Z2259,Z2259⟩,⟨Z3591,(R Z7699 u101 101),Z3591,Z3591⟩,Z4985⟩,⟨⟨(R u121 Z1268 121),(R Z5592 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2635,(R (R Z6725 u70 70) u101 101),Z2635,Z2635⟩,Z3880,Z5084⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5243,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z5713,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2954 121),(R Z6991 u70 70),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R u69 Z4392 69) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5365 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2055,Z6004,Z2055,Z2055⟩,⟨Z3375,(R Z7511 u85 85),Z3375,Z3375⟩,(R (R u69 Z4708 69) u127 127)⟩,⟨⟨(R Z1047 u5 5),(R Z5481 u109 109),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6460 u85 85),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3658,Z7795,Z3658,Z3658⟩,Z5008⟩,⟨⟨Z1367,Z5611,Z1367,Z1367⟩,⟨Z2674,(R Z6770 u77 77),Z2674,Z2674⟩,(R u69 Z4100 69),Z5112⟩⟩,⟨⟨⟨(R Z461 u12 12),(R Z5285 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5759,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u57 Z3019 57),Z7141,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R u69 Z4460 69)⟩,⟨⟨(R Z912 u81 81),Z5401,(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z2177,(R Z6084 u70 70),Z2177,Z2177⟩,⟨Z3425,(R Z7599 u101 101),Z3425,Z3425⟩,Z4919⟩,⟨⟨(R u7 Z1137 7),(R Z5508 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6576,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3780,(R Z5031 u109 109)⟩,⟨⟨(R u28 Z1407 28),Z5632,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6815,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R u69 Z4180 69),(R Z5135 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5184,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1563,(R Z5663 u100 100),Z1563,Z1563⟩,⟨Z2836,Z6866,Z2836,Z2836⟩,(R u69 Z4272 69)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5316,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1897 u5 5),(R Z5819 u109 109),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R Z7332 u77 77) u85 85),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,(R u69 Z4564 69)⟩,⟨⟨Z976,(R Z5442 u127 127),Z976,Z976⟩,⟨Z2240,(R (R Z6248 u77 77) u85 85),Z2240,Z2240⟩,⟨Z3521,(R Z7659 u85 85),Z3521,Z3521⟩,Z4962⟩,⟨⟨Z1221,Z5577,Z1221,Z1221⟩,⟨(R (R Z2582 u54 54) u58 58),Z6688,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3839,Z5068⟩⟩,⟨⟨⟨Z164,(R Z5214 u109 109),Z164,Z164⟩,⟨(R u1 Z1663 1),(R Z5688 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6965 u70 70) u101 101),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R u69 Z4336 69)⟩,⟨⟨(R u7 Z716 7),Z5346,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),Z5866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R (R Z7387 u77 77) u101 101),Z3325,Z3325⟩,(R (R (R u69 Z4648 69) u109 109) u127 127)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5466,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u76 Z2275 76),(R Z6404 u85 85),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3608,Z7717,Z3608,Z3608⟩,Z4989⟩,⟨⟨(R u28 Z1302 28),(R Z5596 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2661 u116 116),(R Z6742 u101 101),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3884,(R Z5090 u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5248 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1773,(R Z5717 u109 109),Z1773,Z1773⟩,⟨(R u121 Z2958 121),(R (R Z7016 u70 70) u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4412 69)⟩,⟨⟨Z873,(R Z5374 u109 109),Z873,Z873⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6022 u116 116),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3384,Z7521,Z3384,Z3384⟩,(R (R u69 Z4720 69) u127 127)⟩,⟨⟨Z1079,(R Z5485 u109 109),Z1079,Z1079⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6480 u85 85),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3670,Z7827,Z3670,Z3670⟩,Z5012⟩,⟨⟨(R Z1389 u92 92),Z5615,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2678,(R Z6776 u77 77),Z2678,Z2678⟩,(R (R u69 Z4120 69) u127 127),Z5117⟩⟩,⟨⟨⟨(R u76 Z482 76),Z5292,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1825,(R Z5765 u109 109),Z1825,Z1825⟩,⟨(R u57 Z3029 57),(R Z7179 u77 77),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R u69 Z4476 69) u100 100)⟩,⟨⟨Z917,(R Z5419 u100 100),Z917,Z917⟩,⟨(R Z2188 u110 110),(R (R Z6096 u70 70) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3441,(R Z7618 u101 101),Z3441,Z3441⟩,Z4937⟩,⟨⟨(R u7 Z1145 7),Z5515,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2485,Z6592,Z2485,Z2485⟩,Z3789,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u28 (R Z1419 u12 12) 28),Z5636,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2771 u85 85) u101 101),(R Z6820 u85 85),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,(R u69 Z4196 69),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5190,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1574,(R Z5669 u100 100),Z1574,Z1574⟩,⟨(R (R Z2872 u103 103) u127 127),(R (R Z6872 u101 101) u116 116),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R u69 Z4288 69)⟩,⟨⟨Z609,Z5320,Z609,Z609⟩,⟨Z1931,(R Z5828 u109 109),Z1931,Z1931⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7342 u77 77) u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R u69 Z4596 69)⟩,⟨⟨(R u28 Z981 28),(R Z5447 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2244,(R (R Z6272 u77 77) u101 101),Z2244,Z2244⟩,⟨Z3534,(R Z7669 u85 85),Z3534,Z3534⟩,(R Z4971 u109 109)⟩,⟨⟨(R Z1230 u87 87),Z5582,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R Z2612 u116 116),Z6700,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3859,(R Z5072 u127 127)⟩⟩,⟨⟨⟨Z263,Z5224,Z263,Z263⟩,⟨Z1717,(R (R Z5692 u100 100) u127 127),Z1717,Z1717⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R (R Z6976 u70 70) u85 85) u101 101),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R u69 Z4352 69)⟩,⟨⟨(R u7 Z723 7),(R Z5353 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2030,(R Z5871 u127 127),Z2030,Z2030⟩,⟨Z3341,(R Z7495 u101 101),Z3341,Z3341⟩,(R u69 Z4676 69)⟩,⟨⟨Z1027,Z5470,Z1027,Z1027⟩,⟨(R u76 Z2284 76),(R Z6426 u101 101),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3620,(R Z7730 u116 116),Z3620,Z3620⟩,(R Z4995 u100 100)⟩,⟨⟨(R Z1339 u94 94),(R Z5600 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,(R u69 Z4064 69),(R Z5094 u109 109)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5254 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1787,(R (R Z5731 u109 109) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2962 121),(R (R Z7032 u70 70) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4428 69)⟩,⟨⟨Z884,Z5383,Z884,Z884⟩,⟨(R u57 Z2089 57),(R (R Z6040 u70 70) u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,(R Z7569 u85 85),Z3390,Z3390⟩,Z4905⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5489,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6500,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3696,(R Z7849 u116 116),Z3696,Z3696⟩,Z5016⟩,⟨⟨Z1393,Z5620,Z1393,Z1393⟩,⟨Z2683,Z6803,Z2683,Z2683⟩,(R u69 Z4136 69),Z5122⟩⟩,⟨⟨⟨(R Z514 u12 12),Z5301,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1835,Z5771,Z1835,Z1835⟩,⟨(R u57 Z3033 57),(R Z7221 u101 101),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R u69 Z4496 69) u100 100)⟩,⟨⟨Z941,Z5427,Z941,Z941⟩,⟨Z2198,(R Z6172 u77 77),Z2198,Z2198⟩,⟨Z3447,(R Z7622 u101 101),Z3447,Z3447⟩,(R Z4944 u109 109)⟩,⟨⟨Z1182,(R (R Z5531 u100 100) u127 127),Z1182,Z1182⟩,⟨(R (R Z2501 u110 110) u128 128),Z6636,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3803,Z5040⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z5644,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2807 126),(R Z6828 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R u69 Z4204 69),Z5152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5195,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5673 u100 100),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z6895 u70 70) u101 101),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R u69 Z4304 69)⟩,⟨⟨(R Z621 u5 5),(R Z5332 u109 109),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u110 110),(R (R Z5834 u109 109) u127 127),(R (R (R Z1974 u70 70) u101 101) u110 110),(R (R (R Z1974 u70 70) u101 101) u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7363 u77 77),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R u69 Z4620 69) u127 127)⟩,⟨⟨Z989,(R Z5452 u100 100),Z989,Z989⟩,⟨Z2250,(R (R Z6288 u77 77) u116 116),Z2250,Z2250⟩,⟨Z3564,(R (R (R Z7676 u85 85) u101 101) u116 116),Z3564,Z3564⟩,Z4981⟩,⟨⟨Z1235,(R Z5588 u100 100),Z1235,Z1235⟩,⟨Z2622,(R Z6714 u70 70),Z2622,Z2622⟩,Z3863,Z5078⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z5235 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1755,(R Z5709 u109 109),Z1755,Z1755⟩,⟨(R u57 Z2946 57),(R Z6983 u70 70),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R u69 Z4368 69) u127 127)⟩,⟨⟨(R u80 Z800 80),(R Z5360 u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2042,Z5980,Z2042,Z2042⟩,⟨Z3357,(R Z7505 u85 85),Z3357,Z3357⟩,(R (R u69 Z4692 69) u127 127)⟩,⟨⟨Z1038,Z5474,Z1038,Z1038⟩,⟨(R u46 Z2299 46),Z6440,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3647,(R (R Z7785 u101 101) u116 116),Z3647,Z3647⟩,(R Z5004 u109 109)⟩,⟨⟨(R u28 Z1346 28),(R Z5607 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2670,Z6761,Z2670,Z2670⟩,(R u69 Z4080 69),(R Z5101 u127 127)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5265,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z5753 u109 109),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7111 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4444 69)⟩,⟨⟨Z903,(R Z5395 u109 109),Z903,Z903⟩,⟨(R u121 Z2112 121),(R Z6060 u70 70),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3417,(R Z7582 u101 101),Z3417,Z3417⟩,Z4911⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5495,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2404,Z6520,Z2404,Z2404⟩,Z3763,(R Z5020 u127 127)⟩,⟨⟨(R u28 Z1399 28),(R Z5627 u109 109),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2692,Z6810,Z2692,Z2692⟩,(R u69 Z4156 69),(R Z5129 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z5305,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1839,(R Z5785 u127 127),Z1839,Z1839⟩,⟨(R u121 Z3048 121),(R (R Z7232 u85 85) u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4516 69)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z5433,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z2222,Z6200,Z2222,Z2222⟩,⟨Z3498,(R Z7636 u85 85),Z3498,Z3498⟩,Z4953⟩,⟨⟨Z1195,(R Z5550 u127 127),Z1195,Z1195⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3821,(R Z5053 u127 127)⟩,⟨⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z5649 u127 127),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R u126 Z2815 126),Z6838,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R u69 Z4240 69),(R Z5165 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5171 u109 109) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1556,(R (R Z5655 u100 100) u109 109),Z1556,Z1556⟩,⟨Z2827,Z6859,Z2827,Z2827⟩,(R u69 Z4260 69)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5311 u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1888,(R Z5810 u127 127),Z1888,Z1888⟩,⟨(R u28 Z3081 28),Z7262,(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R u69 Z4548 69)⟩,⟨⟨Z970,Z5439,Z970,Z970⟩,⟨Z2237,Z6232,Z2237,Z2237⟩,⟨Z3506,(R Z7653 u85 85),Z3506,Z3506⟩,(R Z4958 u109 109)⟩,⟨⟨Z1205,(R Z5564 u109 109),Z1205,Z1205⟩,⟨Z2560,(R Z6672 u101 101),Z2560,Z2560⟩,Z3830,(R Z5065 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5210 u100 100),Z141,Z141⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5683 u100 100) u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2888,(R Z6950 u70 70),Z2888,Z2888⟩,(R (R u69 Z4324 69) u100 100)⟩,⟨⟨(R u46 Z659 46),Z5343,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u7 Z1987 7),Z5863,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3319,(R (R Z7377 u77 77) u101 101),Z3319,Z3319⟩,(R (R u69 Z4636 69) u109 109)⟩,⟨⟨Z1008,Z5462,Z1008,Z1008⟩,⟨Z2269,(R Z6380 u101 101),Z2269,Z2269⟩,⟨Z3594,(R Z7703 u116 116),Z3594,Z3594⟩,Z4986⟩,⟨⟨(R u121 Z1274 121),(R Z5593 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2637,(R Z6728 u70 70),Z2637,Z2637⟩,Z3881,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z5245,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5714,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u121 Z2955 121),(R (R Z7003 u70 70) u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4400 69)⟩,⟨⟨(R u1 Z823 1),Z5366,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2056,(R Z6008 u101 101),Z2056,Z2056⟩,⟨Z3376,Z7513,Z3376,Z3376⟩,Z4709⟩,⟨⟨(R Z1049 u5 5),(R Z5482 u109 109),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6468 u85 85),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3663,(R Z7813 u116 116),Z3663,Z3663⟩,Z5009⟩,⟨⟨Z1378,Z5612,Z1378,Z1378⟩,⟨Z2675,(R Z6771 u77 77),Z2675,Z2675⟩,(R u69 Z4108 69),(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R Z462 u12 12),(R Z5286 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1821,(R Z5760 u127 127),Z1821,Z1821⟩,⟨(R u57 Z3020 57),(R Z7152 u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4464 69)⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z5414 u127 127),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R Z2183 u110 110),(R Z6088 u70 70),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3427,Z7602,Z3427,Z3427⟩,Z4924⟩,⟨⟨(R u7 Z1139 7),(R Z5509 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z6580 u101 101),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3784,(R Z5032 u109 109)⟩,⟨⟨(R u28 Z1409 28),Z5633,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2766 u101 101),(R Z6816 u116 116),(R Z2766 u101 101),(R Z2766 u101 101)⟩,(R u69 Z4184 69),(R Z5136 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5186 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1566,(R (R Z5664 u100 100) u109 109),Z1566,Z1566⟩,⟨Z2839,Z6868,Z2839,Z2839⟩,(R u69 Z4276 69)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5317,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1924,(R Z5820 u109 109),Z1924,Z1924⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7334 u77 77) u85 85),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R u69 Z4580 69)⟩,⟨⟨(R u28 Z978 28),(R Z5444 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2241,(R Z6252 u77 77),Z2241,Z2241⟩,⟨Z3522,(R (R Z7661 u85 85) u101 101),Z3522,Z3522⟩,Z4964⟩,⟨⟨Z1223,Z5578,Z1223,Z1223⟩,⟨(R (R Z2586 u54 54) u58 58),Z6692,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3841,Z5069⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5218,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5689 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2908,(R (R Z6971 u70 70) u85 85),Z2908,Z2908⟩,(R (R u69 Z4340 69) u109 109)⟩,⟨⟨(R u7 Z719 7),Z5347,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),(R Z5868 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7392 u77 77),Z3326,Z3326⟩,(R u69 Z4652 69)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5467,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u76 Z2278 76),Z6408,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3609,(R Z7722 u101 101),Z3609,Z3609⟩,(R Z4991 u100 100)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z5597 u100 100) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2662 u116 116),(R Z6748 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3886,Z5091⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z5250 u100 100) u109 109),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1777,(R Z5725 u109 109),Z1777,Z1777⟩,⟨(R u121 Z2959 121),(R (R Z7023 u70 70) u101 101),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4416 69)⟩,⟨⟨Z877,Z5375,Z877,Z877⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z6024 u116 116),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3385,Z7532,Z3385,Z3385⟩,(R u69 Z4724 69)⟩,⟨⟨Z1082,(R Z5486 u109 109),Z1082,Z1082⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6484 u85 85),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3689,(R Z7828 u116 116),Z3689,Z3689⟩,(R Z5013 u109 109)⟩,⟨⟨(R Z1390 u92 92),(R Z5616 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2679,(R Z6778 u77 77),Z2679,Z2679⟩,(R u69 Z4124 69),Z5118⟩⟩,⟨⟨⟨Z485,Z5298,Z485,Z485⟩,⟨Z1826,(R Z5766 u109 109),Z1826,Z1826⟩,⟨(R u57 Z3030 57),(R (R Z7182 u77 77) u101 101),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R u69 Z4484 69) u100 100) u109 109)⟩,⟨⟨Z926,Z5421,Z926,Z926⟩,⟨Z2189,(R Z6100 u70 70),Z2189,Z2189⟩,⟨Z3443,(R Z7619 u101 101),Z3443,Z3443⟩,Z4939⟩,⟨⟨(R u7 Z1146 7),Z5517,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u80 Z2487 80),(R Z6596 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3792,Z5037⟩,⟨⟨Z1447,Z5639,Z1447,Z1447⟩,⟨(R u126 Z2800 126),(R Z6822 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4197,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5191 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1580,(R Z5670 u100 100),Z1580,Z1580⟩,⟨(R (R Z2873 u87 87) u127 127),Z6878,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R u69 Z4292 69)⟩,⟨⟨Z611,Z5321,Z611,Z611⟩,⟨(R u46 Z1933 46),(R Z5829 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3197 126),(R Z7344 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R u69 Z4600 69)⟩,⟨⟨(R u28 Z985 28),(R Z5448 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2245,(R Z6276 u77 77),Z2245,Z2245⟩,⟨Z3545,(R Z7672 u85 85),Z3545,Z3545⟩,Z4972⟩,⟨⟨(R (R Z1231 u72 72) u87 87),(R Z5583 u127 127),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2613,(R Z6704 u116 116),Z2613,Z2613⟩,Z3860,Z5074⟩⟩,⟨⟨⟨Z265,(R Z5227 u109 109),Z265,Z265⟩,⟨Z1724,(R Z5699 u100 100),Z1724,Z1724⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6978 u70 70) u85 85),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R u69 Z4356 69)⟩,⟨⟨(R u7 Z725 7),(R Z5354 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2033,(R Z5872 u127 127),Z2033,Z2033⟩,⟨Z3351,Z7498,Z3351,Z3351⟩,(R u69 Z4680 69)⟩,⟨⟨Z1028,Z5471,Z1028,Z1028⟩,⟨(R u76 Z2287 76),(R Z6428 u101 101),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3627,(R Z7732 u116 116),Z3627,Z3627⟩,(R Z5000 u100 100)⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z5601,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2667,Z6756,Z2667,Z2667⟩,(R u69 Z4068 69),Z5095⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5256 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1788,Z5733,Z1788,Z1788⟩,⟨(R u121 Z2963 121),(R Z7047 u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4432 69)⟩,⟨⟨Z885,Z5385,Z885,Z885⟩,⟨(R u57 Z2091 57),(R Z6048 u70 70),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3412,(R Z7571 u85 85),Z3412,Z3412⟩,Z4906⟩,⟨⟨Z1115,Z5490,Z1115,Z1115⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6508,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3716,Z5017⟩,⟨⟨(R u28 Z1395 28),Z5621,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2684,(R Z6806 u85 85),Z2684,Z2684⟩,(R u69 Z4140 69),Z5125⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z5302 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1836,Z5772,Z1836,Z1836⟩,⟨(R u57 Z3034 57),(R Z7227 u85 85),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R u69 Z4500 69) u100 100)⟩,⟨⟨Z942,Z5429,Z942,Z942⟩,⟨Z2207,Z6184,Z2207,Z2207⟩,⟨Z3489,(R Z7628 u116 116),Z3489,Z3489⟩,Z4945⟩,⟨⟨Z1184,(R Z5534 u109 109),Z1184,Z1184⟩,⟨Z2507,Z6640,Z2507,Z2507⟩,Z3805,(R Z5041 u127 127)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z5646 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2809 126),Z6830,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R u69 Z4208 69) u100 100),Z5154⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5200 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5675 u100 100),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z6911 u70 70) u101 101),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R u69 Z4308 69)⟩,⟨⟨(R Z623 u5 5),Z5336,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u110 110),(R (R Z5836 u109 109) u127 127),(R (R (R Z1975 u70 70) u101 101) u110 110),(R (R (R Z1975 u70 70) u101 101) u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7364 u77 77) u101 101),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R u69 Z4624 69) u109 109)⟩,⟨⟨(R u28 Z990 28),(R (R Z5453 u100 100) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2253,(R Z6292 u77 77),Z2253,Z2253⟩,⟨Z3579,(R Z7682 u85 85),Z3579,Z3579⟩,Z4982⟩,⟨⟨(R u57 Z1242 57),(R Z5589 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2623,(R (R Z6715 u70 70) u77 77),Z2623,Z2623⟩,Z3866,Z5079⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5237,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5710,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6986 u70 70) u101 101),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4372 69)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5361 u100 100),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z2047,(R Z5984 u85 85),Z2047,Z2047⟩,⟨Z3359,(R (R Z7506 u85 85) u101 101),Z3359,Z3359⟩,(R u69 Z4696 69)⟩,⟨⟨Z1041,Z5477,Z1041,Z1041⟩,⟨(R u46 Z2300 46),(R Z6444 u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3649,(R Z7786 u101 101),Z3649,Z3649⟩,Z5005⟩,⟨⟨(R u28 Z1347 28),Z5608,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2671,(R Z6765 u77 77),Z2671,Z2671⟩,(R u69 Z4084 69),(R Z5103 u100 100)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5266,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z5754,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7112 u85 85) u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4448 69)⟩,⟨⟨Z905,(R (R Z5396 u109 109) u127 127),Z905,Z905⟩,⟨(R (R (R Z2131 u73 73) u97 97) u109 109),(R Z6068 u70 70),(R (R (R Z2131 u73 73) u97 97) u109 109),(R (R (R Z2131 u73 73) u97 97) u109 109)⟩,⟨Z3418,Z7585,Z3418,Z3418⟩,(R Z4913 u109 109)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R Z5498 u127 127),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2407,Z6524,Z2407,Z2407⟩,Z3775,(R Z5021 u109 109)⟩,⟨⟨(R u28 Z1401 28),(R Z5628 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2719,Z6811,Z2719,Z2719⟩,(R (R u69 Z4160 69) u109 109),(R Z5131 u100 100)⟩⟩,⟨⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5306 u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1844,Z5797,Z1844,Z1844⟩,⟨(R u121 Z3058 121),Z7239,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R u69 Z4524 69) u109 109)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z5434,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z2224,Z6208,Z2224,Z2224⟩,⟨Z3500,(R (R Z7637 u85 85) u101 101),Z3500,Z3500⟩,(R Z4954 u100 100)⟩,⟨⟨Z1197,(R Z5559 u109 109),Z1197,Z1197⟩,⟨(R u57 Z2521 57),(R Z6656 u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3823,Z5059⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5650,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R u126 Z2816 126),Z6849,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4244 69),(R Z5167 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5176,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1557,(R Z5656 u100 100),Z1557,Z1557⟩,⟨Z2830,Z6860,Z2830,Z2830⟩,(R u69 Z4264 69)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5314,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1893 u5 5),Z5814,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u28 Z3091 28),(R Z7323 u77 77),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R (R u69 Z4552 69) u127 127)⟩,⟨⟨(R u28 Z972 28),Z5440,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2238,(R Z6240 u77 77),Z2238,Z2238⟩,⟨Z3517,(R (R Z7654 u85 85) u101 101),Z3517,Z3517⟩,Z4959⟩,⟨⟨Z1207,(R (R Z5565 u109 109) u127 127),Z1207,Z1207⟩,⟨Z2576,Z6680,Z2576,Z2576⟩,Z3833,Z5066⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5211,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u80 Z1640 80),(R (R Z5684 u100 100) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6955 u70 70),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R u69 Z4328 69)⟩,⟨⟨(R u46 Z661 46),(R Z5344 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u7 Z1990 7),Z5864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3320,(R Z7382 u77 77),Z3320,Z3320⟩,(R (R u69 Z4640 69) u109 109)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5463 u127 127),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u76 Z2272 76),Z6392,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3596,Z7704,Z3596,Z3596⟩,Z4987⟩,⟨⟨Z1288,(R Z5594 u100 100),Z1288,Z1288⟩,⟨Z2658,Z6731,Z2658,Z2658⟩,Z3882,Z5088⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5246 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R u121 Z2956 121),(R Z7005 u70 70),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4404 69)⟩,⟨⟨(R u1 Z827 1),Z5371,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2070,Z6012,Z2070,Z2070⟩,⟨Z3378,Z7518,Z3378,Z3378⟩,(R u69 Z4712 69)⟩,⟨⟨Z1076,(R Z5483 u109 109),Z1076,Z1076⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6472 u85 85) u101 101),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3665,(R (R Z7821 u101 101) u116 116),Z3665,Z3665⟩,Z5010⟩,⟨⟨Z1384,Z5613,Z1384,Z1384⟩,⟨Z2676,(R Z6772 u77 77),Z2676,Z2676⟩,(R u69 Z4112 69),(R Z5115 u100 100)⟩⟩,⟨⟨⟨(R u76 Z478 76),(R Z5287 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1823,(R Z5761 u109 109),Z1823,Z1823⟩,⟨(R u57 Z3021 57),(R Z7159 u101 101),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R u69 Z4468 69) u127 127)⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5417 u127 127),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R Z2185 u110 110),(R Z6092 u70 70),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3428,(R Z7612 u101 101),Z3428,Z3428⟩,(R Z4929 u109 109)⟩,⟨⟨(R u7 Z1141 7),Z5511,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6584,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3786,(R Z5033 u109 109)⟩,⟨⟨(R u28 Z1412 28),Z5634,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2769 u85 85) u101 101),Z6817,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,(R (R u69 Z4188 69) u127 127),(R (R Z5137 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5187,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1568,(R Z5665 u100 100),Z1568,Z1568⟩,⟨Z2848,(R Z6869 u101 101),Z2848,Z2848⟩,(R u69 Z4280 69)⟩,⟨⟨Z602,Z5318,Z602,Z602⟩,⟨(R u46 Z1926 46),(R Z5821 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R Z7336 u77 77) u85 85),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,(R u69 Z4584 69)⟩,⟨⟨(R u28 Z979 28),(R Z5445 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2242,(R Z6260 u77 77),Z2242,Z2242⟩,⟨Z3524,(R (R Z7667 u85 85) u101 101),Z3524,Z3524⟩,Z4966⟩,⟨⟨Z1226,(R Z5580 u127 127),Z1226,Z1226⟩,⟨(R Z2607 u116 116),(R Z6694 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3854,Z5070⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5221 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1680,(R Z5690 u100 100),Z1680,Z1680⟩,⟨Z2914,(R (R Z6973 u70 70) u85 85),Z2914,Z2914⟩,(R u69 Z4344 69)⟩,⟨⟨(R u7 Z720 7),Z5350,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),Z5869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3335,(R (R Z7393 u77 77) u116 116),Z3335,Z3335⟩,(R u69 Z4668 69)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5468,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2280,Z6416,Z2280,Z2280⟩,⟨Z3613,Z7727,Z3613,Z3613⟩,(R Z4992 u100 100)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z5598,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2663 u116 116),Z6751,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 Z3966 69),Z5092⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5252 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1779,(R Z5727 u109 109),Z1779,Z1779⟩,⟨(R u121 Z2960 121),(R (R (R Z7025 u70 70) u101 101) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R u69 Z4420 69) u127 127)⟩,⟨⟨Z879,Z5379,Z879,Z879⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨Z3386,(R Z7533 u101 101),Z3386,Z3386⟩,(R (R u69 Z4732 69) u127 127)⟩,⟨⟨Z1088,(R (R Z5487 u109 109) u127 127),Z1088,Z1088⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6488 u85 85) u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3690,(R Z7833 u101 101),Z3690,Z3690⟩,Z5014⟩,⟨⟨(R Z1391 u92 92),(R Z5617 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2680,(R Z6794 u85 85),Z2680,Z2680⟩,(R u69 Z4128 69),(R Z5119 u109 109)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5299,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1827,(R (R Z5767 u109 109) u127 127),Z1827,Z1827⟩,⟨(R u57 Z3031 57),(R Z7185 u77 77),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R u69 Z4488 69) u100 100)⟩,⟨⟨Z938,(R Z5423 u109 109),Z938,Z938⟩,⟨Z2193,(R Z6108 u77 77),Z2193,Z2193⟩,⟨Z3445,(R Z7620 u101 101),Z3445,Z3445⟩,Z4941⟩,⟨⟨(R u7 Z1148 7),(R (R Z5524 u100 100) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u80 Z2489 80),Z6600,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3800,Z5038⟩,⟨⟨Z1461,(R Z5642 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2803 126),(R (R Z6823 u85 85) u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R u69 Z4200 69),(R Z5149 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5192 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5671 u100 100) u127 127),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6881 u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4296 69)⟩,⟨⟨Z615,(R Z5326 u127 127),Z615,Z615⟩,⟨(R (R Z1971 u101 101) u110 110),(R (R Z5831 u109 109) u127 127),(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z7347 u77 77) u101 101),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R u69 Z4612 69)⟩,⟨⟨(R u28 Z987 28),(R Z5449 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2247,(R Z6280 u77 77),Z2247,Z2247⟩,⟨Z3546,(R (R Z7673 u85 85) u101 101),Z3546,Z3546⟩,(R Z4979 u100 100)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5584,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2619,Z6708,Z2619,Z2619⟩,Z3861,(R Z5076 u100 100)⟩⟩,⟨⟨⟨Z267,Z5231,Z267,Z267⟩,⟨Z1726,(R Z5700 u100 100),Z1726,Z1726⟩,⟨(R Z2928 u128 128),(R (R (R Z6980 u70 70) u85 85) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R u69 Z4360 69)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5356 u100 100),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z2038,(R Z5956 u70 70),Z2038,Z2038⟩,⟨Z3352,(R Z7499 u116 116),Z3352,Z3352⟩,(R u69 Z4684 69)⟩,⟨⟨Z1030,(R Z5472 u127 127),Z1030,Z1030⟩,⟨(R Z2289 u100 100),Z6432,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3642,Z7778,Z3642,Z3642⟩,Z5002⟩,⟨⟨Z1341,Z5602,Z1341,Z1341⟩,⟨Z2668,(R Z6758 u101 101),Z2668,Z2668⟩,(R u69 Z4072 69),Z5098⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5262,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1790,Z5735,Z1790,Z1790⟩,⟨(R u121 Z2964 121),(R (R Z7062 u77 77) u101 101),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R u69 Z4436 69)⟩,⟨⟨Z888,(R Z5390 u109 109),Z888,Z888⟩,⟨(R u57 Z2095 57),(R Z6052 u70 70),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,(R (R Z7572 u85 85) u101 101),Z3413,Z3413⟩,Z4908⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5492,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2401,(R Z6512 u101 101),Z2401,Z2401⟩,Z3754,Z5018⟩,⟨⟨(R u28 Z1396 28),(R Z5624 u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2685,Z6807,Z2685,Z2685⟩,(R Z4141 u100 100),(R Z5126 u127 127)⟩⟩,⟨⟨⟨Z519,Z5303,Z519,Z519⟩,⟨Z1837,(R Z5778 u127 127),Z1837,Z1837⟩,⟨(R u121 Z3046 121),(R Z7229 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R u69 Z4504 69) u100 100)⟩,⟨⟨Z943,(R Z5431 u100 100),Z943,Z943⟩,⟨Z2212,(R Z6188 u85 85),Z2212,Z2212⟩,⟨Z3491,(R Z7630 u116 116),Z3491,Z3491⟩,Z4948⟩,⟨⟨Z1191,(R Z5541 u127 127),Z1191,Z1191⟩,⟨(R u57 Z2509 57),Z6644,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806,(R Z5046 u127 127)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),Z5647,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2812 126),(R Z6833 u101 101),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R u69 Z4224 69) u109 109),Z5155⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5202,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5676 u100 100),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2878,(R (R (R Z6920 u70 70) u77 77) u85 85),Z2878,Z2878⟩,(R (R u69 Z4312 69) u127 127)⟩,⟨⟨(R Z625 u5 5),(R Z5340 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u7 Z1981 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7366 u77 77),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R u69 Z4628 69) u109 109)⟩,⟨⟨Z997,Z5454,Z997,Z997⟩,⟨Z2254,(R Z6356 u85 85),Z2254,Z2254⟩,⟨Z3581,(R (R Z7683 u85 85) u116 116),Z3581,Z3581⟩,(R Z4983 u109 109)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5590 u100 100) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2632,(R Z6718 u70 70),Z2632,Z2632⟩,Z3868,Z5081⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z5239 u109 109),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z5711,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R u121 Z2950 121),(R Z6988 u70 70),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R u69 Z4376 69) u100 100)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5362 u100 100) u127 127),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z2052,Z5988,Z2052,Z2052⟩,⟨Z3372,(R Z7508 u85 85),Z3372,Z3372⟩,(R u69 Z4700 69)⟩,⟨⟨(R Z1044 u5 5),Z5479,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u46 Z2304 46),Z6448,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3651,Z7791,Z3651,Z3651⟩,Z5006⟩,⟨⟨(R u28 Z1349 28),(R Z5609 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2672,(R Z6766 u77 77),Z2672,Z2672⟩,(R (R u69 Z4092 69) u109 109),Z5105⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5271,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z5757,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7122 u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4452 69)⟩,⟨⟨Z908,Z5399,Z908,Z908⟩,⟨Z2136,(R Z6076 u70 70),Z2136,Z2136⟩,⟨Z3422,(R Z7586 u116 116),Z3422,Z3422⟩,Z4914⟩,⟨⟨(R u7 Z1132 7),Z5504,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2413,(R Z6528 u116 116),Z2413,Z2413⟩,Z3776,(R Z5029 u109 109)⟩,⟨⟨(R u28 Z1403 28),(R Z5630 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2735,(R Z6812 u101 101),Z2735,Z2735⟩,(R u69 Z4168 69),(R Z5132 u100 100)⟩⟩,⟨⟨⟨(R u76 Z574 76),Z5307,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1874,Z5798,Z1874,Z1874⟩,⟨(R u121 Z3059 121),(R Z7242 u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4528 69)⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z5435 u109 109),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z2228,(R Z6212 u101 101),Z2228,Z2228⟩,⟨Z3501,(R Z7639 u85 85),Z3501,Z3501⟩,Z4955⟩,⟨⟨Z1198,(R Z5561 u109 109),Z1198,Z1198⟩,⟨(R u121 Z2535 121),(R Z6660 u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3826,(R Z5061 u100 100)⟩,⟨⟨Z1553,(R Z5651 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2818 126),(R Z6850 u101 101),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R u69 Z4248 69),(R Z5168 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20393 ok20393)
