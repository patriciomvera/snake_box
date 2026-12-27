import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36433 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105992) (lf 882802291370393648) (lf 90117)) (node (lf 88859811120685952419553286) (lf 98960341893148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 9150639005135377612858) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 7231790286609372577804) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 92368641532038) (lf 1117021359777448042) (lf 92368641532038) (lf 92368641532038)) (node (lf 95119232770189) (lf 1080980466318344220) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1053968763756265544) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 6051252713483388846100) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 9150593959243499175976) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 7453232287984164061210) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (node (lf 139650796044470) (lf 7822257256844736544822) (lf 139650796044470) (lf 139650796044470)) (node (lf 105784551419033653416149022) (lf 6493974564656153624584) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490133) (lf 7969786163542802956324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 15436177510) (lf 882809987951788094) (lf 1204359)) (node (lf 26940786663461) (lf 1008906378532012060) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 1035944469373550656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175112361) (lf 7969687071156861091852) (lf 16175112361) (lf 16175112361))) (node (node (lf 112711552868493) (lf 15435874332) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1053965465221333020) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 9371900864724097204300) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884026638398) (lf 7969849205141493235732) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10182836931262867980292) (lf 116560715481146) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 1144008871808335916) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 9371981937213971415130) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 6493992592248802672672) (lf 3195179) (lf 3195179))) (node (node (lf 1835169) (lf 126458870415456) (lf 1835169) (lf 1835169)) (node (lf 14161584323) (lf 1035927976699035702) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 8191093033839028895752) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408231) (lf 7231916401692590342182) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 92368305455144) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 97318121808009) (lf 117653516058652) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 1144037459110920256) (lf 1679437) (lf 1679437)) (node (lf 15772434602) (lf 7969759128750899150860) (lf 15772434602) (lf 15772434602))) (node (node (lf 1187979) (lf 125355600674856) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 8043555127638289121320) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 8043744303011894837332) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 15704342592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1405158271735988264) (lf 8634112148975479734316) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6376087627) (lf 9372063005305799114848) (lf 6376087627) (lf 6376087627)) (node (lf 3391803) (lf 7305793446681575456800) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 8486466144289054965814) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709957996704) (lf 7969786148149640167432) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457393) (lf 7674755353052736733222) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 112159514787904) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 954875276826345500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1053958868151468104) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7674755338759085572108) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 136350985551916) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1116985074618269736) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 8634112170965712289876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 7453376400973216923670) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 117661435084876) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482925) (lf 8634031088580233429044) (lf 1482925) (lf 1482925)) (node (lf 794709) (lf 5903624711100845686792) (lf 794709) (lf 794709)) (node (lf 3227975) (lf 936836690805915680) (lf 3227975) (lf 3227975))) (node (node (lf 125905692598437) (lf 1053934678895296540) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687899719) (lf 1026922976333267002) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442819) (lf 7674737322161552801800) (lf 15772442819) (lf 15772442819)) (node (lf 3383707) (lf 7969903260431649685546) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 14228217940) (lf 7674755358550294872112) (lf 155659)) (node (lf 100617059377319) (lf 981883680853491740) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 119852807815232) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 7969660049559096819724) (lf 15504007367) (lf 15504007367))) (node (node (lf 352267) (lf 11543085084) (lf 352267) (lf 352267)) (node (lf 11879686285) (lf 1026938369496236060) (lf 11879686285) (lf 11879686285)) (node (lf 53331750395977) (lf 1117021358502264904) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 7010483405318030360596) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 112162400469046) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 6863008545114027376684) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293473) (lf 7453340374375221149722) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (node (lf 4362592305) (lf 9150422830154240180278) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 7674566185375712411656) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277151) (lf 7453340379872779288612) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 16644104312) (lf 8191246185913173721150) (lf 1335435)) (node (lf 26940786663433) (lf 1144014369366392860) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 1144030862041055296) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664420122792) (lf 6493974566855176880140) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7527046280383705464964) (lf 17046683676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1035953265466703900) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 8486484170782192386124) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114579134) (lf 7969876226739257507860) (lf 17114579134) (lf 17114579134))) (node (node (lf 117110136283269) (lf 125356808634426) (lf 117110136283269) (lf 117110136283269)) (node (lf 104465886920854) (lf 8043699245025388494892) (lf 104465886920854) (lf 104465886920854)) (node (lf 66526963769417) (lf 9372063002007264231514) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326251) (lf 7969741125347505913888) (lf 3326251) (lf 3326251))) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 8265060179407863906358) (lf 15235342531) (lf 15235342531)) (node (lf 6510338129) (lf 7305658325498614562824) (lf 6510338129) (lf 6510338129)) (node (lf 3391851) (lf 7969786164642314584102) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 1144006672784883723) (lf 936856482015215684) (lf 10000343173)) (node (lf 792726454291169416) (lf 126450682822684) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 1117021358502264896) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 7969786150348663422988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 136350717116456) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 7822230227550390878248) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 8265123246295321624660) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7010555464011580047382) (lf 3293449) (lf 3293449))) (node (node (lf 117657878806662) (lf 13690830920) (lf 117657878806662) (lf 117657878806662)) (node (lf 32439015923739) (lf 7822239241346715402292) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 9150666050922397696102) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244351) (lf 882793495277371424) (lf 3244351) (lf 3244351))) (node (node (lf 55528357437477) (lf 774711497837576220) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289221) (lf 8412697182392592056374) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7305766411889671651336) (lf 6913040483) (lf 6913040483)) (node (lf 3473779) (lf 936839989340799014) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1368199) (lf 112155286896647) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1026932871938015260) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1053959967663112264) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 936825695689637900) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5436219409) (lf 12080119860) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 9150503887250951602216) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 8855491114249139077204) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293461) (lf 6051252716781923729434) (lf 3293461) (lf 3293461))) (node (node (lf 981886983751221386) (lf 126457528238156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244511) (lf 8412679166894570913844) (lf 35738356244511) (lf 35738356244511)) (node (lf 696349) (lf 7453151213295266594824) (lf 696349) (lf 696349)) (node (lf 3408201) (lf 6494001601647080685604) (lf 3408201) (lf 3408201))) (node (node (lf 125905692565637) (lf 810742494416699420) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 8486421110491804434490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848542276) (lf 909801898902110216) (lf 195719848542276) (lf 195719848542276)) (node (lf 1138716) (lf 972870985383084074) (lf 1138716) (lf 1138716))))) (node (node (node (node (lf 548883) (lf 15033171975) (lf 7969930285327948841008) (lf 548883)) (node (lf 127005875298467) (lf 1053941275965161500) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 981896874993221696) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008761233574) (lf 7453160222693544607756) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1400971) (lf 524316) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1026940568519524380) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1144050653250650184) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (node (lf 3691405351) (lf 7896026213243641315372) (lf 3691405351) (lf 3691405351)) (node (lf 999917878962077846) (lf 8855446081551400173658) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3309861) (lf 7453367395972985421850) (lf 3309861) (lf 3309861))) (node (node (lf 35736342732817) (lf 136353804124246) (lf 35736342732817) (lf 35736342732817)) (node (lf 1441187619047604256) (lf 981884780365217846) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862871) (lf 6125057697579801018376) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 7453367401470543560740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 112159514787868) (lf 8191264200311683235902) (lf 1597603)) (node (lf 2751766537) (lf 981886979388424220) (lf 2751766537) (lf 2751766537)) (node (lf 120410416439491) (lf 1026940568519524416) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355549839528) (lf 7453205258689818394636) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 253969) (lf 102265856147496) (lf 253969) (lf 253969)) (node (lf 855780697969082534) (lf 1053968763756265500) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7969903248337021779988) (lf 3195139) (lf 3195139))) (node (node (lf 954862087049461892) (lf 589888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120623157) (lf 7896161321232462676012) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 8855473106447699329120) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 7969786161343779700768) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 8265096208204882935862) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332287299617) (lf 6494019600652427411464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244399) (lf 7969849215037097885734) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 936857581526843462) (lf 11074117765)) (node (lf 58827831877675) (lf 112155286896668) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 963882476215304264) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 7453340366678639755276) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695919) (lf 11543314476) (lf 1695919) (lf 1695919)) (node (lf 132503030833297) (lf 837761893963087912) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385285) (lf 9371927890719907987540) (lf 5973385285) (lf 5973385285)) (node (lf 3244301) (lf 7305766419586253045782) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 15033172040) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325099) (lf 1116991671687970868) (lf 12819325099) (lf 12819325099)) (node (lf 122060489244826) (lf 9372063014101892137072) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375425) (lf 8191246169420499304480) (lf 3375425) (lf 3375425))) (node (node (lf 88253503491431971867082756) (lf 92363808899100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 8486529194683838267446) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024067) (lf 8191210127429340741640) (lf 6913024067) (lf 6913024067)) (node (lf 3408249) (lf 7969786166841337839658) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 954875280517398604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1117004865827602460) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1035947767908483144) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 117659824472116) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 9371900844932887904296) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 9372026969911710318676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 7010483408616565243930) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 139651667968076) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 8265123228703135580212) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034767) (lf 7231799291609604079624) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244363) (lf 7010528450110397169700) (lf 3244363) (lf 3244363))) (node (node (lf 8412490009117514285188) (lf 918828887084204060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 8265096210403906191418) (lf 127008023044291) (lf 127008023044291)) (node (lf 195719848296484) (lf 5534689831825006821388) (lf 195719848296484) (lf 195719848296484)) (node (lf 11543863340) (lf 7969849220534656024624) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1138821) (lf 15301927012) (lf 7453367415764194721854) (lf 1138821)) (node (lf 8486322021408760414342) (lf 918834384642424860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 1144026463994478656) (lf 1663051) (lf 1663051)) (node (lf 16712081639) (lf 7010456379322219577356) (lf 16712081639) (lf 16712081639))) (node (node (lf 80999653353768227677749252) (lf 14362001436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1117012562409111580) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 8486457149184428113996) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 7453277320681902964756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 7822257251347178405932) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 9150612001129799385178) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260711) (lf 7969903251635556663322) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652048) (lf 131956025983066) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 1053942375476887606) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 7305649318299359805448) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457381) (lf 8191264186018032074788) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 136348770959388) (lf 936853183480332350) (lf 1409359877)) (node (lf 11342766245) (lf 1144016568389681180) (lf 11342766245) (lf 11342766245)) (node (lf 8634004080183119200394) (lf 1026943867054456896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 7969732107153134878732) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 116559507521576) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 1117024657037197340) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 9371954907919625748556) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 5903651740395191353366) (lf 3318163) (lf 3318163))) (node (node (lf 47830836371475) (lf 14630469696) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362510377) (lf 9150539918246993887276) (lf 4362510377) (lf 4362510377)) (node (lf 136354006221012) (lf 9150639026026098540640) (lf 136354006221012) (lf 136354006221012)) (node (lf 3391797) (lf 7674701306558673305632) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8855392018564662329398) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 7231916385199915925512) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342703) (lf 7969876236634862157862) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 102263910105146) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 123151745351708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 1117004865827602504) (lf 114362968260748) (lf 114362968260748)) (node (lf 110620845065368920025317422) (lf 855760902396821516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 954855485617012776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 16107044936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 8043735278220454035508) (lf 105015911211163) (lf 105015911211163)) (node (lf 794715) (lf 6493884492663606050824) (lf 794715) (lf 794715)) (node (lf 3457347) (lf 8191264183819008819232) (lf 3457347) (lf 3457347))) (node (node (lf 125905424130211) (lf 981877083783626780) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276964839556) (lf 9371981917422762115126) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3187075) (lf 855777395071238186) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756683911430455428) (lf 1008922874092453972) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351106279510409228) (lf 1008922871206674460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 1053965465221333064) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8412697174696010661928) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 8855419057754612645974) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195163) (lf 7969714100451206758426) (lf 3195163) (lf 3195163))) (node (node (lf 1946329101) (lf 125358553464916) (lf 1946329101) (lf 1946329101)) (node (lf 96114251522628260181950494) (lf 8634085131775761973300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 5903651732698609958920) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211601) (lf 7231916400593078714404) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 1026915279751708700) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 8265123232001670463546) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 6124985642184786214924) (lf 15369543845) (lf 15369543845)) (node (lf 12214951990) (lf 7453367408067613327408) (lf 12214951990) (lf 12214951990)))))) (node (node (node (node (node (lf 155653) (lf 1138760) (lf 7453376415266868084784) (lf 155653)) (node (lf 88859811120685952352403462) (lf 98960878764060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9150666026733141884986) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 7305577262904345001996) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1138699) (lf 1117024658312331376) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 1117009263874179100) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 1080990361923141704) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 6125039689778361270292) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 9150620980841263448104) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 9150593984532266614870) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 139652204838996) (lf 2080595991) (lf 2080595991)) (node (lf 139650796044462) (lf 8264979114614571089974) (lf 139650796044462) (lf 139650796044462)) (node (lf 105785658228184424664121374) (lf 7231844327605877866504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359063) (lf 8191147092427720228900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 15704612970) (lf 7453376422963449479230) (lf 1335431)) (node (lf 2751782949) (lf 1026920777309929500) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 1053958868151468096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711983273) (lf 6051252709085342334988) (lf 16711983273) (lf 16711983273))) (node (node (lf 112711552835717) (lf 15704342556) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1080987063388209180) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 8043744298613848326220) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089182) (lf 7305793440084505690132) (lf 2089182) (lf 2089182))) (node (node (lf 10182981046450943836164) (lf 117660227125306) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104465887019174) (lf 954857684640268332) (lf 104465887019174) (lf 104465887019174)) (node (lf 53332287332425) (lf 9150639022727563657306) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 7305649331493499338784) (lf 3244331) (lf 3244331))) (node (node (lf 15033704592) (lf 128657893703776) (lf 15033704592) (lf 15033704592)) (node (lf 15235326147) (lf 1080963973643829302) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621446862) (lf 738665113061720072) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3424615) (lf 7305703377987562766374) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630618117) (lf 1026913083346157608) (lf 7969885260326791331908) (lf 4630618117)) (node (lf 11879653541) (lf 119852807749660) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 1053967664244621376) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772237994) (lf 7010555458514021908492) (lf 15772237994) (lf 15772237994))) (node (node (lf 1187975) (lf 126455112319016) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 8264916056523206393896) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 7969741119849947774998) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 16107044928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405189058732671016) (lf 9150638997438796218412) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6376087579) (lf 9150639028225121796196) (lf 6376087579) (lf 6376087579)) (node (lf 3473723) (lf 7453367399271520305184) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 8855401025763917086774) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 8191147077034557440008) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3482023) (lf 7969903258232626429990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 119856096297024) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 963882476215304220) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 1144030862041055304) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 7969903243938975268876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 139649520484396) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 7822338313941447966760) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 8855473099850629562452) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773))) (node (node (lf 102264984453258) (lf 119860458373196) (lf 102264984453258) (lf 102264984453258)) (node (lf 12483723436) (lf 8855392017465150701620) (lf 12483723436) (lf 12483723436)) (node (lf 794701) (lf 6493920521460625080328) (lf 794701) (lf 794701)) (node (lf 3260743) (lf 972865487824945184) (lf 3260743) (lf 3260743))) (node (node (lf 99517145063557) (lf 1080956277062172700) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834057990211) (lf 1053944574500143162) (lf 47834057990211) (lf 47834057990211)) (node (lf 15772442787) (lf 7969885227341442498568) (lf 15772442787) (lf 15772442787)) (node (lf 3408255) (lf 8191264189316566958122) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 14362402902) (lf 7969903263730184568880) (lf 286731)) (node (lf 127005338443943) (lf 1008905279020367900) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 125351037042752) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 8191020978444014092300) (lf 15504007335) (lf 15504007335))) (node (node (lf 614411) (lf 12080021532) (lf 614411) (lf 614411)) (node (lf 11611185293) (lf 1035945568885194780) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418185) (lf 1144042956669141064) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 7231844334202947633172) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 819749694476828716) (lf 12148056213) (lf 12148056213)) (node (lf 999917878962176198) (lf 8412724223781565628506) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3178789) (lf 7674701303260138422298) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (node (lf 4362592289) (lf 918834384642506806) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195727) (lf 7969714090555602108424) (lf 123710025195727) (lf 123710025195727)) (node (lf 3318163) (lf 7969849213937586257956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 16644137080) (lf 891817187206545470) (lf 1597579)) (node (lf 2751782921) (lf 102258876825628) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221763) (lf 1035945568885194816) (lf 120410282221763) (lf 120410282221763)) (node (lf 131956832239784) (lf 7010483400919983849484) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 918828891648401546) (lf 94569274638376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745452199) (lf 1053967664244621340) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 8855419052257054507084) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114579134) (lf 7453376399873705295892) (lf 17114579134) (lf 17114579134))) (node (node (lf 98966046916740) (lf 131953878499386) (lf 98966046916740) (lf 98966046916740)) (node (lf 855784546461073558) (lf 8486421102795223040044) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 8634103170363527299168) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375405) (lf 7453250305681208459296) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8412634131997808754742) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7453232278088559411208) (lf 53332690018385) (lf 53332690018385)) (node (lf 3441003) (lf 7231979452087373643814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 94567328645164) (lf 7969903275824812474438) (lf 11074084997)) (node (lf 1400875) (lf 128649974513692) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1144042956669141056) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 792710507613519884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 139649252048936) (lf 1695883) (lf 1695883)) (node (lf 132503030849705) (lf 8264952085320225423400) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 8412697198885266473044) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7231916392896497319958) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 14227767368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 8264961099116549947444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 9372063008604333998182) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277119) (lf 7453376406470775062560) (lf 3277119) (lf 3277119))) (node (node (lf 55528894308389) (lf 810740295393411100) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311429) (lf 8412724203990356328502) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 7453340364479616499720) (lf 7181475939) (lf 7181475939)) (node (lf 3506547) (lf 7010555475006696325162) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 112159514787912) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1035940071326973980) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1117010363385823304) (lf 6375989323) (lf 6375989323)) (node (lf 16174948529) (lf 972854492708667404) (lf 16174948529) (lf 16174948529))) (node (node (lf 9731940489) (lf 12080185396) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 8043735271623384268840) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 9150639019429028773972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 6125039693076896153626) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 128656551526476) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 8486466143189543338036) (lf 69823350956091) (lf 69823350956091)) (node (lf 630813) (lf 7674512142180183867400) (lf 630813) (lf 630813)) (node (lf 3490121) (lf 7453232293481722200100) (lf 3490121) (lf 3490121))) (node (node (lf 125906229436549) (lf 819749693805658140) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 8633995063081749282874) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848542244) (lf 7969930263337716285448) (lf 195719848542244) (lf 195719848542244)) (node (lf 11275395112) (lf 7231979457584931782704) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 936845486898937904) (lf 548899)) (node (lf 127005875364007) (lf 1144013269854748700) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095364) (lf 1008918473160097856) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175128805) (lf 6051225687487578062860) (lf 16175128805) (lf 16175128805))) (node (node (lf 1663115) (lf 589852) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1035947767908483100) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 8043735291414593568844) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161176) (lf 7453223277486374420500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (node (lf 4228309031) (lf 9150404810258172526636) (lf 4228309031) (lf 4228309031)) (node (lf 999917328870719638) (lf 9150593986731289870426) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162407) (lf 7969876230037792391194) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777233) (lf 139652339056726) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 1008906378532094006) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 6272631650169745866760) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375461) (lf 7453376408669798318116) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364508) (lf 909831585716060222) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 1008908577555300380) (lf 3288670217) (lf 3288670217)) (node (lf 129207314800843) (lf 1053962166686400576) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7969714092754625363980) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 11274813480) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 1080990361923141660) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8486511192379956658252) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 8191264177221939052564) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 13690830912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362526761) (lf 8265096202707324796972) (lf 4362526761) (lf 4362526761)) (node (lf 1117015867454570708) (lf 9150621011627589025888) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211569) (lf 8191147090228696973344) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 8412670160794827784246) (lf 46734412128323) (lf 46734412128323)) (node (lf 12986944728738332016672) (lf 7231889363602151653384) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260783) (lf 7305793449980110340134) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 972886378545872966) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 116553870278684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 981896874993221704) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 7674701295563557027852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837190414745734) (lf 112161729380396) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 132503030800529) (lf 8633913988392851816488) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544182333624451366932) (lf 8412724220483030745172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260685) (lf 7453340372176197894166) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 15301640264) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 7822338320538517733428) (lf 12819325083) (lf 12819325083)) (node (lf 122060489179290) (lf 5460866824533992112136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408193) (lf 891800694532128800) (lf 3408193) (lf 3408193))) (node (node (lf 88255274414891845003001860) (lf 918826688060915740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 8634103147273783115830) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023779) (lf 855758703373565960) (lf 15504023779) (lf 15504023779)) (node (lf 3424633) (lf 792727000287936554) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605864921497911300) (lf 981896878281670732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510458404) (lf 1144026463994478620) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1053962166686400584) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 6125012668180596998164) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715081) (lf 119858847760436) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 8486466136592473571368) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 9372062998708729348180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 7231844337501482516506) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 117661971955796) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 8634058110177997701172) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 7305586267904576503816) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 7453250307880231714852) (lf 3260747) (lf 3260747))) (node (node (lf 8412526037914533249156) (lf 954857684640038940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 8855392020763685584954) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789637) (lf 5682263784414951669772) (lf 15369789637) (lf 15369789637)) (node (lf 12080701492) (lf 8191210149419573297200) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 7674728344649111994430) (lf 1204357)) (node (lf 8486322024707362447494) (lf 954863182198259740) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 58829979623499) (lf 963886874261880896) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128745) (lf 7231817308207136849932) (lf 16175128745) (lf 16175128745))) (node (node (lf 81000833945388945089052676) (lf 14630469660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1144034160575987740) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 8634031101774372962380) (lf 132505178595533) (lf 132505178595533)) (node (lf 1720444884563640414) (lf 7231979442191768993812) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 9371783753541599313964) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 9371972930014716657754) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 909811794506760218) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 136354072559706) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97322144410151951708749891) (lf 1116992771199598646) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699579599) (lf 7453223270889304653832) (lf 140202699579599) (lf 140202699579599)) (node (lf 3506533) (lf 7969930278730879074340) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 774711504212951080) (lf 8191327250706466537534) (lf 2483101701)) (node (lf 97318121824393) (lf 4832362524) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478226456714) (lf 1035951066443415616) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 7453232280287582666764) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 117659019165736) (lf 647199) (lf 647199)) (node (lf 62125695672337) (lf 1144046255204073500) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 8855464088253328293964) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 7453178242589612261398) (lf 3326211) (lf 3326211))) (node (node (lf 10256632915856606773254) (lf 15033172032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120705077) (lf 9371900847131911159852) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007638) (lf 9371999954911015813216) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227961) (lf 7969849211738563002400) (lf 3227961) (lf 3227961))) (node (node (lf 15235080355) (lf 139653412798566) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 9371900852629469298742) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 7305703361494888349704) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375473) (lf 7453376409769309945894) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7231862348606289805445) (lf 1053944576715079738) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361715875) (lf 131948912115740) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713499443340) (lf 1144026463994478664) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361578709332567638062) (lf 7453367388276404027404) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 981877083783888936) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 9371954912317672259668) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 16643981384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 8265096207105371308084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 745557) (lf 7453115184498247565320) (lf 745557) (lf 745557)) (node (lf 3227973) (lf 909815093041643552) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565667) (lf 1008898681950502940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9372062982216054931510) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 7969876220142187741192) (lf 15772475619) (lf 15772475619)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 1008926172627337306) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 1026937269984591900) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1080987063388209224) (lf 13893198023) (lf 13893198023)) (node (lf 15168323762) (lf 7305604288900155785236) (lf 15168323762) (lf 15168323762))) (node (node (lf 14027071633) (lf 128654940913716) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 9150566937645734903848) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 9371927891819419615318) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244315) (lf 6272631660065350516762) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866551) (lf 9371954894725486215220) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690001951) (lf 7453178234893030866952) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244369) (lf 7305703376888051138596) (lf 3244369) (lf 3244369))) (node (node (lf 88858040197222780681601030) (lf 1035922479140667420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575865442438) (lf 9150566947541339553850) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 125909249589412) (lf 6272559594774731063308) (lf 125909249589412) (lf 125909249589412)) (node (lf 12483387450) (lf 7674728336952530599984) (lf 12483387450) (lf 12483387450)))))) (node (node (node (node (node (lf 286725) (lf 13691347020) (lf 7674737344151785357360) (lf 286725)) (node (lf 100616656707747) (lf 918833285130780700) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852103) (lf 9372062984415078187066) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 7453151215494289850380) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 106507) (lf 1144050654123114616) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 1144030862041055260) (lf 11879686309) (lf 11879686309)) (node (lf 62127843434573) (lf 1144040757645852744) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 6272613642368306118676) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 12214337590) (lf 1812111379) (lf 1812111379)) (node (lf 12148170917) (lf 7822230229749414133804) (lf 12148170917) (lf 12148170917)) (node (lf 122609976631447) (lf 9371981935014948159574) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244321) (lf 7453277323980437848090) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 119861129461846) (lf 4228112411) (lf 4228112411)) (node (lf 139650796011694) (lf 8412553067204515938358) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658228184424395685918) (lf 7305631303900850290696) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490135) (lf 792723701753053220) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 16107233392) (lf 7674737351848366751806) (lf 1597575)) (node (lf 22542605918217) (lf 1035927976698888220) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 1080980466318344256) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712081577) (lf 6125039685380314759180) (lf 16712081577) (lf 16712081577))) (node (node (lf 774698310208405636) (lf 16107044892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 1117015860944044060) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 8265123241897275113548) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089150) (lf 7453367392674450538516) (lf 2089150) (lf 2089150))) (node (node (lf 10182981059645083369476) (lf 119859250413626) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 104465887019158) (lf 963864884029227052) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526963769429) (lf 9150666044325327929434) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 7453223284083444187168) (lf 3260715) (lf 3260715))) (node (node (lf 15033704592) (lf 131956428636256) (lf 15033704592) (lf 15033704592)) (node (lf 13624729795) (lf 7822338321638029361206) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 6494001586253917896712) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3457383) (lf 7453277330577507614758) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 1035920282600914984) (lf 7969903274725300846660) (lf 2483200005)) (node (lf 11342749833) (lf 123151745286172) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921869) (lf 1144039658134208576) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 7305703363693911605260) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433745) (lf 128654135607336) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491159056) (lf 8633850937998068514856) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134467) (lf 8486466160781729382484) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 7305676347593705472022) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 16643981376) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 9150666019036560490540) (lf 1531963) (lf 1531963)) (node (lf 6107521051) (lf 8855491124144743727206) (lf 6107521051) (lf 6107521051)) (node (lf 3162431) (lf 7674728328156437577760) (lf 3162431) (lf 3162431))) (node (node (lf 55528894275619) (lf 139654083887216) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709555343520) (lf 792708308590264328) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359091) (lf 8191264187117543702566) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 128652189450304) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 981896874993221660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 981902372551442504) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713616) (lf 909804097925365772) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288604689) (lf 100067638165556) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8486421100596199784488) (lf 3959857203) (lf 3959857203)) (node (lf 118761551593620) (lf 9150621005030519259220) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195157) (lf 7674755344256643710998) (lf 3195157) (lf 3195157))) (node (node (lf 119857170497674) (lf 123158993305676) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564735) (lf 9150539922645040398388) (lf 1564735) (lf 1564735)) (node (lf 794653) (lf 7231790284410349322248) (lf 794653) (lf 794653)) (node (lf 3293511) (lf 999887085589217312) (lf 3293511) (lf 3293511))) (node (node (lf 125906229469349) (lf 1116985074618007580) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630151012419) (lf 1116994970222854202) (lf 56630151012419) (lf 56630151012419)) (node (lf 8634112179769926238370) (lf 7674755336560062316552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3441023) (lf 909820590599782442) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 14362435670) (lf 8191264192615101841456) (lf 548875)) (node (lf 127005875314855) (lf 1026919677798285340) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 954875276826345536) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 666609718046916620) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 12214255644) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1080981565829988380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1117024657037197384) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 7305631310497920057364) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 819749695013699628) (lf 99517749035156) (lf 99517749035156)) (node (lf 999917878962176150) (lf 8486511200076538052698) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195173) (lf 7969849208440028119066) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 128657222615126) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 954863182198341686) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 8191075019440519381000) (lf 140202833862875) (lf 140202833862875)) (node (lf 3342687) (lf 8191210142822503530532) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 9328656412) (lf 7674755366246876266558) (lf 1335443)) (node (lf 3288670245) (lf 918836583665713180) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 1144031961552699456) (lf 129206375243971) (lf 129206375243971)) (node (lf 136354878750888) (lf 7231844329804901122060) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 918828891447050372) (lf 98967321215016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226795) (lf 1080989262411497500) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 9150566957436944203852) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162371) (lf 7674737328758622568468) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 136351925076026) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362526773) (lf 9150503889449974857772) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043093) (lf 9371972933313251541088) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391789) (lf 7010555469509138186272) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 128658162139236) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 7896161326730020814902) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 7674593206973476683784) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457387) (lf 7453340380972290916390) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221568645) (lf 94567328710700) (lf 8191264204709729747014) (lf 13221568645)) (node (lf 32438747504683) (lf 136347495432220) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1144050653250650176) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929871) (lf 7231979437793722482700) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 98967589650476) (lf 1433735) (lf 1433735)) (node (lf 97318390276241) (lf 819747495990444072) (lf 97318390276241) (lf 97318390276241)) (node (lf 8043744303020015894674) (lf 8486484175180238897236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 7453277321781414592534) (lf 3178765) (lf 3178765))) (node (node (lf 117659959222406) (lf 14362001480) (lf 117659959222406) (lf 117659959222406)) (node (lf 1414164371814629402) (lf 954862082686713908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 9150666053121420951658) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309887) (lf 7674737335355692335136) (lf 3309887) (lf 3309887))) (node (node (lf 55528894341157) (lf 837761893560287260) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8486511180285328752694) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 7674701293364533772296) (lf 6778806339) (lf 6778806339)) (node (lf 3252619) (lf 7305703380186586021930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 119856096297032) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1053954470104891420) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1144031961552699464) (lf 7449731147) (lf 7449731147)) (node (lf 16174940336) (lf 5682272796012252938260) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805715085) (lf 112162266251316) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 8634031081983163662376) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 9371999948313946046548) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 6272613645666841002010) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 131955086458956) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 8855401024664405458996) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 7674593222366639472676) (lf 3162443) (lf 3162443))) (node (node (lf 6641602578041397330052) (lf 837764092583575580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 9371864826031473524794) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 936823496666382344) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 11274616843) (lf 7305766433879904206896) (lf 11274616843) (lf 11274616843))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171979) (lf 999895881682239536) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 837769590141796380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101460469257547055112) (lf 1053954470104891456) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16711999717) (lf 6125012663782550487052) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 13690830876) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1053962166686400540) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 8265096220299510841420) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040024) (lf 7453232284685629177876) (lf 2040024) (lf 2040024))) (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (node (lf 4228309015) (lf 9371765739143089799212) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 9371954915616207143002) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 7453376403172240179226) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 123159932829786) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1026920777310011446) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 6493992579054663139336) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391845) (lf 7969885242734605287460) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 119856096296988) (lf 7969930293024530235454) (lf 1089541)) (node (lf 97318121824421) (lf 1035930175722176540) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314768067) (lf 1117012562409111616) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7010501415318493364236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 11274879016) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 1117019159478976540) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 8634085144969901506636) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 909808495971876884) (lf 3252619) (lf 3252619))) (node (node (lf 116560313360516) (lf 14227767360) (lf 116560313360516) (lf 116560313360516)) (node (lf 8120705079) (lf 8486457131592242069548) (lf 8120705079) (lf 8120705079)) (node (lf 123159866687700) (lf 9371981940512506298464) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244337) (lf 7231979448788838760480) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 8486457137089800208438) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 7453250292487068925960) (lf 123710025179345) (lf 123710025179345)) (node (lf 3285391) (lf 7453367402570055188518) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 8191327257303536304202) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 117653516124188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260804) (lf 1008918473160097864) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438324327) (lf 7969849200743446724620) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 92363809095720) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 8486511196778003169364) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 7969849206241004863510) (lf 3293453) (lf 3293453))) (node (node (lf 32437673615379) (lf 15435874376) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824091) (lf 8265060178308352278580) (lf 12550824091) (lf 12550824091)) (node (lf 120410617757850) (lf 5682227753418909384712) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473729) (lf 7674755349754201849888) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044227608580) (lf 954855485616750620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276495052932) (lf 8855464076158700388406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (node (lf 3449251) (lf 7231979454286396899370) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 1008918476045942860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1351106279510458380) (lf 963886874261880860) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 1144034160575987784) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 9150548923247225389096) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 8412697199984778100822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326231) (lf 7305631313796454940698) (lf 3326231) (lf 3326231))) (node (node (lf 2214830101) (lf 119860995244116) (lf 2214830101) (lf 2214830101)) (node (lf 96111964126363120197550110) (lf 8412724202890844700724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034719) (lf 7453160220494521352200) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342667) (lf 7969759141945038684196) (lf 3342667) (lf 3342667))) (node (node (lf 8412526040113556504708) (lf 981879282806915100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963883583311200390) (lf 9150539925943575281722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369789605) (lf 5903624713299868942348) (lf 15369789605) (lf 15369789605)) (node (lf 12080734260) (lf 855780693606121520) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 7969876249829001691198) (lf 1335429)) (node (lf 8486322024707295297670) (lf 963870381587218460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1008922871206674496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711999657) (lf 7305604284502109274124) (lf 16711999657) (lf 16711999657))) (node (node (lf 81000834017446539126980612) (lf 15033171996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1026943867054456860) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 8855392030659290234956) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884563640382) (lf 7453340371076686266388) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 954857684640202796) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 8634112174264247173210) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326247) (lf 936833392271032346) (lf 3326247) (lf 3326247))) (node (node (lf 1319056) (lf 139652607492186) (lf 1319056) (lf 1319056)) (node (lf 13356277955) (lf 1144014369366474806) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 7674584199774221926408) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3539301) (lf 972867686848200740) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 810740301231980584) (lf 972881980499361854) (lf 4630585349)) (node (lf 11879653543) (lf 112155286831132) (lf 11879653543) (lf 11879653543)) (node (lf 8634058123378647646346) (lf 1053965465221333056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 7010528436916257636364) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 119858042454056) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 1144050653250650140) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 7453205264187376533526) (lf 3350935) (lf 3350935))) (node (node (lf 10256777031044682629126) (lf 15301640256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120606761) (lf 9150566939844758159404) (lf 8120606761) (lf 8120606761)) (node (lf 136354476007636) (lf 9150666047623862812768) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277113) (lf 8191210140623480274976) (lf 3277113) (lf 3277113))) (node (node (lf 12013887651) (lf 131957099724906) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8265105215404137693238) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062288) (lf 7453277314084833198088) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408241) (lf 7674737338654227218470) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 136347495497756) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968211596) (lf 981901273039798344) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361578709332299202606) (lf 7453376395475658784780) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 1026913080728682536) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761551708356) (lf 8855464092651374805076) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 17046683720) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1532085) (lf 8412670159695316156468) (lf 1532085) (lf 1532085)) (node (lf 745549) (lf 7969624018563054534664) (lf 745549) (lf 745549)) (node (lf 3162439) (lf 7969930276531855818784) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436579) (lf 1026913080728420380) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 918836583665762362) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007363) (lf 882780301137838088) (lf 15504007363) (lf 15504007363)) (node (lf 3416479) (lf 7453376411968333201450) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756683911430455428) (lf 1117012563684425818) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879686315) (lf 1035944469373550620) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 1117015860944044104) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7453178241490100633620) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 131953475846196) (lf 14027202705) (lf 14027202705)) (node (lf 3557187621) (lf 8412724196293774934056) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881991) (lf 8412724221582542372950) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277083) (lf 6493992588950267789338) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 128657088397396) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833775) (lf 8486529193584326639668) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 6051252706886319079432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342673) (lf 7453277329477995986980) (lf 3342673) (lf 3342673))) (node (node (lf 88859811084653856798556166) (lf 1116987273641295900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 9150611983537613340730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (node (lf 1105984) (lf 7969876242132420296752) (lf 1105984) (lf 1105984)))))) (node (node (node (node (node (lf 548869) (lf 14228185172) (lf 7969885249331675054128) (lf 548869)) (node (lf 127004935774371) (lf 954862082686615580) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120453641) (lf 116553870278720) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012120989734) (lf 7674512144379207122956) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 221195) (lf 11274616860) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 981902372551442460) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1080992560946430024) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800663) (lf 6493974571253223391252) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 12214403126) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 8264952087519248678956) (lf 12148170901) (lf 12148170901)) (node (lf 118211661586583) (lf 9150666042126304673878) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277089) (lf 7231979445490303877146) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 123159664394326) (lf 6375596059) (lf 6375596059)) (node (lf 1144019321196298414) (lf 8633913996089433210934) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658223678075989245982) (lf 7453205256490795139080) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162463) (lf 7231979450987862016036) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204363) (lf 16107266160) (lf 7969885257028256448574) (lf 1204363)) (node (lf 3288670247) (lf 1080963973643681820) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 1117009263874179136) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549855972) (lf 6272613637970259607564) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 918813498284261508) (lf 16643981340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702695) (lf 1144037459110920220) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 8412697194487219961932) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114579134) (lf 7674728321559367811092) (lf 17114579134) (lf 17114579134))) (node (node (lf 117110136283283) (lf 123157785346106) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617260679318) (lf 1026915279751938092) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526426865737) (lf 9372026973210245202010) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 7453232291282698944544) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 8043699250522946633782) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297)) (node (lf 3359083) (lf 7674638259462424887334) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 1053934681110429736) (lf 7969930296323065118788) (lf 9463472261)) (node (lf 11879653513) (lf 125351036977180) (lf 11879653513) (lf 11879653513)) (node (lf 5167996997) (lf 1053968763756265536) (lf 5167996997) (lf 5167996997)) (node (lf 129207784521898) (lf 7453277316283856453644) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695889) (lf 131952670539816) (lf 1695889) (lf 1695889)) (node (lf 97318524526761) (lf 9150359772062875484200) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 8634040113371674230868) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 7453250300183650320406) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 17046683712) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576050203) (lf 9372062976718496792620) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 9150639029324633423974) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 7969876233336327274528) (lf 3211583) (lf 3211583))) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 9371909859828724056118) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7231979435594699227144) (lf 1859683) (lf 1859683)) (node (lf 3391859) (lf 909818391576526886) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 136348770959424) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 1008918473160097820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 1008923970718318664) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 7969930265536739541004) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436088337) (lf 102266661453876) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 8633995053186144632872) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 9371981933915436531796) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7969903249436533407766) (lf 3227925) (lf 3227925))) (node (node (lf 119859250946186) (lf 125358016593996) (lf 119859250946186) (lf 119859250946186)) (node (lf 35738356244535) (lf 9371900851529957670964) (lf 35738356244535) (lf 35738356244535)) (node (lf 696397) (lf 7305577260705321746440) (lf 696397) (lf 696397)) (node (lf 3342663) (lf 6272640672762163413028) (lf 3342663) (lf 3342663))) (node (node (lf 125905424130181) (lf 1144006672784883740) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687948871) (lf 8043699252721969889338) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 8191264170624869285896) (lf 1876069) (lf 1876069)) (node (lf 3473791) (lf 936842188364054570) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 14630871130) (lf 909823889134665776) (lf 286739)) (node (lf 127005338427555) (lf 1035926877187244060) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166948361) (lf 963882476215304256) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 5682272791614206427148) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 12482723868) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1008926169741606940) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1144046255204073544) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 7453205263087864905748) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 8634085152666482901082) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227941) (lf 8191210137324945391642) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 963870381587300406) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162959) (lf 720650714552205320) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490145) (lf 855774096536354852) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 9328721948) (lf 7969903271426765963326) (lf 1597587)) (node (lf 26940786647049) (lf 954865381221548060) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 1008926169741606976) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549855912) (lf 7305631306099873546252) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 139275) (lf 100066832859176) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 1144039658134208540) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 9371927886321861476428) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 116560313360530) (lf 139650460008506) (lf 116560313360530) (lf 116560313360530)) (node (lf 3691421737) (lf 9371864818334892130348) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930391) (lf 8634112177562782056544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522861) (lf 7453277327278972731424) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8043735279319965663286) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 7969741112153366380552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162479) (lf 7674701309857208188966) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 7969930297422576746566) (lf 10000375941)) (node (lf 58826892337187) (lf 139646432968732) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 954875276826345544) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 7305766414088694906892) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 11543248940) (lf 1695879) (lf 1695879)) (node (lf 132503030833321) (lf 8633895973994342301736) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7231979443291280621590) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 14630469704) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1008905279020466228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489244874) (lf 9372063010803357253738) (lf 122060489244874) (lf 122060489244874)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275589) (lf 92363272028188) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839618) (lf 9371954895824997842998) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181492323) (lf 7969849198544423469064) (lf 7181492323) (lf 7181492323)) (node (lf 3375481) (lf 7453277332776530870314) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740061023700435124228) (lf 128652189450312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1080976068271767580) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1008926169741606984) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7453160227091591118868) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 116560312827956) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 9150539916047970631720) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 6493974574551758274586) (lf 3227927) (lf 3227927))) (node (node (lf 2214830107) (lf 136353133035596) (lf 2214830107) (lf 2214830107)) (node (lf 69823350956063) (lf 9371909858729212428340) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034775) (lf 7010438362724686807048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195211) (lf 747687705479266340) (lf 3195211) (lf 3195211))) (node (node (lf 8412526040113757855906) (lf 94562295316508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 8043735281518988918842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 972852293685411848) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 11275427880) (lf 7453340386469849055280) (lf 11275427880) (lf 11275427880))))) (node (node (node (node (lf 1106053) (lf 15033524320) (lf 7305793463174249873470) (lf 1106053)) (node (lf 8486285992611741450374) (lf 100059853537308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101460473106039095304) (lf 1080976068271767616) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15504023721) (lf 6272586616372495335436) (lf 15504023721) (lf 15504023721))) (node (node (lf 42334217805837) (lf 14227767324) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1080983764853276700) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 8412670172889455689804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2089087) (lf 7453250299084138692628) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 128655075131446) (lf 12013756563) (lf 12013756563)) (node (lf 3691307031) (lf 837764092986343468) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 8634103167064992415834) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 7674755346455666966554) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976808796176) (lf 126458467762266) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 1035927976698970166) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 7231862342004387381256) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424613) (lf 7674755351953225105444) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 123154631229468) (lf 8191291221909447508030) (lf 872488965)) (node (lf 92919941079177) (lf 1116994970222805020) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043708269824413548682) (lf 1144034160575987776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 7453223273088327909388) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 112161460944936) (lf 253963) (lf 253963)) (node (lf 62125695672361) (lf 1117021358502264860) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 9150593979034708475980) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 972858890755178516) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 14362001472) (lf 1237015) (lf 1237015)) (node (lf 8120623145) (lf 8855392013067104190508) (lf 8120623145) (lf 8120623145)) (node (lf 1117015867454570708) (lf 8855491120846208843872) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309873) (lf 7453340377673756033056) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 8634031089679745056822) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 7010555456314998652936) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309935) (lf 7674728331454972461094) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 102263910039610) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 119852807815196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 1035940071326974024) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438324303) (lf 8191210129628363997196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 117659287601196) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328744) (lf 954855485616947240) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307530389) (lf 8634085149367948017748) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 8191210135125922136086) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 15704342600) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 7896161325630509187124) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 5903588682303826657288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 7969903254934091546656) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063587) (lf 963862685005709340) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 9371972910223507357750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (node (lf 3473785) (lf 7453340383171314171946) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205152083120300038) (lf 1117004867103031372) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351104630041640972) (lf 981901273039798300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 1035951066443415624) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7010456383720266088468) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 8265123222106065813544) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 8486484176279750525014) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162395) (lf 7453205266386399789082) (lf 3162395) (lf 3162395))) (node (node (lf 2214830093) (lf 123159530176596) (lf 2214830093) (lf 2214830093)) (node (lf 96114251527134608588390430) (lf 8486511179185817124916) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001999) (lf 7674521149379438624776) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178833) (lf 7010555471708161441828) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113757855876) (lf 1008900880973791260) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035941177349128326) (lf 9371900854828492554298) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (node (lf 12214919222) (lf 7305793455477668479024) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 8191237178713918963774) (lf 1597573)) (node (lf 1384489) (lf 981884780365135900) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1026937269984591936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712081637) (lf 7453178237092054122508) (lf 16712081637) (lf 16712081637))) (node (node (lf 112709673787525) (lf 15301640220) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 1035951066443415580) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 9150539935839179931724) (lf 132506252353741) (lf 132506252353741)) (node (lf 1720444884563509310) (lf 7674701299961603538964) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801187861) (lf 12482773050) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1008900880973955116) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 9150621008329054142554) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 6125057710773940551712) (lf 3162411) (lf 3162411))) (node (node (lf 15033704592) (lf 125359358771296) (lf 15033704592) (lf 15033704592)) (node (lf 13624713411) (lf 1008906378532159542) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 7969732104954111623176) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3359079) (lf 7453250308979743342630) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 837761898996252712) (lf 999903578263633982) (lf 1409392645)) (node (lf 11342766217) (lf 116553870213148) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478159274122) (lf 1080987063388209216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772434634) (lf 7453250294686092181516) (lf 15772434634) (lf 15772434634))) (node (node (lf 81605370723245044590002182) (lf 123156577386536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 774711499716657192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 9150666036628746534988) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 7453223278585886048278) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044238822162438) (lf 15435874368) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120705065) (lf 8412724198492798189612) (lf 8120705065) (lf 8120705065)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 855771897513099296) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 136355146301546) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 8412679167994082541622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062240) (lf 7674638242969750470664) (lf 123709958062240) (lf 123709958062240)) (node (lf 3441009) (lf 7969885243834116915238) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 4832362507) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 139646433034268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1008922871206674504) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 7969885229540465754124) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731785) (lf 131952938975276) (lf 2214731785) (lf 2214731785)) (node (lf 1080961228892078224) (lf 1053934678895558696) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118761551708308) (lf 9150611997831264501844) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293455) (lf 7969876227838769135638) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 116561923440716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532077) (lf 8486457135990288580660) (lf 1532077) (lf 1532077)) (node (lf 745501) (lf 5682263782215928414216) (lf 745501) (lf 745501)) (node (lf 3211591) (lf 8191291205416773091360) (lf 3211591) (lf 3211591))) (node (node (lf 95119098552453) (lf 1035920280117379100) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630151028807) (lf 954865381221597242) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 7453376393276635529224) (lf 15504007331) (lf 15504007331)) (node (lf 3359103) (lf 7674755355251759988778) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92368171745412) (lf 1117015862219309152) (lf 92368171745412) (lf 92368171745412)) (node (lf 11611234469) (lf 1053958868151468060) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 1144037459110920264) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7969687075554907602964) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187605) (lf 8634085125178692206632) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 8486511197877514797142) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293467) (lf 7453223280784909303834) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 131955623329876) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192430) (lf 9371972909123995729972) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451359) (lf 6125039683181291503624) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473749) (lf 7674638258362913259556) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120682653817520134) (lf 819754091852234780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 9371972912422530613306) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231)) (node (lf 1138752) (lf 8191237171017337569328) (lf 1138752) (lf 1138752)))))))
set_option maxRecDepth 524288 in
private def p36433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc904813aa417198c2495209843e0c3c10a52078eba1b0235ec05d01161af48ec519180d24642902c269057d480e26d812ca40346740cd51ff873247428fec00500dd44b689680bea3f70a6487651f99a420f8463a51f78ebe1dbe3ed876ea3eb024415280d28877024c21d51f38626080a168c2d101a547c634c8586a3df13fc193512f817e44bc09e4761817e1b5c36d87d90f9a1b043b08071000e0fa221fc093087d2fa632a8be8a3db01a415380d2a3d701dc8b8819aa3d30c4c87651e7863244128f2c259001e05628f1c6491915478601b809ca3bf169c2c251dda2de1c8a8ecc46100ba0e648ec51db80ba476620383eaa3ab475405f51d78eee124a87bd0f7017d475636d916f00e51b8637080bea3a7017409e51d18c6a108a35ac05d0d69473e36b80bea39b43bc0fe47c78fba1f1c33951cb8cd60b728e4c05d044a00ec03751c7868e0dd28e2d16f0e69470e1ce83f4a383037c1148293220946fe1c682c4a37b198416e510580ba44f43c5871b03f6003c0029104a27b017436486f3227944b68968200a3771a641bb474b8f6a1d2a8dcc287236f19ac16c51b58b5e442e05f910b033546ce13482d4a363041c0c18089068e0c640ac91a322661bea8d7c78b0e4d46b606884aca357019c27f81488eb71f343ad47678e9e1d9a8d4c6d9017d469e8b88196a34b45bc36851a3820e04ea129c34704a5438603490e0a3430aa41c1519f8112094a3a0c7dd0e8146768998704a3371ed4392519984aa465e04c91958e4e1e2c36a519381de0a1c16a51918c1a0fea8c7c08d01de0a1c8ad46b98d721df28c6c2a70429438615390e0a31744cc39147d38faa1f4a8c4c6df017d42b638f90ad057d461e1048322a30b1a1c2bc869ea307011c8c0c0eb211945fe1738373069945f607690e48fbf1f843ef90d0a2f7012403f512581d64492888c0bf22221c828bcc7d90e3d45de02590b2a2eb06b42ff8202a2e71f3438b51718e0a45be3e686c4a2cb01841149164a2db017c05f912f028545ae39882c48e7f1f8439f516981f616ec0d251678e4244e41605165807201ba8b1c7db0d9d458687482c0a2bf41a43c950fb8ce643ec3c9515d81e2456e02880a4a2b3022403081ad2292095438a91578fb61c82896d12d0e2d45560309148a24b023402380a493f727ec50781cd15511af63b386b9817e1af437046af8e261c6c35786b90d821d9489251538db602fa35ac0bf0dae1b6c35786b50d821d84892d12500e545463e68760a29f1c4c8a4514d8e361e2c3b2514b88fa16928a4c1ad03f9451e1cc84ed07dd451602f9143806e035c87351418092423a89fc05f01c208cc05f86d70db61abc35a86c10dde44f603780030275420e0259082a24f449c05f513b81320afc36791398fb61cca03cc04900f144de049847501a544d689780bea25744ac05f51338f9a1bba898c0e5071e43aa897c6ef225b1f3436d512b8dba44a6851813aa24f1b7c16187378d721cda892c00707d5439604690e4a2471f64375512180be00ec06f90e780de02fc87386c0a23f1ed437e5101a2021c4a88ec1830275446e1c782bea2331f64389511780ca01e288ac7db0df11d763ec875ca22702fc37c91118fb61b62886c08905220e3c072910ca1ef43dc36f510f80c2089c1c781fb032e1c4c3ec8700a21b065c05f910ba1ce1c020b3c08f02cd44260848146a20f1bc43da8718a20b04ec03791038dd644063ec86c0a1ff065c090870321fb1f6c37250fb8fc21f120fbc09103ed43e6023807aa133024c84c50f783f643d635c871aa1e70abc19350f18fc61ea63ee87a8a1df1c6c05f86b90dbd07de156826283df07bc00e81f6a1db06b40fd50eb857e43a605f873121cf1f6436b50e5809e0292871c069055e43860d7821480ff019403f50df80d20abc0d782168f831f9c33386bf8d7e1f02835c67d0d3a41ac3495079809a41e286ec48108a905a60478168a1b711fc2d250d988fe16f286bc52d0d2943560dc81bb0cf5434e33f8692a1a319f434f47398fba1ce2867c62505a913be34583e109dd43361c180d10b45432e0d98032a19301440f850c78c9e0f8482850c581f20b523c1c7e10f05430e33d90c1805a00bc2f250bf855a097a85ec2ab04c142ee1e38454a17310bc22a44af8d3619943ef87e10f75129e25380c7095d42de00d802f07a109fe0d8827f04bd42d62848503023542ce032824500fd0c26184810d025541fe1d2907ea163024c23d83a5087d42be38990ad8fb21cc2855c47f0a1216723a2c7d90e8942a6063819ea14f03cc03d50a58ec6428e3da86f0a1430fdc84fc6090cf5427606580cf006506ce0d981b50cf5426e035847b07e9426623e843ea12f03cc0ce5095821e1332849c6750a19424623c859c892b118424a508f81e64236032807a8f0f1f643c3508b821204b2844c5b9210f11e4256508580ca03d4120807ca1070194122807ca10303e416d507f812611ec21b507581260e7c83a507d88ee41ee035839d07ed41e603280f700f941de03280f700f541d62268475086d41ce23b83f4a0e307ac0ee8032a0df06dc12f506d8fa21e563ee8794a0d71f3c834c7e10fbd419e08c8164a0cb12fc2608032a0c70ae43345061836e0aac10e505f8a3a122482b505d8a3e14845cf505b857209ca82cc48b091e32da82bc3e10825) (ReplayFast.packedGroup 6 0x19c0a6408180ca0202053c08d014d029604680a481570234055414b80ce052a0a4c06702911c9e047906682cb023c0b24163811e058a1fcc06b07f10fee03583fa87eb01ac1fa471b874a426a372c0f721051b3e026908e817f01a4830409d813a02fc7d68fef1e123f5c1498087035a1b3c79b80e50dca39441368227071e1b62372cfef0d9e3cdc784871b1b961b1436fd1091d391b6685682548d8b03940bd810502d600e48b286c30d8a1f6c3e686e50e0a048c2b081988d9f3f5c0d68f09010e3fbc14991091d3a465c72880db04da00fc0b89198890b03b48e140bf813a1b7c36c9149052a02fc2428f011af6387c7818ef70452021413681ad04aa1c4c89c4485830a121403086cf1b6a38fc79580e1045200dc1c6816d0ddf469c03746cf810e0a541a381ad04b21b3c114914e8daf398c2808e5c8d9f0a546c387271ab5121604382951f3e36ac7938e3b068e03840b6803704da1bba05fd15d1e0638fc8848e9702e23e7c6da822901c201840c2808700720a548b286c10d861b143ec87db0f9a1b5c3678735017e026c242922905891216220845f0cc212149198fdea2bb442414a808922ba39f47808d7b1c3e06b413682550e461f3436291c6a2bb02248848295030a0d1c8ae81ad04b21c8c3e6921ea37f35a40b88d5aa2bb022471d8e9504da04140b882570dfa0562884c06722111b6636f86d922933c147d2871f9f9e021c1a3829f035a1c7a390c087020a05ac0ac46d98db21c82876c5b1082247aa75ac5e100651c867cf922923c91b6636f809d232e1b6238fc2590e461f3487646d9a46e1b648f48ef68e2f0e340bf822901c206b40308089052a02348b286c10d8a1f643e686d70e3e1c1439a80bf04aa066c8df826904d6121c77f915d1e2d1b6603386d922123ad236cc295011206b41a382590e421f6c36c87230f9a1c5c36286b3030a018408290f902d6361c0708229007202fc8a4801500e6117c2fe839307ba0fdc7a54eb5852a02240d6834704b21c843ed87330db21c8c3e68717030a01846b48e8f01c208a405f9149237e194475a5237852a019c6d58f011e4e03840c28347071a48bc8848e94a45f05ac911c6f9032d487e14a90ed8e2e0184189922521d9471e0709164a32f03b40ce50a781da023414580a48dbf1b7c78290a71f49051e0338146a14f3f3c14f8087035a0d1c12c87210fb61d1c0c290970626488c8e346df813a429c8cb86df1e5647a61c691e5862624128e1c04700f5465e14a8089035a1b7c38d91971c3e3bdc13682550e421f6c399822722711c9e06d826d02da1c9a8d1c101021243e48ced19d02da05ac702519d9c6205c4747472781120d1c12c87270f161b5487c8003013144e614a9138a32f06b40448061052a0d1c12c87230f9a1c5c18991a2a29f1c8c3e6871700c20a548f4513981ca0e3415f512984da09ac71b50f9811206141a3923702b1429e14a8f9f1e0202240c283470dbe3c9c072871b1c7609b40b682570e4e1e2c36a86ff24711c6e03380eb21f11be604487070e061ed43ed87250df24792389d1390e411b7e033814700361b7a377d19704ad1b7e03390a6813b453c04e8fad1fde3f5c7698f09020e060c1498061062e089c87691290e31027604e8f051f4a3f3c7668087068e0a7c0d682590e461f34377915a813b0a548c1922f23863c0c7638e3f010e0614083831901b602747b983e31e560e340b6818522b646740cb43e38096423a04ec0db00c201940d4822104e201040fd871b0e261e2c3ec86df0d6e1b543798731017e005404e814305820e4c1f1848509ce3f748398fdea3870a5404481ad243e470c75d52398132000c0ac521f835a02240308295063248e418c81ad0112018414a8347243e096291cce1f04da095490fd21f0e4548be14a8f9f1e023b0471d8089030a0d1c083826d04ae1c9c3c586ff02b205b40b88f2722823a52913c2bf04d209140f6521f8f9a1c5c8d151c3868e096439187cd0e2e018414a92212347089c876515b830a018418c91a2a12316e4848514fa2b648bc78443fd80c2470c1fe86c10bfa1f648a74133806200bc0fa90bb0265470e037803d238640628fec021005e0fda8add21f1f4a3e7c6d58f011d82488437546f18112023412c8257035609a48ad8f6a8dd70614070805d068e022414a91a30dd61bc437787d90f6a1f3436091fd0e4a1d2412b82b5238d47f602e8089227a1e2c39391fd04b1487e910829f244e35ec7828ebb01c208a490f5227853e0184043818524720d1c0d682590e461c843e687db0e2e1d1c8769227238d48e691c8fce833f16dc0cf523d8b6e068291dc06b07f948e614f81851d8e36d4918c229246148de37e8258a46b16842d1919b8986155237ed19b0df948ce07d84aa8e9b1e2c3a6523181c24412912c227244948be7d68fef1b963b4c14980e1045248b60c1922b862e4412914c3891f9d489e1c49225845636f2911c38907163cba910c313062a3b0290fc18922091dd63a787748def1f6437b521d805e0f5a90dc08f2419486607a9116a42f042c019521580964212909c1af03e144468888258a423013483b51f380c247ca36ec6dd017d46c603091b0a41f03f423b80d2a41b03f4904c47901a5285650a836d145501f6123807c80f7019c03d46db80ba02fc02e86d70db61f643e686c10dde)) (q (ReplayFast.packedGroup 6 0x4ec0ac91c1861e44ee1a2837e86130c2479380e5238236ac89d805d01ca05ec1488089071e45d47b5805123a63a548ed826923ba00f47da80a501e23f047e1807723cb1b0436386c90f221c1c39b819b090e0b128f0d16f00ed477602e80e50522022403786c10d8e1b243c887070e6e02940cd82c501e2121c7e051db8522022415f86d90e6a00148a351d382f605ac01c86eea3a3114c0544fc38822101c7e18fbb239f136c2fc839d07a947360d5803b238709548ee806ea3830c2479380e5230644ee71d816d071e09b414880892276001436c51a7808206ac8cac099232a09528ccc269224945d6044826b03561b62184c291232e38ec13680db0612459410f80f322b23a540b8803f01321b348bc825503563dac3eec04b222d0c2671d80db04da45d47b583091d2a05c401f80990da245bc1f1806f1b550c2671d91411b5645d47b58291033a030406180fb1f821f7476081090292042402a83090342422c25d852b036619ec26e83a300651f760c187dd2323119c7e3518d8132451c368517581b609b4148804103560954391916f00de425c6d55165846636aa8a6c3a3074219ea7f7c06f220642f238fc5910d451b16148826b008a04ce0d5830104aa07443878722813b027409986c50e3e3fbc7828fcf1c8e0a6c1a38185035a096439291af223e1b548b28f2f02da03640ae87db000645328b2cfef035a3f5c74c829b068e0c3c12c872322e607ec10f922522b303cc02491169faf05c4378471f8d8a04cc8ac871f1e063f5c71f8f2b030a0e340b6822722ca36d401b86eea2cb38fc795838d1e0605b48ae91771ee54576149822101b60104138913aa2b304cc113809d02661c7c78186c51c7e036c84b8db5006e456487a86c900dd45667eb8e3f1b6a0a4c18781fb001e06a47b9915d02e2456474b515d806e036c0c2806f0d821b0c37b916302b645362ae809a8e3f04cc14986c5013a0c3c0d6871f1c3e09b48a682548e3f06b4149871f229b1c8c8b9822703f5429e8b990be8e3f096412a834704da3942362c13323061b147f7871f1e091b168c18133013a1b147818fd71b6a465c795838d223a3a5c1878229052645340fd81a9214d453607090f50d924724853d1591ee51d1e02890a68e2f09a40f646c582660a4c8c1809d061e06b48a687171b963c2479b82290d8a42fc74e871522ae095413591591f111c5e0d68293061e1c5c1148d871af60e341a3914904b2455c3a34717835a0a4c18790bf0e2a455c12c8255068e09ac6bd8ef71dfe1c5c73e915986120c8a8a6c1ad05260c3c8a68dcb045242fc38a90f522ae1b2412a826922fa471c74e514d861e48940d68293217e1c5487a91570d92096412a834704d235ec8be91c71cf9451617d92268de304143ed46eba29a0faa099c09d061e3c047d68f9f1f4a0d1c14d81331c7609b412b87250e960e248a441339e023eb40c28f9f05360d1c7d2809d061e02348c18dab01c21bac7608067232e3c9c1c68375228a1d243a38e950e76455c027810904b2095c0d381ab04d200cc7b586f1015a03c409982fb04660d028a7c7250e960dd28a3d16f00dd1b6e03486daa28b05ec917510f81ca443a876c05d21d91b6614886d88267007c099513b810a44ea896c06123994486030912ca14301ac85050f98092423235ec4690d791abe03186ae8fc305f489047dd810a45123edc29b21f1094e04482528fb3022c8e847d5811647fa3e6c47323e11f2e03191748f9311ac8a3407d80d601f23e2c06b241d1f0e0be91d28f7305f48e047b788c6476a3dac08523c11ebe14c915880e70174039406f80ba01ba03ac05d00e901c602e807080ef017403b4159810e05620fdc06103f50956044825482b7021c0ad415f810e057a1f5c06307d502660428098883f022c20f43e980c60fa21f7c06307dd0fb603183ec82bb021c0ae41ff80c207fa101c061040507f603081fc84030184100414380be050a09ec05f027904fe02f813e8283017c0a0413b80be04ea20ec08b0839108604584208137021404d425981120962211c08b0845095e044825680f3019c03c47a38faa1e8a3cbc7d50f2d1cb63ee872c8d671f34359473b8f9a1cea387c7cd0e1d1b9e3e686e68f231f648e746ad8fb21ab23b6c7d90f5d1d5e3ec876c8e5f1d5c397478f8f221e3a3c2c7910f091e063c887808ed71e443b5439b8f860e6a3d6c7c30f591e963e187a48f331f0c3cc46bb8fc21aea3d3c7e10f4d1e7e3f0879e8e9f1d3c3dc478d8e9e1e323bec74f0ef91e2e3c587b68e231e2c38847898f6a1e2239ec7b50e791c1e3da87068d631f6c358470d8fb61c32339c7cb0ce51d663e486728d771f14339439b8eb20e6a00ac6bb00291ade35b80148d671acc00a46b18d620052356c6ad00291bbe06f805d0ddd45261a3818505360dd288ec05d02f60384114803902d61bba85fc06123f542f6083805f22391c860bd872081d703ac856c047222d426e23b9190a11301a48c65073812242f2837c091217d0c2602a830884ff024413f506780d641ca830c0fb211110de0498436815b023405640a9811a02a210ac069042910e60498438887b024c21e421d80d2087210cc0690431085e0348216843701a410d42678122099a12fc09104bd0986048826084c702441314e63812241ba132c09104c90fde03583f6829b) (q (ReplayFast.packedGroup 6 0x458c36091190eba0a4c9168ec7076a07ec0d38013001e06a47b98ee71d2e04240a491ab09ce14247f08fdd08120fa2773cdb5006e05c4090809905f609a40f681f50c4217e483091c31fb63f7c20689569dcb089c6da803700de1b04149922d1d8e021c03087911dce006c77281489dcf01841498087044e36d401b806f0d821e4422f91190dee48b476383b503f6080400785fd1dca0524017810924763a5c7ee817108c611bc0ad8fdf1fc614fc8484ee59dca3f8c2398fe49dcb14247ee84711fc90ed66da803700de1b2439b86c321fa0c3c0a3910902023a5c0b8812106020ed47b94ee188fe483a1cdc39b0eb1194623f86509d77175432243b585f60c3c1968331240a487a092c08700c200d4027805100a601bc74b8f731fb61b0c08281a9060243f438686b1024a0ed40e94eb382de3c0c8cb8e3f211e3aae01a804900963a5c7b9810502e209c4752c3010db3026409086e70da10f9e02380f3062e01ee03d8ec682df0c240d6829302de09b412a872322e645bc06d809501120f9c11386d9217e0e3c18783171dee3aec8849227212e35ea1f3c309035a0a4c0b7826d04aa1c9438380db07ce05ec0b6838f032d05be184816f044e387c0d6809d1d4a03941c791751dfe0144759817d1d763aac6bd91fb044e06b40728089071e1b6413491751dfe0a4c73e91c70d921cdc1628ee101e23c5c3318f1a9dc301440524eab81123aaa759c0e5044e0e3c8ba8eff00a206b404486d904d23b846bd8ee51cfa439406280f11e2e3acc876806f00ee3c6401e84071e22473c78a4ee581ca0a4c03091c70d821b1c36487910e0e1cdc052819b058a03c42438f169dc3089c0d680e501120e3c755d1990db13a960b78e1f232e3bda328c50907f505be18483e71d4a05ec0b7822701ca0e3c1498061221a065c382870922e61cdc8aa82c50ca23992752c3e7061202748c19253045205ec07281ad01120a4c8c08ea5009e47941c786d904d2439406280c701e23b947558eb323e201bc03b803d080e3b6c0848ee1029246ac280904c9dc3411482a904b073a492a76dcebf1db63b848e78ee69dcb0e3c11491fb1dc9495620885b100ee45c68b88198a3cb08a48b24eb3852648ba758c47f07e93a96114918102f603940d68089052601841c7911d0db23a4c1348051014a03c475790ed1d6247c475991e51d4947c607285af23e1494e0728227071e45d46cd805102f645946ba925302d647ec6b451f1a3e2066a8fdc109028e04ac18782fb23f642fa929c38f044e03941498061221a065c382870922e61cdc8aa82c50ca237a2928c3172179469e13791a6a32b00dc06b9194a49f0b941a5524d8cc218aa184cf0106123e7a925c50907e949260788299035a018401a803d1ff2114c054826904aa1ebc39191570bfa45bc8d4907d00ee0f7c8015241807205ec0439240a48f11dc254524181c60a64030806f0d8248cc3c84eab88224902752c0d5018e01dc75284071d5649161ce84fd07e9490e01883d2a48348bc03b523f882201da91cc1b303e148de2768142a467119c80751d78f22475a8f8c0c50522480c38051c38c8a17542f181f487cf0c2411383e69eaf0e7491d46d78dca38da1f3c309035a0a441f380e11eae1b5c718826d006e470a36bcf5707ce0c2404e819d018a03ec07081ad052248cc36b86c1223245e40fd8255061e09b488491f08daf01bc03b803723e239840848411080e1b5c0a452338522489c917c6c1240706b4901522781c2471c03780371c09483e284923a9eaf465c1f380e1061202748c08f25241e459475e8f57244d480e88c9179238307ec8e082589eaf03c47aa810900a2051c18790bf21ea1b240378077007a10447a192031ead489e8b28ebd0212460479280e10522489a914c2690149489e0338051011a06b40a38149061e0c7485f871521ea455c364825500de01dc134803d01523d0c229914d1eaa00cc208840703663d5c27c8f4a8dfb056437e8258a41f465c1f391811e4a01440708309035a018414880891d1e04148e380390d821b0c88c917921fa07ec12a8259061e09a4907812105f60cc48b28ebd243f051c01681f503da188c2fa8645137d483e0a880a50f2203c47aa84671eb547fe0d981f4a3d745bc0394ea581c2471c037803d1d494606070829104d64732853d0a70e451b16351838087cf0c241f380d501b646046ad86c5009601ec8f85129872a0faa362c0db035a0a448948e3704aa1c8c8b981fb061e47c436291091c0946061f380d523021e146c3518186121b543a39180a3d3196c6f45181835a0a446cd826b04aa1c8c8b981fb061e46046b4910923d546063628d9a8dab011c35bc0d521190f9e18481ad052246041f38e3104da095439191af22e61b540fd830f0d6e45948848ebc8d6f38c48ce91e91d1d0f9e0d680610522022484b8d5b04da1ebc12a85fd0e4646bc89991730daa07ec18791ff221235d40c18107027a462427383e708be377c91d8393073a1adc0218dd6a3ff356c8df91e91ad147ee38c873d068147c68b28e10a3d300fc04c5181a3d2013c8cb91811b0d47ae8b28d74a3d347a48c18d86a2cf0a448b38254a3d3425c6b486c50e8e366a8b2c317217e441c85e4785808e4232184c30923d24592339c7850ce547a611691771ed54776083817b0da21b3489986f723b7) (ReplayFast.packedGroup 6 0x22403090971b96356c1a381851ccb023412c872322ae44cc8d4915b08be35d46d5c06701a51bfe9288ed28ddf011402186ef1b56356c14486fe9b5736ac71dd0f923391c5e0c2817b1e6d1bfe89280a51b0e013c0b58d688ddf0a640d6808900c2068c37785b9212e372c6f48de7068e061423991108ddf010c04486ef0e2e36ac6e586ff1bd136ae8928047058e445a377c0431cc20a243774721868e0614189914f04b11c5e0448e511cca1bfe1a3818508ce4442377cde5224a3982022cf9f0dfe0112369c09b04af158c0cc404580863c047cf80451b56095c71d8f051e4e05ec38b80d7006e017404391a71ed61b4c07e8fc10dde01c436086c30d8e1e448b187070136120c0cc46ef81ae00dc02e840d080e3ed47dd80590bf20e7439083d30d9a110404d46d39f3e010c78080451b56095c71d86ef0e2e035c7828f2702f600dc02e80870da61b0436186c70f22458c383845f0136066422085a7090612a47e046d382f61c5c15480d7006e0174043806f043e3f1c16a8269232a026400786cd0da61bdc3c8870702b611cc23881990a7e3f147dd85a7215647747604721810e46443c846ef808a36ac12b8e3b01ae00dc7cf8f0100863eb414d8347030a1c848d381590dde1be47b586cd0d82087c04c809b00e209a42208ea51d2a3c447e08f0501fa3c9c0cc85a705aa03442544f1180aa10347e18fb49e0b1c440214ea582b21b8c0828fd70242048c0d382fb076e07b402c8fb48e433c0412b8e3b00861c5e0b68f270e2303e40ce46e98a7e057a12bc0451b56095c021918f04623daa12bc04301de02340228dab1e023e7c12b8f2701be1ba43778fad05521c4401d918f1ed51c4606f817b00ba021c03786c122de448c37b87111d82041c8ed471180ce034c22f86ff22a51bbe0ac86c100de000c00287da82b30d1c14d86f722f2056400782588dd303bc0b58e95009e1b4614480a482b30d1c0c2815884af010c077819c808b010c7cf80450dd238ec78082571e4e05b438886ee832f1b4436986e70e0e048419c81968e2303648d386ff853a3f1a37dc29b068e0e2c78842579c76087c07a8f9f22b23a54082817104ae3eb415482dd0df60f9c7b546fb9d4a03743358fc084af05c401f810505360d1c0c28fd702b2069c0d586fb0dfe3dac37391af0096048412b82fb0e2d1ba6022821f008603d485640459f3e3c1437480431e4e38ec06c8f0102da03d490a8f6b234e011487c8e948dd31cec021424d85524832022c1ab020a011418083410dc61ba437b87110e4209340e84e478552391a78ac5db0c893c460bd92229e0b3b340214133807e04ca752c03f04de3a92766c0f503393aae12391589d33139c0a44e478482464a39dc0f50f091bbe90a8f6a813b0a248be407b8e9e1c72021c07b1e0a021c7e78fa50532018404e80431b7a48948b28ecd1d563cbc0bd80df0dde391c01b816d00de1b0436186c70f22458c383920308be026c0cc80c50882169c24184a920111bbe06f817b010e0a64030873b20061bbc3c886c100de01dc924840720111cee06f817b010e0a640308e9920124924037900f0d821cec3c84e9981be05ec043829900c249049198e9923121e4408490f50d8242fc03b830f0822052c280900a9dcb04240a54eab9f9e45947668eab1d8f03540ce4eab835a021c14c80611d56391c01b806f0d821b0c88c917922c643f485f8255061e09bc8848f7d1d3204140b886ad0246026c1c984cf08820ecc7fc8eb380b20f42755c1ad0532018475585fd1d664034328900f0bfe400a759c087030e3acc239900e9d6746a43c891570d8209540378269007245f474c4eab85321ebc8aa826921ea45f43648e99007201ba39dc299017611cc924900d00de194436085fd223245521f3c04b00fd010e03d80431e5e3f3c1f380d501b21e1472347038bfa0fda377c471201d0f9e7d28f051e5e0a648c18e4702da0f9c8d390b31ef912160a4802f07e90ed60cc809b22c61c0a021c07b1f4a03cc021821f04461f747be404381e601ec7e78fa5053212141da8e4701ba40249088ff9008645048468e9900963df4099c26f0265121603d8fcf1f4a3c140798299076a391c84683e78092012c74c8f7d02e2469a1dac07b1f9e3e947829165090a3b321a0c04506020482184d14d07a905be0a3801b211901ee184816f044e3c0c03d8f2b02f60e3c1a08db5076a38fc01b816d0ddd0ed60308293010e089c072817b071e48b4763911d1d2e0f9c7ef812507690f9e08490ed1fc246ac7f1846523690ed607280f1014a029c1348453057e3f6c39a803d228d0d06795838f1e0605ec072822705260f9c755816d032e457438287091ee61cec39b83b5221e0d040d39144876b3c0c79580e50526089c1c783b524a23b1c0bd816d032e1c14373870322c60c3c7818f2b02da03940a3810102123a5c01f809b0ace048a1f3d1831c7d0ed60bd80e50de6448c39b8701057e065c134816d224a38fa03dc30902de089c7818293076a035407480db01c23f7c71f8db5008e0f9c03d90bd0de643d40fd81a90dca3dca1dac30902de3c0c75991971c7e3b9405d8187076a3f8a773c39d07e90ed61138db5006e01bc36091190eba0a4c9168ec7076a006c0a481472356139c284830f1fc23f740fd840900260fa21dac2271b6a00dc03786c321fa)))) (q (q (ReplayFast.packedGroup 6 0x45647954151844605420aac73b1b69054690a8f72813304141a04041808a010c020809902a2055470f822b02b1065e07e91ca82b300dc154828682ab08ac0a8815905520a6490141518456065c0c3817b053206b4044806102a21c442418e311eb200dc03786c1223245e48aa82590bfa055435683931eb617fc7708f4a848311fc91d4151832e060c0c382a905320234120834924061b040378077006a00f401c815100ce0f9412683b307350f963a38f98876703bc04682a9080e10441d98dab0e8e3e6423f8f9287673b6c737439b8e8e3e5a1a4c0ef011a061c0bd80bb05520a642418f5900ce36ac126847f1eb63d547a585ff080e1abc8aa424185520a6491791c8832f08ac0cb8240850f0a64917806e848306b414c828704aa09a4154922f00de090401e80370072396c70282430bf20c2c0f74241a39201bc01b8e36832f08ac14c81970d8206b48bc8259068a446485f830f05520dfa0cbc22b239203bc1548241232602340cb4241848603bc04682a9032f38ec033857082a31d1c71d409980820264021804502a23c241158e1f006e01bc36091191d49056636091c9231e3bfa0a8cf09045603bc14c81ad062642fc38a90f522ae1b2412a806f04d200d405241218b221a9a04cc041008a0a6404480610086026407780f901fa1c5c0a88e511e6e40b401b816d04564594090925500de3b4c74e902f0d8204248d5879108ca40c20a8c717053206b41a3825904560a1a04cc041008a08ac04c41238d961df424b40998082011414c81ad011201840218159032e061404c8e51006e01bc36086c3223245e48b190fd217e096412a830f02a20554137910901361ab47c48e9d08820e4c09184cf07663acc80c4099830a1c5c14c81ad013245f474e8105007201bc36086c322f243f412c815106821d1c7c44197808601140208159053206b4044806104820a1c12c83470692394401b806f0d821b0c88c879122c643f485f9155061e1a3436f86f7032d0a1e14c808900c21c8c8ab916f22e646a4037807722aa117c01e803707be17f472d907b1cb9090602180450082056414c824101320a1c79b812121ca3a72090c10523a600e40b5806f0d821b0c88c90fd217e0cb4090428780ce0a640d6808900c245f474e8105007201bc36091190f221ab48aa845f07260f9481183fd20661424239903084830a640d6808900c20d1c12c872322ae463c8b7917323524724037807722aa117c01e83df0bfa3e4483d8f92832f04140b886ad02b6026c09185d107ca12e41d9839a82b30a640d681971da60d1c12c872322de47240378ebf006e05620cbc299245905668c78e10813309a414391cd1f110106022804302b201046bd809901ea0aa414c81ad048e0b5413482550e4645cc85f830f06be0dfa04cc2230da501061548299035a0224030804101ea03e407e8d871bca05ec0cb821f013246a48c491570f16096412a834504d20e0c16b869703a319848f4419782f6066404cc4671bd101061548299035a02240308041033a361c0bd8099043e0b5416e82690cd609546f48de522ae119c8d44099808206746c3817b013235d403382a9032e356c0b6870e832f05ec37d409985520a640d6808900c2060c92891650dda428c10f91570dba095413482d90cd637a42338de480830aa414c86e3212e1be402091a703a2087c03c809902f6485479240998532469c90a821f1e4a3a4c082803f032e46cc04c41d1a42a3c940bd806505521c3a020c09505520a640d6816d233a01240848079043e09040958f2505f6010413792030e16074237cd09705321be48d38e47043e01943c28ec18032445a3c2c48305520a640d6808900c2034c22f87849c8f485471dd1651d7d1be604a816d233a3af40248ec08dc7067437186f9033a1b8c718817b00ca0aa471d870f8fd215c2371c06505520a640d6808900c20234069845f0e1e087c371817b0f0b46248d791b304a91c3e03282a9011a034c22f82990e1e05ec0c38f5908fe3d6c7a585ff0f5e4554134871d0e9e1964330824705b11c3e03282a90df702342b846f98446485471b46e39c8e1b361118f248ae3034c22f8198890705ec0c18ebc83330a640d6808900c2454c8c49173235e47020aed2030dc505660228299035a0224030804302ba03d407780f901fa35ec6e58d871ab61c5c6f2834702da1be437e825902b2066400191570d9a46a4241809a82bb0114021815d1e1215c46bd46d3a42a3bfa2b8c299035a1b4c70f92151dfe09bc2b846d3853206b48c791251dfe09a42b8c22304aa0c4c853415d808a0a640d6804302ba067438b86ef0ae2372c6c383470fb6056437c80030d9a1b4a2b8c299234e15c414c91a7242a1bec79246ef812a0a640d6816d233a361c79b8049068e096439191330e1e456c75e91a300f24854095821f1e4a0bec020826f03a115c690a8f8882bb011414c81ad01120184377819d0e2e1e146e58d87068e46c437c82591aea066439291570b4e447c8d4815d0a7e15c46f390ab1bbe11c46f447858f0a394437d8e309d83459474ac21f222d1b9e08286e7068242147c44e65853206b41a382590e4645cc760807e8ddf011414c81ad011201843778e950e2e3c446e58d5b068e3992788c7851c753c060d6829904aa1c8c8b98ec1843e3a9618990be9d2b1bbc0228299035a) (ReplayFast.packedGroup 6 0x3c16044829123113c0e0d78239042d3c06234839907de47dc2114eff8b6e168a77bc46d073217fc1f74ee18bfe0fb276dc1071cb93b4e79a816d1e0d11ae045846b0f213b2614f818d22a53b1e06d80e51aad3b0e2d585849d7f0d640b14ebd8d0a1a7275ac0f901a53ace335847709553aae152827b1d4b06c412f4e9d805e3944832812c8fbf1f7c3e7451180ce144274bc0590611111622284431c013a4e33386bf0fad0f961f283e8802b1dd400a451180d61442747c0fb01da381a73ec74f0e5139be31a865a9ccb024415680d29cc3190485841038206041c6f94e5d80be44ba72dc059006539462ee867a8e270a4415f8713233d391e14881ab04d6095271dc0d1018e085c00e91169c63198c1624e1f8222052a708c4fd1bd311fc1fd47db88f61f6a6f3c17d226a05026f2c35905bf0ab41bf42d785be031416b4ddf84a2192c7ec4dcb862a3b0a6dac5c90bd5361e3018d7b8f3e1e4a09ac4c30aa104be09a801b025d35d6325869c9ad312f426e4d5b8a621d1a3edc3a507ed1f4e2f483d98f2e1eaa1e7c3cf003e0f62054c0f101511e160298451073e0f423acc3bb0bd11d1e25e84de8e7719f434947278d22189a391c4bd09c51c8625e83c709c5138625d84e08e2f12ec26f470f85d20c32385c42f0aa91bfe1e385fa8dfb127c2e246fb8baa18fa37cc42f0a9d1bde15683828de317642eb803285a312f42a742c985920b42377c3af08a91b9e3e987aa8dc711e425280d28dbf172c31d46d7855a0d641c346d580c21d948a890f522a6002c0fe46d3811611b43c846d1811a03b406946cd8f4a1d6235bc053014d0de61a383788d6710ec21f839f08b91ab60c6818b1d9117461f5920700e5165607d92088ae3017c27687c9214a050a2a1c295071a0dd225cc5db0c7d120e14a838d23121d341ba43fd807a100c1f583e5a40e01c21eec3dd200e103c7fb43dd880610247fe43b38222051a1cdc5950693130c2a743418222058a143c54b0e4d095e12191b683a30c5409d4191822e0bac0b1409b81ea013404d41598bf20f4a0a8c4c30b12153a099c10b02c504960b181670232153a06ec26b0356459a057c08700c20a7c0c290f6813b178c75a40998bca19ea023c2a905b5010e1d483a70cf501063b383e88073010406a8039008636d406f819d1e55010e01c80410086425c79580d90e7638fa01cc04101aa011c06f8039033a3bda01cc041008e035c06f80d5007206747184045845642fa01cc041008e038c06f80d5008a010c0468039009e08ac05782a9013a3d543e28f5b01323d2a057c0390082011c06f8045035a02cc05781511e6d02be0d6917d04d20954391913322e642fc187910924421bfa01cc041008e011402180dd04560aa404680e301be06b405780b301aa01847638e8f1eaa041401c87c51eb63d2c2ff91550f5e1c5413486b1072a3d0c02991d081bb010402380e301be01140d680af016601840218f051e6e3a3c7aa8347020a00e412c872322de45cc359918f07263c94112807522aa0f742fe8f4b00f311dc1fb4047808202cc0228043008e35ec0998f0905521cec70f80dd01b23c5c77b812500f2450473e413382661cec70f80d91dee456490a8eff04de3c02099c0b31cfa1b5470f80dd1e2e01e411186e51dfd01e609986d2808f0104022804300f2011c0ac819101aa356c06c819d1b0d064602486b682bb12ec26e4159808e0aa406a873b02b205741118de51b36039c3a38d8682b3013c04682a901aa06746c380e71bca1f146f48ddf013317fc91487ae808f0aa40d680b10166011c04c8d69237e356c08280dd0dfa37941a2837f07060c3c34b815922e642fc092c21f032d026615480b31d8e46741438125242a064406c80991c6d064671881331e490496092819101b2088c36b419184461b947924125824a03640738e60824b38c406e8f54808f0aa405880b301aa02340238d69020a06740928d8701ce37940ae91651aea019c12687c51bd2379c6ef85ff22aa1c5488a854302b5057610f82232372366a0acc0b50166035439187b104aa09a40e882da8133057404c4047808e035404dc247222d01e60208045013606440ac8349068201e46ad80d91b0d01e60d680b301aa0d1c8d882590e461c948b9874b1d4a087c03c8ebd24420e2c8a441598136010c02281ad008202cc7558dcb04ae05641a3831322120964191872505d20bc43a588e7067245220c8c045035a010405980d50086067437783491c6239440c887208693010c02280410166026c8c783491b36088c0ac434981aa013c84643419ca2036479b42879d1e0364702409b808a06b4021804101aa02cc04d8341069248541cd8287020a1f6c1118f8887370e6c74e8e5102663e221cdc1ad02a10d260d680471cca3a743738723233209521a0cdcb0de235a204dc09b033a46748c7828702d61b32143c2231d25095e0d68dcb1aea0d1c8ad918b04b1026e12b81ad02a2026a12bd09702b306b46e58151868e0c4c8538258824b35a40b58d8681373a740b58f368083011402180411e0605441158159024a38fc01b806f0d861b1c8b1870701361c44795817b04ad056678181251c7e05b43888f2a824b08ac78180ef024a1b420aac1a9239244040fd4151808201140218db502a236d478181551c7e091c0ac864313c105660b8816d1d2e)) (q (ReplayFast.packedGroup 6 0x99a743ce8707123a22930c11f032a3a42635c0c504ce00b40b145178a46149428b8c6aa4bf148c28b894ca4bb147c4b9522b91fe23a419a88e4a2e30cec55b50a581be45c21dac0e32149056602c815881b303641da51a78d0a469a887c0e3221d443614a910c90a708ac915484390a6210a718c0e91c613b260308ec89d871194761511b81ca446a2b8c18b0ae10de614d8378a4630a4c918525b81ee43e235ec0e30d7940b60c3902c9dc311c47704eb381fa3aca92cc2a91d69095e07e825683a306240e842538536094a3ecc46d0fb11f5623487d48f9b06343e647cb853a1f2a3e4c0630f9147c602c91f0a3b711848ed4ec781c23b1a03ec0f500f91ed606b87b4a397182c8e551b5855a46d2731c2ab1cc5495e30d83f6a4ab10ec21c84bd24a70e7c27152518bfe1aba924c0c5018e09840188438a48b11fc922524185e20c8a919c5310d2948be0e48db4a45b0a9c10d47618ec2000400683e4a45306bc10c5227862e488a912c679064d438611a90e0a31703c4055513984d644e2357d18b0d5d488e0d4822303f53f960d68fe4a443165c09a4ef98676239a719c8971126149c4534e219c4238cc77c521f8d161a043438d4aa43b478c2ad856712c5478e4ba855f112d321664091e319093206327864b1901483e498833b11d5481e2848326a31b00dc8c650db8a06436a902c5f124073e243335031823240c28fdd107028147de0d4829f03f5422e024908aa3e3090c13d85f9036207c28f5c4bd0aa147a633d914d23cb177c01951dd873a419a8edc39708861072839c1b720e5474e14f83132241463606b918ca3a303cc04051cf81be01ba8e6c6a3070527e623e854d0b4127a62f0842d0c7d272e4e591cd13d2072c4fc51cd838e072450649cb939227740e689ca9b0f17246da864f1b0d472e33a823d21aa0a9c10b51c780a602928e1c04d2119470607a9110a14f17fc85343b5807e0ed27a2c1a91e8946fe2da91b98a7e16728dbc54d02c946d61a8827ea3630c3c6f24e2182e605ac71043b582e60ed26c4c67509c5361625d84e29b07360c6c483ff1b0935de1ff8d76a2e345c403751a78c9e18028d1c64f06da3af28cec0e104520a4c3c88e5d0d82000c0375199835a44b28aac29922a9055611281549ebf10046dd4f45844243f27a0cf41080e3d127a8cf5f080e3d4209ec76322a2428c8a980090279465633a850ea32718c431791918ba617ea8c7c76f0e293bd62e485e89db70a7c8f34e2f9bea05f46f84e1d9c3a3bd40b88e2e9c3b05cc0b58e1c9af3448c09d4d61885e18fa6afc36b21a1355e0c18eda9aab35546b08d5302da357a6aacd551aae05c46bc4d5582e605ac6aa515b839a17c28a2ced9062e3eca412d145104a456a339c4b30b9219ca8c5c013000a1742751c4b309dd209631288251001359e203840d1d4535966b383ff1ac92096409848f10490ff61ca83fca3030d9419551678406441c0a15145a28a456c86b80cf018601ac034806700ca087c30e8625095a458c7de8ee31bc20c5c0d290511e9a0a840be80df2209458e40e880107c2202a8add14f22b21fae3f587fd06661fda8acc06900ce0ba4193514f8fe61fac19c87fca28b204c2b08806a26b07cc897c36103e119ce345867309dd44461238080a21f1b1c3b1840707d2001c038454382fe150a886c389044e0b1287ec29322591abe35781fca1ef19d433c81c0a1db099c1af8260a16714040a450ad872a10041f450ab8352429e15081fca14b1244848d1eb0ef54216026807e8eb71d6c3b8507fa13a0fda82ac60d1e05413645388910676222a825c39f086d41162cb8386a063152c0b4502fa1aa0852816c54702bd041e0c181070285408e02f818b2311403e07680a4a01b1314805c3ad0cf5402606180c1073e015c01950038a9a41fa7f2c29904053f8e02b83d29fc306240a14fdf884e0e6a7eec56917713f5e38f86811fae33e47edc58d0d453f5e340855f15193f3e0a4832a9f8f019c0a4802701a53f1603482170052034a7e1c4bb0cf53f061dd8fbb8b9617a27dac4c30a9e1f6c2894fad877217a27d2c42f08b53e7e3258f998b961f4c31b4f978c92173c31b4f93803648727c8c05301593c5604980911e293e263cb87be9eef3edc18b8edc9eb707242f84f598126023c2a94f558a6a1a527a5c52f0d293d0e834869c9e6f024c0488ebb011a00ac00c83d508b53cbe2b5855f10e5383e7138e2b068e383a721c52b0e2d38d6740816d1bed383e046808f1c1e38aa429c26f04d6390a421ce3504da3dda41ec83d038e0734421483d907a07244294f278126023424f84589dfb172c2f54e8584a2389a73ac093011e16342a94e27812239d4713816d02e23a12713ce75011a02446fd816b1c4d39b6049808f1cd93bee3f487f5023e202275cc08d0122023c7098efb04da3bf2736c4bd0aa9383e79383191cda3ae40b98e0e9e5700dc0374f27811a023c7758e7302e63852776c027028d1d0e3d687429ceb0234048808f1c2e3bb40b98e749e33024c04784c30b2e155a778c0930122190a715c08d011e386670c8f191d1205c47154e199c323bc2792c4ad08b13c6e7868f3b02da395273bc093011e466a70cce7702e6386278cc16b02da37fa719c1711c653c5e15581b7042d3c46881813a9e130a9c0d78235042d06f60de81bf0cf5) (q (ReplayFast.packedGroup 6 0x32de2b58565196d2dce5b985630aca29a2658cbb7182615ac5224bb78ac6159451e4b73996215ac54e4b5596aa32e42b58aa696ab158c2b28a728f571eac3d18602940b28145aa856b141528162b1856514092d8625e8b4980b2015427149f796e62d245b089f71a1e0d7c61190cf087e0eac1d68bb69a1f2dcc5a49268976f2d6c5db4b4986be2d245b989f724f229e2666cccd0aba3262664c65525ae43c475e4b6586be433a5adc2f10cf529e65ad85590abe29e25adccc90aca29da5a4cb73126a2dcc5a4898096b3157464f4b4986762d225a6c2f106b52d265b98b65169a2d645b98b4896b32dcc5b28b6713ee2d6421d84190b7a14543738b5f16e62d3430d92a48dcf1b9c96b4b49a5862d225accb7316b627dc2ac8b58986f4b5c87892ea96e71a8c5b94c2786be4b6a604c569184d2dce4fb8c3708762dcc1af927296e730244fb855b16e64a5c6914c37981227dc61b4a958ab22a5261bc55b0ac2343a604cc090ad227dc1af9279184f156c2b08a8e87b319541ec4c0993ee309c4fb92b908760d7c60492f4887711d421d4c09883217042de92650a2a034406392c7186e156c6048b3d1a320f6432a82d50c36347a604c73b0fa21e5419d8c091f8230c261bc55b186e34a297ac9f725e3156c4795265887e49943594c2786be309a975c6550d0a1a6a96cc33b18254b3e1069240a57327dc967855b2572158461752b98ac24ae2969c33b185d4b3e2ad856116e149e686792730877127c21d5273a19e10ec2e090cf087e49cc932c01f201d309e96992d9087d27de35189f6983f1eac3d1860087b3172c0e6863707b23bf25a9c56114412cce3cf87ce95931f5c3d28600940f0d4c35349f793ee2b245998a07147e187c9674b33959227dc1af8419140e2ccc54289f314fe29ec0e685cb0c3217ac97a8a7c966727dc5648a3f13ee2b249678a0695932d4c9778ac8960b173c32a926e95932b2430f927895df159466c4ac993ee2d4c1af841916662bbc564898311aa25e44be81cd1dfa1e4c30c87a725ae25ea564cb0516c22d9c5ae8c1f039218945644c1f9dfa1e4c30c87a725ae2d7a577c49f0b7a145420c8aef18522d3458e8c1f039a308c77e87990fae1cec6134aefa5d64bc493292fb0676337c0e68efd0f261e9c96b8ce50c360ce457752f1a5d62c145b08b5d16ca1cec3e887950f523bf496b81c916be186c56452eb96ce0cec6794b3393ee0d7c20c92eb24f24bc42b28cd719a62ccc0e685cb0c3217ac97a8cd4a4f327dc93c8565183949e6978856524f14bee19d8b38a5e315945ad52eb8aca336a4fbcb5325de15a497889f70c3e4bac2b4856106762a92975cb530ad24bbc97552f985e20c9a97bc4c30a1527de5a989f725df127c2e087110cd94bb696b8619141d27de2b489f70ac22a824fbd2ed0ad20d7c977841925d627dc0e68561154a2a9c2e586190bd62a7c97ac7930f4e4b5a4fbc56113ed4bbe2b08a9ca5db15a497692ef0676292a977d2ed0ad22d4c1af92ef25ea127c2de8515148e27bc0e68efd0f321f5c39d8a4ea5eb4bbc979c56925e3158452252ef86764bb62b48a110ad22d4c50692eb093e16f428a92ed1f82280a976c7990fae1cec50952eb8ac2282a974c49f0b814b9e24f85bca5cb0b4c16580d2a5c7065447a52e196f619545bb4c978ad6325a96fc56714d14b262b38a3c96a70d7c9648b53140e28fc19d92df15052d4e1af92c90ad62d4c97092df193d4b8619d8c0ca593159c2b48a050ad2159c9648a7125bf433c21c83ab075a15441aa867aa5bb0144056500b8756402a867c0c7219d4b6e96992d908714b4e018801f25a54b6606880c7258e188416a52d78b9e195431b52d5a1e218da964c5690ace4b22867c0d1219e4b1a969c3ad073e17ec31081ec992b4b4c64a8a610ac629e264ac5650ad63252969c5670ac215a453352d1950615ac64f4c0d981a15ac51f52cf86762a0a966cd39187a0cec5bc4c2d8d0230b2965c3ad0bc949a69348b60a5930cec51e52c788ea19b2962c4cb02c21542961c37b0d4d31a628d852718d14b061788e50a57f0e9423d8438a57b40d481383ff20394aee1dd8a3aa5730cec68952b7889a11d426e84bf097a10fa95ac47509594ace0ca899e859f19b4167862ca56311d42de52af8dce3e5a956c43f08ea1172929c093006604ac92952ab832a228a90bc09309ba137c1cf921699eb15e467a52a9803e0e7c95347978f561e5c7dd52a789c6042c09552a5867e2b22951c33b126930de19d8c36a53b009494e52a1898a00ca94fc5fb03c218ba5a4c33516914a76067843ea5370eb421f52998a4a149c63f5297867630ca94ac5250a4e31e2949c64f20d54a4607d84aca2e345c4525528fa01a10fa946c7a925171ef433252898d0a193c34d52879b6a199c1108602a50b33a43278ce09907192c32a8c829a63192c32a8d30a507192c32a8ce2a503047c454527fa12a19ea93ec03305f249ee263867aa4f30cec66c4f518afa33fa6c6cf511b1949de32a906aa4eb01641ea4bb7865a2eda939c49f0d6549c63248ce6a4df0f843004c878e761a4c3408b6e99033204643526d87ea1842935c64b20d51eb63d687e70d3907a61e581e90bf549a69328c22a4cf193c75e4aff86722bfa6f3c05f1bcd499619d8cea8dcf1b9c8695263866a27fa744c1b70556) (ReplayFast.packedGroup 6 0x319262eccc10a42317276cc4b10f8d14664ad8519132135c676e8d71080e3b6297fc1470a1d4bf62e58faca5f71cec349833b18594bd633e86811a114bbe3488a94a5db266c2ae896ea5c30e741fc52db8b9618da278c68709e14a2e19a8c329d27192c749873aa4df19249374b6798522d9c1968bbaa40b1e5494551e5877648125e2d29d04f11a263438689178932b606385a496b332b42ad8b58995b333c2b38cac8933128424c80d2a19306c486451818cf61a7e2ee91e489e31e0c83484b50afa13c434f813723014b661e084e2a5a712ec271805907a64b3601881f0a58b072479252c3826e0ca295cc1d703c600ca952c4c51ca141b6952905a8b37166c3514f43866a308a3cbc797254d3c96349906d1df91eee7a187ba9a6334c47928d3ea56f1dac3cd50f1a54e43c435052ad80aa484a67cc5730af233e2954c5730af2261280ac64b057240523d6c7ad254d2bfe57f832d067222ba953c5cb0c714a9677e929d8e5e1e7294bc1c9115949e67c48668a4e70cb44865269865a243a5d6c32d17594996021923aa19f433c4a55171a2e22542931c0c70b451d5635f87549f2f10647cb5253898a41c2915c3371209437620c90dca42f131433d46ef88321bba8b8c519130d433e28e8972a18f0ae43334f8d8f3e1eea792c6491a69340e32586890d3533d623e843899b7007401883d099b3174c33d4cb98a4a149c4a84cb58bb207642fd4c6399b614a46314c3da212143261dd20f12b50cf619d833d11652f664d3895b0a4626025e7c33911912a5654a922a979b11f42d14bbd811a024c06080cb1e492dfe24788ea8a2f2dfc28b851f13012dfe5de8bb716fd2ef66618cd90a42317a5dbc51b0a4e319a5bfcc7d0a32340a5bec67d0d0619fc5ec4b7b82920ca25bcc47d0d452dde2e786490c712d9629d84dc8a3f147c294894c969f254429089869697031c2ce4b1f963e40dc2d88f3c963f16b42d58f3885f33cec81a85af20750bde17b82f900652bfe482832f11652aa63418681171d2a5654a8cb9065a246a54accb912892a2e247906295134ab422d4a4992220cb449d4a13873e10e2508c2f70bb219ea507c5d90ba641fa503c4bb0a5a1372501c64f0cc9280624590c693f700cc17b91e893ef0f848d348518aca158c536443d873e10f21a9c4bb17790cae1a98a0f065519c62b28a9486a727dc19584bd258a4bbc934432b86560d4c508856516f10d4e1a9832b1146159461e862515fd10ee65a856b15410d4e19592cd06a615948b843d9859609221a9c56514210cae4fb8671065614c42de8475256e10ec21c84bd073e1372195c32b13ee0d4c33843558ae633d21a9d29d16ca10fc018802f003e0eac929432b93ee12f42a88a0713ee19c425e855125520cac5b28438865719c430c89f7065619c425e861f08321f6c5de8353075e0d542e58fbb0f261e9c31b92e10aca4bb4509435596fe2dd45be885116d10d4e4fb8671097a1f6c5de832b0aa2187c1a9835f08324a9c00e8b6125962d6c1aa83d90aca28044fd836d15510f662b28a1286ab2dec5a78b4b179a2dda195c6710c3227dc33884bd0fb62ef4962855106aa187c5db83c915120d4c1af84190cf64b2c0da81bb140615940a4832b11522aa44fd836d14920f644f749fb99922a2c4fd85791f192b0e0e681cb1585280e0a4832b179e280c1968b1f07b230ea5e7cbcf065a3102544c4bd012620948f484bd08321f6c5de8a89133d2f361b68cc8977b14b42854bb78c3e0d5425e92a7003a18645cfd2cb0cf52aa651288511439280e5e68bbd14062e7a544c56515522a2455788518af230da338c851141e2eda181c67106053f8e2ef867a976f2edc4288a989a27013c07780a495332a64689855f15492a662ac856515311f4e2e587d325ad2ede5db8851141e282a5b8c0d10709282e5048a0b0abe2dc2504c5590aca2822613cc270ab2158c6574cb986760cc44824c279972157468a4bb790a22edc6134cfd8bd632de8368692984f283c19d8a45948615645224bb790a22edc507c35f141d2ede4288bb6983f15f467e4bb78abe15949694a0f887617048679264941b0ebc2714a038d0e172c32a92d707c2307a4ffc4bd1fc521464288c2713ee27fc428835f140a0f1c25e84e3141a269a4ffc85113ee12f450183c709c627fc1af8a0d067624ec502c565209927fe25e83c709ba145430984e308320d7c5068a050aca283c86987d10f524b5c4ff8a00940b2ddc5db87d10f524b5c3518b7a940727dc25e92c524d2280c5024bb7a1a62dda506c49f0b8245f422e4851a09a27dc42884bd258a28349778565134d28369348cb690a321445db889090a327dc962835f10a22834977856512762ede1af833b10a1283625e92691407280c19d8bb71489280e2b5856525b121464fb84bd258a281490b8a0d1402280c9318a1324f221442949272a4f3498c509851524e5498e9619262a4e728342e584190e761b9c3e88a0f0f2a17ac30d89caa42f27dc25e92c5140a1594939485193ee12f495b84dd079216f425e84dd075e172c2a892c501261064428921705ee3eec3c987a70c6e1a8c8f492e0a4e74bbc47a4a05a4d228127f1c4dd0e8e0e7c7f149ff866a284c96189fea4d3433c21c8031004a007c92950cf818e11d40ce85c09a330ebc08e84e29a1f32dc53885631549))))) (q (q (q (ReplayFast.packedGroup 6 0xcec49d5401866a24ea9ffc6170c2a22fc9fc89a6a7fb0f1c26e53fb89ba25da91ad23500654fe619f893aa7ef149c28f84bb12ed49e693c85f0a38b11f425c475ba79208bc8e243bf872e107c3ad83bea7eb3f042938cb6a7e7390c29593f180ae13729f7c37305ce0d2a9f6c5db0c8102a6227804f01514fae085810f0aa14fa63278685095d4f9e24f8454a7cb0c4c92853e39122229c19a888c9c2b05cc0b58e14a4a30a7c1004ef388e24942741c47707f538b62de80fb0b7d386e70d817102d638b270dce1b02e63bca73dce7b1c0539ce7398df89cff382473f816d1d2139ee746816d1cf539ce739816d1d054f867008df91c0611c40d4839508021baa9efc63510dd4f2601d93c8a7bb00ec03853db84520f929ecc02d02554f5e01583d2a7ab0d6409253d388fa412a9e8ce430b6a137c2608148a79f1cdc15f53cd87460f4a9e5c1bd20dd47168e282bea79308bc0374a1388ea284a9e3c4190a9d4f160b193c180364f02874c29721d238c2389c1ab04d61c4a9e1cdfd1bee45d46fd53c1805e0f4a9dfca1f0aba2862900c17d240204ea9dec089052209ac87553bb835207f29dcc0f701014ede47a88f10af2240258fca5f14b215cc52b42f9963e0be29dac1b7055608529d9c0f527630a9c16e53af822205229d6c0f303494eae23d83a524754ea636a83eb274f0034009912ca74b24dc0ca8898a747251c4d4819511514e868e58f090bf54e7e1cf8cf4a73b11cc32f539b8cca476c96d53998b1a1542958c58b2562153a9cbc46109254e5633f86550d350eb633a85510aaa0eb467a539388fa10da591cb2311c14e4632592051df94e3e24583b91f1319947c485e89b0f361c189938a8d9b1b34300538d88ba12b4214845aa55f1e943f350dda1ba4aba501c48b14054e2e933915f1b694e2610f93878d2218ba946d28d0c6d4e1602c8e408693165c1a4520b81d2482a8eac05d23a94e0e86a821890770244046828d10754e06306907a83db07b41ae906e808b0c5c022520981ee0194904537f81e617129bec0910556034a9bdc46907320fa20dfc26304be06fc31f51b7822246da91bc18b246d029e0788475089e029c00f8436a6f3175432053758fe61ff419d9374a6ef03840395375904a20a29b9c3350fed4dc623881a90dd50d36172834ca6df19dc19352878b921f8c3f287e70f2a1e8c35f9286a46336242fd4d878d0a361a718c2971c610de60c2837898130c5c9184a79981229e29b6c10902913a760188e9ca257017c895448382fe120a09ec05f02794dae18991f68dd717fc37590a6a21f103401e807087cb1c64363806f000a07f2008d10f080e428c3e1801100060f926abc0871aad4da62c885c0a6cf015c85b812ca6cb015c1e8536385720e4294ac58d0b8131866348589252a31842948cd68fbf1f7c39d53618c82398c308535f811a024c22d535d811e024c2aa535b8fb601e422a5359828a143c994850ca6af08349aac145064d48d6991927a9eb3023c04992351eb14d4e19d87f4a5534aa47f8838f1e754bc699b833b25e223ba99bc9350ab624e299ac26f23194c4640b852910054c0e33b8324a58f08241c1490386d6240a88ec3830649313699a8c4c9fa3487c9814bcf979e0cf699b833d26213f2e91588b29f030ba47284f7da69219b2139c25104e53dd62c481349ee74d0c9634f71878a12fc2714e379c6e3df41368f729c93210c7e54e3d90863f2c71e82711ee13906049911c9c7338e47e88e4904de3e0271cce3904d609c47204e399c7209b47ba4b0986da0dac5845351a6464d2a9a7c4790b454d3606080c905a94d2e261867aa68703449a15349854a19029a3c2a504bd4d1699582a905a94d0e06382d4a68306c4132511d873e00ca789c0d104bd3aa67a38fb91bb63ff4754911d1e254cfe31a8254a67b0eac21b533b82920c9a929d33324f6494a99cc2af042d4cde19e88e8979b2f342aa532988fe0fda5a3d329168d4cd6602836717b54cce174867a84ef094413b5005867e232a7fdcdbf1ff6100c802533199ea15525cdd3230cf52e265c48b9a969f0e74993451f8a3e2d3a997c327265b045433d532b818a0e0a994cd4f04a23012993c2ed05de00ca991c2f326454c1603480cd26094c9627d867aa6470bd4019529988f212a28cecdbb09da35b276ec94b0a4a25425f5c06123392e6e5f2837317352fa65f48bea9a673b744a24c91898e0bd433d4c6399224a646314d1f8d423af468f85731a654c86483852112194c7e285931d8cf20c8a6a0c947138e0cec4804c91992233cc2918d40a6374234124531991e615f447852a987120e2c798492f86ce24ba92fd2a9132a15f44c350cfa4be433a98bc99d262b15bc4c95313a6260e241c78f3ca6273fcc1c58f328ec3018c3b04bcf91fe2f3c4a25311867e22b2987c9451237246c19988c8a61b0cd419f88aea6172f7c1b98b8c97130db41b58b88821b0434087867a8d1319f4344530985ea0c8a983c36b24cd4c062449300a60b019c1c18328a60719fc6825301876e148c8234edd9dba146c49b4cc7899210e25d6c64b095d146628c8980884b116435984252131234646a852711a12d5e4be852712ad2cc62938972964b2eb45ab4b239646149c28d8b2496472cc42908b2298d331a46308521198d3b7660385211835317662e85270a36) (ReplayFast.packedGroup 6 0x44b47a281ad1bee46d46fd51d78cb211043198438a36f06340c28e0b0a9a37ca604cc091be127e68f38df08edb05f40bd8df3236e37c203dc46313f21ec43b691510eee0fac905839300260e54220807b1c0127e614b866301d2118c32c865d0c661a5c9cb83eb22a21dec24b85a713f2475a9cbc393213215348ebcdf3030a060c6ff8df1055e0c841c2407b88fa024c14b866308c64f4c67a854d0c6637cc0ac818502f6060c6fb8dff1bea37c48eb8df90bfe088432c807b03f9475e033866301d20abc19080d301e6354c11991df01ba4ed46fd5091801a0a5c33180e908c6018c37091d70efa42429a9c22f1bed4a066fe91df852e03a410f84071de637e43318463047237dc01d80730d961df490590918ac6125a7acc2970cc6087c074823f048a37e46fb85ff26e242ac1ff91731c021cd436782c5071e37d2797c14d028e13fc00d8e09080a10247038eefa0ee354a76ed14d00653abe90a8d1f844637da62bc2a308ce0fd41fb84e70a1214042fe8e0b1c121a640c6865d1d861e243d943f381e6420c040908d0036007c0a385011c1213842848e0b0a0e1c3c75783f31a3e0fda1f9ce0107e611dc22b84431c0e102c62b4eaf8a0238242848e0b0a0e11ec3ed8d1f8c3a2f5c38f8d410d3237fc18e90a0997317fc1ca847107dd329e273850924ae382c25684730d3206348ef4be181a61a8c23c866c97b32f646ed8407208d2f661ff84031bd52f5e5ec8edd197214a44bb4b958a524fda5c2ca691643157c6534b1b8d3a19f468f4aaf955e157c68d4b1797ae31141b38bfe962b2c545ca837317c12c561b6836b17092c2e27c867a96132c245858b1706e62c82584cb09162a0d9c58d4c4d8a064352497c87b125e251a43dc87b12392e265c48c4c9cff0cd45eb4e6f8b92181243cc8791305112e9918324889325bc476833b1265110e2218eaf0892381a221c44b0886381264cc0e32122326271fc5930d4538862218c990c6a1de43b7841e9c2f0c3c3e54c9988864e5a5fbc04d222d2eee1cf83d497070a747374903920a24440ca888c90f7240c4824879a5022402438c36b06da2e0a432c5610aca2752431c8bf1166065444348618b4239c4069485b822e058a425cbbb17ee0d9c614483787aa0e7c22c48358ad215ac64c441b8836212a416d4010cea4d7220dc82d10ca218c430885702a70944049808d0122023c04b8e3f1c2e106c0a9885a9067388473f4831906621ec41a855d0ab220c2419ce6d106615a42b5856510e23c9c43c48339066159c2b0883190623c9c41b487b8aca157c7978f2710f521d61e3935e90e73bbc43a855910e53bbe2ae856310f53ba69a987fe9d0305241924e7181963d62713ce270fd138a671481711ddd38d671a8e709c47388c77481711d0139ee0658e6d0a6214b42ce4e2582e2389270ece1d1cf538f604680911c79500e064837e9d8303047605401812602443224d8989b60f525f8c7db00f21162519c3c71b121bfa517cbf1146615845174bf18aca15a45f8529d805e132460ec1630aa928fe60e8565147d469665b8fba954b2a0c2b08aa4a1f715942b08a7a97df2fbc2af855b145d2fbe518856917dd2fe687d8bf90aca28c287dc55f0ab228ca68aca9b0aca3452617c45d08b20ebc20c8f9e948b29142b2855f185d162e213858b0a9d3aee04880931d75076e2ec81db0dfd2dd62cb86a2967f184438d863e960f09e494e85ee8f6b46943da4afd91ca242c08f888c959715342ce41ff835208940ff4ac395962dd40e48b06838f2b0c59f81c715f9113e22780f108ea12aa35bd0fb0bd1114e22986b6a62f0874124525fa4be4c5c4d450e981d243a21a7cd7522be3bf213ac275134e187445f834f27ff23d419c893a8a8b18442a2906d863619ea1a7c34f04ea269c30e88bf280a26949ff899f0972268c49d835d06c2249c46c81c9205f0944836434f84ea269c1a789110c3a1d46a0588be8e57072477e466f89fa1c6a2a2c2af205d0d3e1748275134e2de430e93ff0d460d3c2688f810cf63f8c21f860b0b2e0c9c0a48361003604240f8870e89a30eac2a4843e84eb09d44d1940311ea50041a78910888f0434019434f8bb60ba433d84b90d4647142a489950b3a3f0c2ad897685ef0c9c9978fc3029109d6a06827506c2236213ac2f7075e4ffc4cf85cb280a26942a2892704a21344223866f0d061a044888987069e1e4c39587510bd607240e688bf11ea08341748323127622741b282b926c605dc13a434f8e7e1e9c1a744d1875e145426889771ad250464ca93f98abe2272223c3af27fe267c2e59405134a1a4c3e887d70f521afc31d8419088e259422a848120c624ea2a2d3ff133e22742af8569132a25dc6b485150a8a3c940e6835d11e9151634186811222261c1bd85970d4d0bde9ff899f0b963eec3c987990e7e1e9c3eb82f70a2a1a4c9fc866f0d061a0445f8911130e0d3c493837b259d0d3e128834f0c76053c2a2922113290bde9ff899f1f761e4c3d385cb05ee249c128863b083222742af8569132a25dca07c4bd09be204e099855485ef205c409889d0ad6157c2b48965132a25dc25e8d6909be0f041e482f723d2049ca06d40311e9502e199893aa7f706f413053f7a7ee149c9fd54098d0232da921c01d2485501e02780aca80b501430c89a6a80b186c9fc88bea807)) (q (ReplayFast.packedGroup 6 0xc546f840e987e603cc0748df9047e50dc00f911681d3383407990831bee474410f80e91bfe4dac8b987350e321cf485182471bfa0e2418981f91c62381c1a18df106ee04dc704434381e6420c6fb91d1043e03a46ff936b22e61cd41238dfd071238c470384770e321e24242908d003e329a09bcdff026e06241948343028213a482e85b91c1505be11f911681d303a40b744958fb638121bbc189052a0e2424a8d5301c2214c1198df9227a1d3439b837706ea0afc162834504d2398c6fd8089227e194c7064495831203cc9d690830102382c6fb85750e9212522bac21f22e647dc11f8df8892b0a541c483770d3238320b7c16f07e71ccc701416f80ca03cc7328dfb210637dc8e882471bfa0a640d4821f03f205bc0fd871522ae391c31987190f12383431a8e0501261f6c38d80d30c3a06cc367871b2162130c29f84e70fb617f470683f31b0a37c42918df3272e382c286818b0a7a169c2c040e981d237e411f860d1c7503a623d847708fe117c70680e91d9a37f2074c2a101e6420c6fb81a903f20184702808b1c16381c11380e90cc61b3c700844502de07ec38a871d22e61dbc3be915323b615d424a416f861e03cc6fc831702de37c2857c0d10d2e1a6470585a30b4e16e46fa838d033531861558dfb01120a9c6fe8e0d00be0a3c06880e908ce198c37091a90e9e445432c865d0c6a1a5c34c8e051c16169429f854d1be6040c1a3815e98af3834331846701d217f414780d109ce315c6f8805f031234e46fc82ab0c1e37ec782878b0cb2197431a86991c0a382c73084fd18c134e60c4805f063232248a9916d22e6003c1014c898012002c8b3436f8cc603a414782af055a37e46fd9415283237dc8aa90af06dd315e1f88c568fbb02240d68f4521fa37dc10f82290fba354a630c24b0366139c28485891be217f42a68df318c637f43a38e09051e03146308e07210e18645eb4c63851e0a9c1548df91bfe06b418c852298c303a46ab45238406441c08341b39c1a0314233847108e611b47038e031c16381427e8e0927da13f485887170b12165c843861918c6195c6308c891a72148c67540cd9be2062c70581831be617f427381ad28ae37fc1548dfd1c1a034406680c90a1e0fc4a2693971c0a18d4a028df7036600cc08b90a0a8af0a3c0c4831923f6080aa2ad08d1aa5513612593eca77717f4704828f009a01646a98df701c610449ee86c1223251346fd82ab1bf208949dd544d9bee17f4125944d1bf20a9c1058dfd051a09ac1178abea8a7198433184ad1c0d51460be817f289f37c41908dfea65b044c996544d83560a6411281fca89703f4a23ce072887119c7065101a20201ca14dc0f51aa600ec07c8df501fa381c06a80c502fa510c6fc829b08c2118ca228e051c06085c10e93ab043e0c3c273806f2206050214dc0d501ea354c07c8df5288637e40be803b0112031c062944b1c06511c10b821d043e0c3c03787e10d820a6c8918dff02820c6c2739264a89703e46fa80f51aa605f4044805d01fa381c06a840727ba1b043c89449853a3832a23c031018e0fdaa22c46108c611947028e031c1631349d5544382fa0a644295441828e37c289dc29104d644ec8cf519989ce13b48cc543f8a12382aa1dc5550b4931ae0358c6aa063183c33d4c6ba8760d64818847f18d63992a1ec63304cd31ae1ac80911d7e31ac6f2801b005e176c5cd543ba65200bc75f522789ce0a84a1d86e5244e37daa1dc71921460c5c0a05439801e07f268fc21f01ee1f7468f404b8096347aa1bc60d1c760fdaa1ac06501ea034aa19c30f064242f46f85431880e102470385b51c1150be1c5817f01120a6c36e874b22920dd4a16cdf3068a058aa15c0890536454aa14c233239637f272dd14d1cb5507e03493c900de37dc01a81af007a00cc8a68e00a75b16dc9d6457ba83e15eaa13c17d02f637c46f984ff275d15ee8e0857b1bf950963318e0ca84717fc706457b8af645dc6fb457b873215ec1c7822d15a9508614b8e0ca83f0e641ff8e01013637f4026807f0af715ec7065209871e066a8efcdfd045e03a414b92810cc63c5c160826b1bf501ee03d8496a333052c6f8513588de482470547339c1a3b343998dfc9eb30d141c3473381e6470c70083950e6641dc88b857b1c0d1cce07991c31c021ccc0258df7044237e411f80808443088465c85ff0eca43d48554edda38237f2399c0f309ce1ccc6f88f5923860e54700473389da3b7470591c108f237f43998e069eb303cc0a4801b20ee445c703857b048e37f276ec4e709d613b47048e0b0d9e16dc2ce87230a6939f60718072970706bc89a47338d9e38041ca857b23a11ca620383ff1aa61b3c700457b9eb2477c6a9436f84d60884160407b880e11c43db91d907da4244702857b00f6382a161c63505220224723826b0e52455c3a7873323522e0c1b782c284ab0a7412a8e7d0cb1387e23e84d097ef0e5c5fb8e008a9702248cc431d80b206040bf817d02f6382c6ff8df11be611e42da84ff00ce023c088859d1c3e152c18e81b31db95076044808b1bf6381423a8e64a8370c5c8905419844208a46fb8d53282f50543728e06a82b504c8bb8d52a82703a415082292817101c7794a13889a284aa02c22104d61eba904c46908c63814703809324114fde2268e00a72f153485851e78526) (q (ReplayFast.packedGroup 6 0x6143078e0300c633ec10685db1c1a411474484711bf60d1c88891890e9a45241c4838b08ae37f2888ce891bf6006c010802701aa039c06991171c0e11d46a98e05285218d45694cfb8c1e380c16483211bfe05140888df3022a0084013911101aa039c0698e0708ea11e470285571c1a382c35585470d3247e467d5111805a085c3078e03022237cc16483211bfe0c3c706821f00c6061404380b30042009c016847123121b743a68737223e1e2483c8e072222034c74780fd1bea37f488d838b0a8609a48a4834504be37ea888ce0708e20614080847508f2381470585470d32056c2b28582a0f308fc6a98ec1847a4a02307c1111be60b241908dff0226045433d8145005e183c9d5923b1c1a381423f8e0b0aae1aac2a38699133931e61a2943c85930454089802d04760872151c2391bed08ee305867a816702cc70641a79e0637da059cc791d820a3c01682971bfa02cc25c80b9847a085a059c2971bfa3b04147802d016608f410a40b398f20a746fd863d052e37f41518dff034e380c76080bd017202cc1478101005a0c3c17a83210cf637c426581191be608ec2fe820d20f2354c35882c91c0d41e61fe813b1c02428c83a91f10d8e381c6fb840727b908ee10b8f09043e08ec6fb8d5300763fba0d3ce0d051e3b0401681a70c1a08720d3d0791c0a11ec63c829d1bf618f401782f5034d41e663c8ec10832383414b8dfd239618fa839c2a31c1941761ac8df298f33b04706829d1bf63a241518c78a08b0bd408883211d930d7c839835a9d8331cc6fc4c7986a237fa639c2a11c191ae627385ab0b5e38246fa850101d2380c6a9840726f505be7608c4d1c1606e40dd8b0b1c1206dc018801d07ee38346fd829d0112039c063847b1c0a191c31a857f02de354a2bfc5ab08ce01742088c790e3e05446428c8b18e6125c2bf86b89d8300c41fc4e178c6a37ea291c2a109da17fc2914d1f88ce11c42368e071c06381404987c4820704040b18102957f062402f80e71a3e355c360916f224604ec0048abe9aaf039c8878e01229a01c420384111c0638248e5860d16160fe268fc18900be039c0008003027644cc55fce0d10d3119c1519152815f01840d6808901ce08ac18980af217e37cc8b98ec92856382c0c48df1022246ac3bcd23f1c111dde152905c8d6b08a49bb46b181fa4442328c0df00e112160748d531bf208ac6fc85fd01d2354c2048471090a4f9485591551bfe37dc6fd82a920b9121638e91190ece1b041f5800700e90e9e1d3818108af1c446fa43a7880e039c2388063053a02243c886c1074e115c2ff8df91e1237dc01d848500e5115e044829d08e20e9c03180e7231243d43708767080e1ad435883ed1be2139c2428df91c2e05321d3c06301ce1b843b384070bfa1ad435883ed043e37c42738149029a00b400d82f5022a08c466c8df7050a07c204dc29d267d01f60258e0301d237d423c80f700fa3824a1385b5095a1b943358df71bfa08b40748df50cd637f40728e0d052e11c43728df70cc203dc0318065013637e49be8dfb011209ac8b0409b8cd637f470682970dca37dc07b83a680fb03dc23c804b1c061b946fb807d1bfa091c04d8ec11c0247b41ca84011bf2383468f937080fb1b946fb80f708f2012c701942100fa41e410f823f1bf238341d3c0e91bea0e3c0d480e500ca429c38c91730e0e1cd46f382c51bf6514c73285a71bfe05fc0cd407d8096380c700840105661b946fb80f708f20194116807d26fa08fc6fd828d04d62afa03ed3e11c19012e025801f20ee007c03e8dfd284203a46fa80e5074a3814045839d1c020e9c0178e0708ae110c2308d571c1216c4205849110d21de43bb876f0f22476c0be817b0a7e37c46f986510a12052c96081689aaf50840748df501ca3844a13860d1c1a37e433180610f220e3c113916a80974ca40258c6b8c1a37e2025c47f07ea14246f8850309ce4ca42fe80e91bea01949138e0724a2039c30490a11c1a0a846ab8d3918d637cc6ff821f0096023c1ab8117222e2e6c0b480c5208931ae99485fd08fe0fd427385091be205f48fd8dff01ce152c6ab8dfb18d637ca928d227288d47ee18c91fb24a1489e23f83f50a12474470651f7a1ea3f928e8c0e91bea37c40be9226a2cf0e2c0cd4e3b8a0237c2073c0e301ce38ea89ac22b0d5d43f62398e0ca0bb09ec12b46e984ce10fc1a286e89d9b03940708e3b9bea03a46a94de7852209ac88d4dab9c0241f4701475b81c20e2414a875b06ea09a41358dfb068a398a39ec3fb1c051cce30682168d9f41546fb46bd88e23832358c4ed07d90746360912303a115d609e8de7011200346fd83ef0bfa3c5a16cc27b05b1069e93d83f482733b9c7004023836e37ec04481af1bee081c6f88575055e13b470581a70bfa383423880230d62381409c8e071d1e03f46fa8dfd045e1f82358c0c7036e06e42ef8fe309a3190426840239bee37c42768e0b034e00a4011801d01a611e423e8e071c0a04e4329d1171aa504e61cc80630076476435e875f02721ac22bac1b709d351246fd44859e120fce1188df686ef03e46d54343847a37f2164c09b1c020e5418782af226a03d40748df51d8205f4032857b07fe38141f587632146050427693b305aa382c23e82c8853f0c540d48223053e07ec38c91732146454c004813a826f) (ReplayFast.packedGroup 6 0x43d40c98e030bfe429c8908013061e0fbc273814c832702d40688115022600bc85040e1805e038423384711c0e0e1c70140e180c23b340c280b5022237cc0438115022602cc017918921ea03846ff8185022237cc04380b501a200bc9258e030bfe474a070c0d1055a37ec0d690a701c2380a0c2c0b501a204446f98115022602cc0178021004e02c40c3817b030a382c6fa8dff01d249641578e0d1aa637f46fc822901c2380c77994130812381c8b48e0881c3142484f923a816b04446f9802f01c2108c70180b5030e492c70540b5804e008407080d306a237d47478e0d06ee37f4233819301aa02d46ff82c91bf204446f980870c1e479a1a8ce0d0cae0d421c3c50920cd0d460888df302f6183c1a88e051c1a064c013802101c2034c06a82c91bf2018404380b3020200bc01686dd2312447c3c583870a96197c6fd86330dd1183e2118e0301c200bc3814387822237cc0bd80e10846380c01786970e060b246fc8061022237cc04380b3004e008407080d301aa1b7488f83511c0a064c05a8dff022a044c080802f2242152c1878dfb070e0d140af853f087e160e31e867a88470d447028e0d0326009c01080e101a6035405a8dff059237e403081111be6021c08a80b3020200bc2ff84710c1e37d40bd86dd2312108c89086d5225a447c3c58e0b02b60c3c009863307de197c2be86971eb2057a1a8ce0d0326009c01080e101a603541648df900c204446f9808701660404016846d06a21a5c2c18e030bfe183c6fa817b0dba4624211854b223e1e2c7058dfb205a31e432f460f81aa03a474785878e523bcc6a9458381c200bc1fa83510d2e383423680270042038406980d5059237e403081111be6021c08980b309ce42d470581870a8e1b743c4858686a3383423680270042038406980d5016a37fc1648df900c204446f98087022602cc08085831c060d440a290b5070e382c1a28187222640b21a8c5831c06383423684190326009c01080e101a6035405a8dff059237e40888df3022a02cc080802f247617f41a8943b1c15160e70682c91bf217fc0c980270042038406980d5016a37fc1648df9022237cc059810108d20d44705842302f637d40748e8f0e521abc6a94423810e44849d4830f1e5d0d460308087030e448436e830f223e0e1c1a2902c8327038408a8113005e064c8508e028327009c07082c91bf23834a0c8dfd286a1212070c2c91bf2108c0708e0306a23832070c423043e0b246fc80e1032637ec22f80c700c204446f98087016611fc23d8e0b1c0a38340c385470dc21dd43ec8bf7090b08ac6a94423859237e407081931bf6117c05a8dff022237cc2118e0308fe11ec7058e051c1a061c31a81988847121470382c91bf203840c98dfb1c1a06b422f81111be602cc00d90a70bfe1c742a58767030e108c70583990aaf11f4702448581c2064c6fd845f059237e40888df3016611dc23c8e031c1a382c2ff81870a9503861648df9022237cc08a80e71c0e383423b847908ea380c70585571c0a17fc2a385831aa6038406f8dfd1bea45a47048409090a31c22c1c0e71c0e03a46fa80e508af1ac46fe4351a83237f41158eaf1aa5064e22f82c91bf204446f980b30326061c0bd8e0b1bea11fc23c80e91c1a380c7038d530bfe1ca489a419388be031c05a8dff059237e403081111be6021c059801b2312454c87a878b22a238340c9847b08ea380c70385ff0846004c853821f283237f41a88633237a19621a8c02d06a2099a211c0c70f6e51520c9c1111be6021c059845f059237e403086dd223e38348a99151018e040400d802d1c0a064c1338345205a382c23f84791c06381c2ff91d928a9064e7028e0d08be021c05980610dc21dd48a9915123121e2c31986fb0326151c705847f08f2380c70385ff073219641f5848b083d064e22f802f0036108c210839708820f4c700415b8aa210fa05ac1111be606141648df9016604040108027005a383422b80d501ce034c703847708f211d47018e0b1c0a17fc34c8547016a1ecc3b9939d0faa18cc8768dfa816b039c70384791c1611d47028547016a447c3c4815b0b06169c0c990a91be9115e70681111be606141648df900c2021c059860f0e4a462436e915321ea1e248a8845709ce2e1c70185ff07de004c8f94b8789ce04446f98185005e14242808e0b1c121a6476180791c0d115e0888df3010e02cc0c282c91bf2018439291890f1643d40178b871c16115c2ff83f91c05115e34c82c91bf202cc016939d0c6643b46fd8fe5061e115a5c3c2c91bf201840888df3010e02cc0c28725231243d401782411c0617fc18991d3244650641158df71bfa1d2e90a8d528e4b044c088847308e211b47058e031c0a42d49d54457822237cc1648df9022602cc01690ed1bf60c4c22b460f8bfa38340888df3030a0d941648df900c2021c08a811301660404017801b005a19ec2ed85d321da37ec1ad81ad068e183c129825904d218d470286570dba152c88f821f02be07c429f8df72132072470586ab0d322ffa32bc113022200bc239846708e2382c7038e03216a419a307c087016604043929157223e46a40af847108da14fc70190b11c09115e0c2836500c2021c12583471fca0d6c5c3871922e61d2c8a9865706f10b260888df3010e045408980b305920c3c190867b1bfe)))) (q (q (ReplayFast.packedGroup 6 0x1c10e85fd0f6d04de05c8e0b0222064c6f981131c0601846f8805f016604040178021004e00b4703859508f237d4069817d01ee354c09b84e709d638242da859d0a7e1534702808b073246a436d876f007a00ec20e8e011bee11040ac41378172382c0c98df30226380c0308df10166040472e87610116100c7028e010a9a41d2088c021004e035407380d308f2381a05cc02d026e37e408882af01720c3c10a835b1d9a0d0a1adc1931be615b408880b9061e0d6c6fd80890e050d6e35186d6817304dc6fc8111055e01846f8818b0226380c27681931be6046408b80b3020202e48b68089011637ec70283590b063a2205cc02d1d9a15c405c8dfc822304dc6fc802d1bfe04441ad8ecd1bfa0a9c2b880b98bfa02e21adcdff0226380c08080611be2044491b86f50ece44cc09b8df9031613b40c98df3022e017c059802d22da50ac0068dfb07de0aac2fe8325043904de1ad86d51bfa044c7018e0d0bfe04dc0308df1031613b405981010ae232248b641378226380c0308df102020a941548dfb1bfe0c6409b92368e0701846f8818b0226380c27686dd8166040472e46d59c1a3b340308df10316044c70184ed0166195e2ff941906f1148e0c5885286f31b549d383ee832738341bc8df900c237c40c180870226380c05985ff08e21c0c2918dfd1d9a064c36e8d530632195c6ff45238e0603440898e0306f237e42ff80611be2060c08082a5055237ec6ff81ad18c60d1c18c852309ce13ac3e586dd1c16382438a80e7222a381c8df815e8e07044c70183791bf217fc0308df10e060c5c2b8470380c237c41bc8df9062e1b760898e0308e21dca2b8c1131c0601846f881010042009c06a80e701a6381c23c84751c1615c47024379805a0de436e8ecd1bfa0a9c05c46dd8e0601846f886dd05560abc1538dfb1bfe37f418a87248dbb383404380611be2060c059805f029e0de438186dd2146044c7018101005a087410b830f05ea41e48b692370236381c27384eb1c16132c70487b388f216d42ce47038226197e35e8e0286f3044c701802d06f20abc32f8703042a0c3c35e877380c237c40c180870166040489547038e0637f41bc82af0cbe01846f88183010e044c701805f0166383411f84710472354c3c88df70d824f22381c02d0e0608f48444703810e01846f8818301660de4157865f00be044c70187031c0e118c36e90a328651c0e1bc82af047a065a32fc5fd0226380c0308df102020084013802d01aa039c76680d31c0e37f423c8475047a42247058e05061e15c21bcc061005a0de4766865e86f3018401683790cbf37f411e908905ea0c921bcc0611be217f46ff8e0d0222017c0898e0308e2060c059808723121d343c88701020245b4273837909d638242768e0b0f1600b43928dfb0e060d1412f8e8904d218cc8e2865f0226380c23880611be2060c043805f01661a5c1b591270cc6168c2da8e068e07044c70180611be2021c0c18101016645b42758e0909da382c02f87028e4b044c70180611be2021c0c18101016645b42758e0909da382c02f83470e07120c91e8df486f3060c15582a718c237ec6fe8e07215e0de2374c4771c0d0d6e03083171be1044e08980611be20d6c0c2465785520ab46fe8dfb1d9a08a42a5435b8c1a0d6a329c22b1bf1183e6ff8e651bf509360308df10042009c126435b805e0d6c1fb424d849a03f46ff91ed063237e2211c03d01ce32642498e050882400a1adc113061e01846f8802d01a208740c2c3171bf1044e089847f1c1601846f8845f031611dc70380e7020202cc23d8e05011644aa089c01b06b6381c77781131bfa3b3401783f70bfa0fd4059818521464f6c635411386b6381c01783f707ea0084013811301fa1f148fa81b286b700bc1fb85fd07ea02cc07384231c1613f4704804b1aa6183c0c284111bfa1bcc851835b21ea1b1c6fc8071000a080a307c02f07ea108c70584fd1c1202cc0c286f3214643d420886c7070e0b246fc442381ce00bc1fb85fd07ea131c27380611be202cc080818b08ca45b40438c891be637e408b9030870f3b348878377a70238021adc113054e0d4668f8e0c859308a435a800503f506160308df10202139c09f411380c237c4080802f02260a9c15482a51bf237fc6fd83f507ee139c2fe8fe1026f441c7f2411380c237c40598101005e008401380d301aa03e46fa817d2256021c6f9811702324282088c061026d041e81883f681c311fc23d8e0b0a8e381205ac21d24760c3c273810680c3383405a80611bfa0aa415282a71bfe37ec6fc80e10e2a04442fe83131fc904460708715016a01846fe82a71bf20aa46ff82a51bf6044470183130f95044605a80d123f903860888df3016a01846fe82a91bfe0a946fd8347054e37e40d6818501a202cc080802f22ae445412c815f0c6618d429f843f1c0901860308df901c2354c11981111be602d41578dff055637ec1a3811307123b3438982a2822704446f980b500c237e41578dff055637ec1a380e11aa6044c119835b07122b42070c1111be602d40308df9055e37fc1558dfb068e044c1ad80c500363a546ff80e91bea0e3476687131bee08dc5684061816a031400d8061043e08a432940619d9a0384705847300c1064e76685ff1e8a505c6fb4061830a01840888df3010e02cc8a991512312) (ReplayFast.packedGroup 6 0xe1e23183ff22510dde11f80e91bea15ec702846323820204842807f070e37f406280c71c02007400f876522a20a5c33183ff042e1e2c3bd920b0bfa475a1a8ce0301d237d41bb8df9282a17fc6fb90ab22e61cd41a84377847e0ddc39a9151070f118c040908500fe0314700801d07fe0e5410b85fd07d50dde0748df506a30e3c7184347830237d20d3c18b031a513a089c23d02de1cca05ac47f016a0a9c14d8112816b3844704841108fe01746fe81a72476139c2848c4d1be20e1c36086cb22de448c3be8347043e0d4410e80b5061e37cc0a080bb284a108c1bb435181ce0abc1558dff1bf638340c4808910d10d1e10c8217061e0abc0a081891bfd069e7088e090822039c1c9839d074a38047028461034e087c78b8dfb1c1a198c71041a7873a380401e83a51c0a38447048411284a3262081c0df061e017401081031bfa0a9c1a8942e8207092c1598103043e160a0c7c3450a85040e6fd8dfd020637fc1c6818f034e37f40818dff071a008448f834702c637ca0c7cdff1bf6023c6f98b4d068e215a081c291011251441878ecd00420abc190831b031e37c489f838f0206507c3f7820d1041040e22f830f0d821b1c8918707027605040cd810309ce169c2bb837b0b46382a0d3c30f1d9a00841a282f10a861d248b7941e831f08cca28818f061e3b340108321063637c489e8737034e37ec713941f0d82448c85e85879d7e37ca0d3c5fd1bce069a2c1cdfd071e08cc459429b853608f4916429b9e1237dc01d80f91bea03f4703805d01aa0314a28823100de08f48b782171e2e51146fd942b0536513a2b8ce092356382a275c03b01aa19440398df5045e03e46fe449784523b348f044919d9a0ff6a12849686df380401e84110452509464c8494868737c40c489f8849b10242078daa832747446fc41598baa17ea0a1c03b052e3b3477980731bf21b040349179052e391c7798dfb26fa37e209fc021028d04de18b87b8823330246a94113847a3f12088c0211d3102ce15380b31c06085c2fe8e0d1a3e0ff407380b9832e381a059c2a70e6501860b48df28043044c70186bd1c1a02e4705813f022204dc0c98df30226380c0308df1003600840a18dfd2436381c0ac821f016637d400892191aa502ce0ac821f027e02e47058021032637cc0a18dfd2436381c09b81191bf202cc0898e030bfe009c0748eb501f21ca46a9847d26860b7477082251c0a19843b28df70f1609ec70b865882b304fc05c8e0b0042064c6f981431bfa486c70381131c0604646fc85ff022204dc0308df101660de40be8df501d2161a0a1c1131c0604646fc85ff0172382c09f8111026e01846f880b30042009ca0c837902fa37d407485951aa6504c703413f826e04646fc81131c0601846f880b3027e050c70685ff1a7237fc15482ad1bfa37eca0c836f22aa381c38e87671dee32e470290751c01050e0688137023237e405c8e0b0226380c0308df1020202c40738ecd1c0e37f412682a5028638346fd86f30bfe47da09fce0d027e064c6f980b91c161534702853f026e04646fc81131c0601846f880b30bfe34e47808dff0c6a0ab46fd413f81a204dc05c8e0b00c237c408080b101ce3b347038dfd049a0a940a18e0d1bf61bb43b7813e826f04646fc80b91c16044c70180611be2139c2758e09026e039c76681111c0e37f406885b5049a0a942ce8e0d1bf617fc7f2918f027d04de0898e0300c237c42758e09023237e405c8e0b01660084013813702fa37d40748d531c1a05642ca8e070e5208ac77941598b6e03140d1413780c237c408c8df9062e383409b81191bf202e470581931be6044c70180611be2017c05980210bfe05648a9912122a245cca0c82031bfa004c0d4921b07d637dc70384070e9505660898e03023237e42ff80b91c16064c6f9802f0112022c40f8dfb1c0a11f42a6843f0c7a184209bc1191bf202e470581931be6044c701802f01a204dc044808b1bf638142a6843f1c1a18f42ff8611103d04de09b8dfd023237e40308df100be02cc8a991731c1a044c70180b30bfe50641004137823237e40898e0300c237c402f80b3054a38346fd85ff011243bc7f241198172382c08c82ab1bf6383404480b3054e37f476680611be2017c1578dff03121b843ba813f0f221c040688101026e37d41c68e5d0312139c2ce85a7033504fe0c98df30226380c29f854d0faa381209bc119055637ec04480b3054e37f476680611be2017c1578dff03121b843ba8e0d01a202e470581931be6044c701813709ce13ac70485b706b61674702853f0fa904de08c82a71bfa3b340308df1055e37fc0c482ab1bf6022436e41199c1a056409b80b91c1604440898e0300c237c4080802d0232354c20383430bfa0fb43b1876721461b2c2488215061e04fa248c1131c06101c20ec21f00ed0d0e08c8d530226380c0168ec1042d05660ac8d530233064c6f98119005e006c0108027005a08fc10a82170c162e6a0acc1131c0601846f884eb1c12139c09b80b91c1604440598101005a0d0c0ac817d1bea107406380b9033e382a20ec1131c0638340c98df30232045c0108027005a3ad4940823b042d0d6e23e8aca8687044c70184070172382c0c98df3005e022c0008e0500e211f42a684370d961674220877d0b4e12420acc05f22561b8436d830f0ece)) (q (ReplayFast.packedGroup 6 0x37ec8aa87152232455c360809b01be381404980d3055238346ff8467015d037e0588df701ce37ec6fe80b922aa1c548ab91190d82026c06f80751c0e033c035804b1aa6106423080af1bfe0aa406988450c12191c7068635108d026e0d680df1bfa033c068847b1c0a38348d9809a81cf037c03a8e071bfa033c035804b1aa647d412a91f108f619847008e05007a103464c40b180ea381c6fe80b90161037e03a8e071bfa02e410f8243047a37dc6fc80b181621b0488c90ab1c1902c60258d5301ce472203acdfd019e01ac05c804b1aa619ac23b8eb31c1a47d42568dfb0b4e0a7406f8df9035a063c10f824303fa37dc38c911900761e2436091cf1bea41842dd8e0b1c1243f403a91c9081e02c470091dd089a139c70285410b01063e067847701be37e403591f51bf606b43358e0d01720b7416b82a904d237fc0c787150e32455c3c4809b04a638146f9871b09ce1f6c706860927da39849cb853f0f9a382a0c7c04b04fa354a06fc23d054e18347e240cf831e19ac0678df9047a4ec2067c18f0cd6033c701804b1aa6037c70281971c02100c70180cf031e19ac06f8e05032e38041ca8e0d022208920cbc44d0955037e701818f1c1a11c433580cf0172012c6a98399032e037c6fa81ff07d61d7c1129157043e0b7416b82a504d237ec0d6809a844b11c43759371035a37dc3bb8dfa83ff012c6a98409095a16ec70441978116063c70682a11c0611c433580cf0172012c6a9802102221abc20484ad1c1250c42dd8e0b1bea06048908379061e46620c7c0cf1c0602e40258d531c0e039c203846303fe38148ec91510ef60a146fd809123da37e40c786610926383422282a1032e47c41128df6850b092c0ff8e051c06012c6a98e07080e033c1428df9239647b432393df1c190a1605c804b1aa647643b290f504fb08ac8aa418f8172012c6a982a523ea0b6c16e806704f6087c6f88df7062e063a12ac2a505b107fe067809323da37e47038e030096354c70682a10456065e0258d5301ce502a088c04b0909033e05c8e03019e4d0c13480b9019e117c068804b1aa6065c16e8e0d1c0e198413e82851bf637dc0d583a704aa382c31a8556819f034406780cb0096354c10f8243047a37dc6fc803b1c1a42ac38e91190ece1b040c98e07241a11d47058e050f923bdc0888df08327101c73e40b9817237e40c994231c05064e2fe81931c0e3acc83e87db08b5064e0258d5303fe090c6fb803b043e02e46fc85fd01ce064c22f847f08f6382c7028e0d05420a7c700839d07f20e6c16284111c1214042918df0858b022c073804b1aa6008473e91d50d82062c0c3818d0eba37c46f98dff0a0e1ae4280816906ae137c1da867b088217cc1e7429f890210342218c99072e39f432486c10eae107a0c9c04b1aa607fc1218df7007602e46fc821f0bfa41ec700840d1cfa1b0488c936b1bfe0aa40c94221a16637c20ffc0b91bf217f470685ff1c061f6c0ff8e071d6641f422d41ff83fe0a9413e82d4824710442d581231cf907fe0738e0d017237e42ff8e030bfa1f6c702846d01160a840258d531bf606b431a819b1c020e7483d83f926524d0c70582690c86026c2bf91af1c12408c71d419b8c6a1204236803d081a110c1cb83bf1c42179c926419380d6034c01583f6817308f415380b90bfa08f478b8dfb1c1a0a9c7e281931c06012c6a991cb080e0e9c705847d0c8a381431a804b1aa63c246fb823d04622b7a0c9c2a702261ba20c7c1ff0076440209ed0d5042d03a6a1f8df080fb09ac160405f831e058a025c0e91bea066c6f8805f02fa01f470380e70096087c123823f048a37f46fc8df728420e3c18b92230e3245cc87a90a30e0e1cd409d8571058a002424391888097383407a8dfd0096380c03e8e0706ee37e4a0c8350809701f4703846701ea37f4a1080e701d237d40cd8df102fa017c1c7804b1c1616bc2b887090e021cdc3c88e31011200241138dfb240237e418793b481eb03d4040407d9dba38340cd8df101d237d407b807d1c1611cc3728df702fa017c0328ecd284204f40c9823f1bf20c5c911829f22e637fca0e9152832738340cd80f7222e007c8339437032504f6a108ecd1c1a066c6f880e91bea01f4705847302fa380c83b84ed003a013409e8e0119720e546fc83ef047e17f42ba830f0431066e1f484e70336381c3728df71c1a115c704850123824ee49088e031bfa08fc70082211bf1115e0cd8e071c1a0fa407b807d1c1611cc2a186e51bee139c0748df500ca16b422b84770d6237f411685710e121c0439b87871bce16146fd86991cca37fa22bc0e91bea0fa40cd8e0700fa382c2d68e0d08e6150c2738e0320ee013470090ad0ec61c1c22b85719d9a48222a1c0e91bea060403e8e0a83370fa40748df50336060470585091c0615ec3b68e048337066c76e43e9804205220cdc3e9284203a46fa819b1c060e3c6fa80e7090200840a485010a12382c2e18465102a2044885419b81d237d42bd8e050042150c7008065009a3904231806301ce0e3c0cd84051c1245dc84281491bee087c27d93bd037a37ea0cdc3e90336424470643e981d237d401085af0b6215c20cdc0e91bea0e3c01084630336454474c83e88337039c382819a8a87118c031942101d237d4073802107fe0e540a484e707d245448a9838f10bd) (q (ReplayFast.packedGroup 6 0x1cc40308e071c1a198c88640cf80c2381c04d807b1c0601d40398df90526012c6a982291d9a017404481ad0a963c148a985fd235e1e2c8b780b91c020e743ed83f71c0a383406886350cc643a412c865b06d606646ff40b9807a103473e406180f6380c0258d5300ea01cc6fc82291d9a01842fe907d1c0200f405c91470ee102e603d8e0308ee01842fe83f707263a0c05c8e051c1a01ac06f80cf1cca37ec31a809b00421f6420f853f0882491c0898e0b030e05946f941138a1216e471740e782fa37d2030c0b91c0a383403d8e0308ee01ac06f80cf1cca37ec31a80731bf206b404d80750526012c6a982290042455438a871d22ae1dbc3a782590cb20d1433084ab0882108429f815700c1037e05c8e05011601ec7018477013601ac03a80731bf20a4c0258d5304523b3406f854b01ba183a06fc07500e637e41498ecd01723814045804b1aa6017404d807b1c0608a42fe907d1c0200f487340dd813601d40398df90526012c6a982291d9a0084890830f06325102067cdff08ee06240c6817f1be2382c6fa85090b721a942d140b980f6380c3ed85fd00e601ec701806b226e01d41598e0d01720ac46ff83a50126026c6fc82931d9a008438d84e71a7237c42838509037a1aac0198035017237fc03d8e030e36026c03a8ecd00e637e414984e71a7237c42848e0b0d3206341d284770096354c114805d21ce0f944248789194d02e603d8e03074a11dc04d806b0096354c03a80731bf208a47668e651bf6419c3ed85fd019e45543ee8e01223200f436086b5081e3824280866f1be2062c705409b80f6380ca218e07013638342368494813701ec701806b1c1a11b4702913708be01d40398df905263b340258d530452026c1a18dff1cca06cc38d409b80f6380c01081490a1243f4705407b804201ec05d809a80f7008403d830f288201ec039818480f701cc6fc807b1c0e508c0258d5300ea08a4149820122321b0438e874f0ece02e47668e0d0d5e100c70084091c1200840aa806f1bee001c18e83ef1bea139c0a48df10316382c23c90611dfe198434b865c8173008404dc09b1d320374234846f1c0a02e470540dd80ea01cc6fc82931d9a195c70640b980f6381c23c804b1aa602e4201943127ee12a205cc07500e602c66fc82930096354c1148ecd1de6383204dc07500e637e4025811880f701d40398df90096354c03cd4131c1901ce03a804b1aa6026c1478e0d00f2381c0588e0300e617f4119807a80e7012c6a980751d9a026c1478e0d055637ec1578dff00f2381c0588e03080e01cc6fb82b32502032401080e71c0200f411980af809602bc6a940b180f2381c04d82af1bfe0aac6fd8e0d051e034403a8ecd0096354c9c0860d1c021f6c01e840d1c0a037c0cd40af83261b241c487371c6101ee159804b1aa64a04331807b016101ce044805d007608bc13581ab00e61b0436491790e6e391c8cf807d057e0da4326879080f3026c1558dfb01120abc6ff8e0d051e01d40258d53015e380c306909b00f21f6c1d48e0508da18d405c823924520c3c90b831f1be2062489f40b99bf63b340258d531bee08bc1c49174815f026c1558dfb01120abc6ff8e0d051e01d4766804b1aa6017423880dd015e3814509839f089a41d4319937907a646dc02c91891bee46bc72340af81360abc6ff82ab1bf6383403a8ecd056618d4057821f04720e249e140af81360aac6fd8e0d0c6a037405c8471055e37fc06880c900ea3b34159804b1aa6017401080af01ce37dc9e182c302860e3433081ff1be9039e03481af00b217e4914803303e60e8c1d0933281bb026c1578dff055637ec14780750096354c700803d0806037406fcecd0096354c10f823900e637dc364838904d64f3a06ec04b1aa63804201809b055e37fc03a823307122b5205cc09b1c1a11c415582af1bfe0a3c064806900ea3b340258d530bfa182c1058213041e02e470280cf1c0200f41ca8403015e1742067d3ed142502e670684711bf60224159804b1aa6106431a8647015e2b3c56f84031c0202e46fb828d04d62b1205ccecd0096354c02e802100b217e472d81f303e20bac1348ad307120dc487540af809608cc6a9409b80d201d40258d530136381c89b8e050172380c11980ae8173026c703806908ee034c015860d00f102be04d8e0700d201d420c80af1c1611e49be80d31bf6383431a80b91c1a11e403a804b1aa612b4a1881430546210205ccdfb1d9a198406e86431bee08e442340af80ea008470680af052e0e64234808b1d9a012c6a9805d0042454c8c491510e9a02e43e483ef1be24664190830f1bfe0e248dd40b9852e3b340258d5300ba1b4c36085fd1e064f246fb40af834e062ca20409b80ea0acc0258d530136380c05785fd1c1a4a0414b866300f608cc058cecd0096354c0c98035000e00f401d87b71c0237dc3b285f9035e1cdc0f88269058101ee33184630096354c2038ecd0d821b2c3ae877d00f502be04d8e0300ea0acc7818df70096354c117803b03261b2439b91df1c1901f6148807c813701d4766804b1aa600843069055016a37dc705803b045e1194706816f052e198c10e8123061e069c70487db1c0a022c89f822080eb37f406780751c0e026c6fc82a70c1a044a04dc04b1aa608ac03a8e071bfa033c03580b90096354c0588df701ce) (ReplayFast.packedGroup 6 0x1c6f88dff0312012c6a9805d008a035400090e6801f012c6a9803d00bd00060058dff000e37c40448001001237ec0078df7036201840e8805e80c30114062804b1aa6087c11482151bf1017e02280d5009601bc6a9400f9bfe012c6a98009000e37c40c4804501aa0c54038400b9bfe002c6fc800f00be380401080891bf606dc0458e05008a030c9c28df700120c3c0038df1031203540258d5300c237f4038c13b22064f22030c0450096354c14d820d04621fb202fc00f0012000418780071be2062402280d50096354c02f8dfd01fa381c2068f1100e1017e00780871be6002418780071be20624022802100c23a3c6fa813b0de61d3402f4061861e001c6f88d790096354c36082330171003e18780071be2062402280d50096354c02e91532266003c0038df1008a03540258d5300ba00847038e8f01fa37d46fe90bd285a120a007c0071be206240258d53061e003c89f8dfc808306bc72d400f808a03540258d5300ba001c6f8818922a644cc1878021217a2afc6f982f102c50036006879122a644ac36091730006003c88780710406380420385fd20f6380a006c04501fa381c0038df101aa012c6a98089001237ec09d91f121463804363910e8017001c0fc8328800f01046fc8c73008237e40069119027e0c3c039821f217e37ec022800700c201d407c8df501aa012c6a9805d03f6002c3c8924102f64172039c0411bf2012c6a9822b00e501d6022944b000d01ce03083e9008a001c07c8df506ba2f3c7a5886280c301046fc800d223204fc18790bf1bf6011400380d50096354c7558df718e60552020c13f061e00343a28045000e03e46fa832128a237fc1c58041068a41cc1ba40418096354c022800701f237d409f83211bfe040c6fd838b053608347558df7046222ca006c045000e03f470383e901aa012c6a986c1001a37e40208e090a0213ec70190d5080e018420e908880c3011400380fd1c0e03e46fa83e90082382427f8e0b0b5e00346fc870101aa0c84a2891671bfd0106022804b1aa6001c0068df90d8203f470380d501860304010841109d6443c6fb8e0121c206bc18f8e5a801b1b040258d530456011400380fd1c0e0fa406a804b1aa648fc70485011c06101c03b400787d2001c70185011c1237f40308df90526012c6a98229008a035402084111c0e003412687070bfa0f92020c3e9000e380c2848e0b0a0238240258d531bfa01846fc804501aa125c382877b001a381c23285ab07f900361f480071c06142470585011c1237f402280fb1bea06042d68570800f001c6fe80610161001e00386c11bfa01846fc829307d2139c0258d5308123824a1184ff001a382a003c021028e012c6a98dfd00c237e411483e909ce011406a830f000e382c27f8e09081201da003c2930096354c114804508de01cc0c08df51d1e1ca40c982c9000e010438e4073808a0354a11837880c337f402280d50182012c6a98021028e0c7c11980610d82507a030c0611c0637f40108147064237fc14a831f07d2139c03985fd0c16003433d85051c1501ce3a28021028e0c846ff8045018a3c0c6fb804b1aa600ec119830f008a1d6c7069451015e3a3c6fa40618042051c18f83e9008a031c2838043020d0036237875d008a03540258d5300ba0fb41f78407001a3a3c1a38790808b008403d8e03019e011423f8e0b031637c40a480cf00f6380c022847f1c16062c06f8df0808b01ec701804b1aa601cc6fc80cf00c237c40c48dff00d639946fd80dd0d8244640224061819a0184703809b00f6380c03a80731bf20a4c0258d53045200840a5830f01ba1b0488c81fb040200142fe93ab1eae3814700829f1c19037606680611c0e01ec701804b1aa601d40398df9045202e409c40cd80c2381c03d8e0300d6012c6a9807500e637e41148ecd01ba37fc7328dfb01c217f48aa91190d8203342808778819b012c6a9807500e637e411480611c0e01ec701806b01ba37fc7328dfb01c217f48aa91190d8202e470080cf1be2060c0c58df31c16023c28184fd01a64eec06640e1819e0184703807b1c06012c6a9807500e637e406f8df10316382c27e8e0920f60dba06fc0611c0e026c03d8e0300e637e403a804b1aa614042848e091c1610442d584970ef6124206ec0cf00f6380c0c4818d01d1033e0308e07013601ec701806b00ea01cc6fc82930096354c1148ecd019e37ec06e8e01007a103405c91d50d82022c00591191c0a07ec23d8e65062637fa06ec0cf1bf602440308e07013601ec701806b00ea01cc6fc82930096354c766805d073a03748a9808b1c0a11ec73280d31bfe037c62b871a81bf01ec701808b1c0a11ec83d40dd819e37ec04880611c0e01ec701806b00ea03741fb8e6501a60fd462b8dfe81bb45cc04d807b1c06012c6a9807500e637e41148ecd08f6381404580df07f217f406e91e71bfd037e0258d5300ba01d4766809b00e637e4149807b1c0611ec702808b2352445411480d1019e37ec06f8dff02261a5c1c286f7061e0d141ac81fb1be6003c070815e8227139c03a80731bf20a4c766804b1aa6017404d807b1c0611ec702808b0dc21d3c3c6822900c2381c706866322c209a423f8e0b01a2033c6fd8ec30cb6382431984f927f5037e03a80731bf20a4c766804b1aa6017403d8e0308f6381423f8e0b08d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2100c2010a422cc2100c94b0a3625320ffd0cf22e225da0fdc0571b1107b625e8e6d1c8614ac2c48f7502a24fcc08585110a1a44241a0850b05e247a43ed41e98a1e042497f41d18a6235a20dcc325064e0abc09e41b3855e08720d8c4d70d2906b61749252835715944f941a985ce1f1a0d3c5970347130c37c419b839a1e5439c83030bd5066619988e883271f04350418f89fe05320c6c4bd085e204c271418983d24d42008c5d5004205647d281b100a20a0400840bb88fa02ea0c3c06b169d061648383331261060e02183f482ff0074016812c82fb03140ce416f82fa42920b2c0570611057e450897b023e23e20abc053061105566818143a2be3eea0a0c2af06fd04fe23a8436827703040d1413984a22dda091c10f2541046629083e11592434a089c6390e860d2a088c1332335041e02183f88207132c264907081f732dc2f840f9806227a413240e9885e190a073c02d003607c2070c64f240648ba06fcbc50bd5037633a81eb079a17ea067c3c909c502f605e871f0d022612066c35d0705030e1ae932a817b19f44ce40bb873e10fa05cc2b926c61d5433340b78ace32a205ac02f003e04aa059c56f1a1102c667b85791a1902be6888cf91a4d026e0178436811302245db89768113149492e40878cf20c9203ec3e10c0d01ee96b85cf0f5501e65ec840d1bc501de2ed85d50c4d01d62e48f8880e71bec9e6863e808301a4020407181fa421a037c4bd0cfa1d1c271851500c30ebc8d2405f89764ff2025c6490cc9011612893ee807b14ec26f40238066178c12e8021885e1912008c0a5018a03c485c8260801f2a942b48aee801b1154005c45b001303c405240078cee0c8a002c87b125e0db41b9891e800710a425c4001800a0c3c0048df90002000ca248dfb047a4ed2001c003000100160008003000213a40058dff001237e400280071be2012c6a9804501aa00840db8ebf1be63fbc01a803b1bee08d413d81ec801741cc000400998e60002002c04b1aa6194c000800520e637fa002c001017a012c6a9800b000a0fca001d4211bf9000602280010012000ca218e8e801300446fe804b1aa608a40048df880070004025800f1c0a37d435e8e03000e37c46a9800d1bf2000c360912322321c6c3ed84e70bfa50e43e1400f88da3832001cdf5001a37e40038df10096354c008804501fe37f400086bd1c060354037800f0006380483e91dd0bfa139c9ed90a30f85003600086bd1c06011406286cf0096354c0088dfd001a011406a80c527921b0436491790e6e008c6fd9139007a37fa011c00d00021af4701860d017d00260088dfd0002012c6a9800926a50046000944b00890036000830f001a37e4a2180071be201140258d531c0e3a3c07e8df50f7237f2006c30f0d7a380c05d80071be2011406a804b1aa600246fb94431c0e03f46fe93c90d82448c0a084e72135002602280c520aa197a002c045035e087c06180c10096354c010831b1cb608cc70080b31bf9000602280c30182012c6a98021000200146fc8009043e002c18d8233046237f46fb81af008202cc700400b843e001c6f8804501aa03140258d53042a086c8718df7045e37f407e80f90c1a381c6fa8e0300460042004c0071be20034073800d00c21b2439b86c10eba001c6f881831be600040028df9001600246fe804500423a3c02f831b00e2380c0398df700ea3afc6fd4075808a0354a12807c80e7011474780c5018603040258d53004206bc0208e01070e17f410b92811c1901c60228e8f000e37c40c58e0b030637cc0258d53016a0a1c818405f808a003403086c122f2001c6f881831be600040028df9001600246fe80c51bca37ec01e8df70472438a01ec1ab2275003600080051bf2002c0038df1008a03540258d5300ba439c001803b225637dc187805e8017008404480870b0e37ea002c0071be204440028df70352002c3609119062e07ea005c0051bee012c6a9803b0222011406a806e800b002c6fe81110002001c6f880450096354c006800502fa37d474780610d961df401e80791c0500f602280071be205f46fa8e8f0316382c0c18df30222030c060804b1aa60084143803d00e23804a12842280e301641ce90ca807b01140038df102fa37d4747818b1c16012c6a9840d082200f47004061808a001c6f8817d1bea3a3c0c58e0b01aa012c6a9910f00ee380439484111c0600f69228e08800b002c6fe8111000e37c402280d5018e012c6a9805d0f22454c8738beb0d8245cc00284e700ee07f41f085fd0e7900360038df1008a03540258d530112021c05b8dfb1be646c4882400b800e37c402280d50096354c07c8df502fa214a004c0071be2011407c8df502fa03f470380d5018e012c6a9805d0f22439c3608003007a01dc72e8e01080e139c7738e028003001c6f8804501aa031c0258d5300ba37fc0c480011bfa03f470380091bf20c640aa800d1bed00260038df10096354c02280011bfa03e46fa800b1bfe03548708df7007601843f0806f00120742030c04b1aa643846fb803b008a001c6f880fd1c0e062406a805d043e42249da81b91bf650ac8b78d568003002c0258d53000208bc11480611bee06bc6fc4001808a03540258d53000e37c46ff818900023b6c6fc40018016012c6a98001007637dc02fc1af008a031411c82148003) (ReplayFast.packedGroup 6 0x19362018fb68c73173c937427983ca189a035c4031e9901a632490c680cf19e42714025857209e200bc7fd002e019c8ac802480cf4dcc41440258fe61ff400b833b1051005e00b915900ce01a419382e110021a549ba8f4b0a62453c311861d103a2064405880709661a2c2e483bb0d6d005e3fb87eb0c46206434a87eb0c461874400806b00d2019c0128017104a3d2c298916307aa201c1dd91448c1f089c6ca46079ac219d437c45d1942249f22e1d0fb19a615a454e41c7838e2b0a2dcce351c4605cc0b58e1284e71cbc1394237846e0f9a2a4c54908fa4cf22d8c38f240116be15e82b9139116b683284e28b57485c91a44978cf6036e26584c9006500fe06d803f092d0eae1d58f808b47176c33d45958d4a16922c3c231239d161626c90948b07185c2ea929e8b03270c2bfc943067623f22bdc4a50cd915de29d89fe8aeb08141244571817e19022abc5b5094d152e1c58365071238a474345439a6234da297ce6303ee0c8a292c51b12fd108e265811a86af0d5c42d41938846064c51c4523983e34b2229c5730ade31b2195c32b05a1111e229909280cb019402484468a3315ac2b38a5286430c840d945118ad6257a286c8df11c6237446b8a0111a5142696884f98ad2159c53844eb8bc210d4323411f914a047c47e44e9897a132c0964497820a05c436c449581fa12b2117c51f12b502161178084892711648e38454892317247d64483885e12e2232c1830c21117e9fe86750dfd0a2e0b384648147120c22f80a31532117c05190d714f10a0e141828b0bf61e14322448388be028c1b084831415121e99180330bc63f0a242c01927ad120e22f833b0146291223dc383055219b223bc47721b111ce2c8841e88cf38ac41c445f88be0d840518f4b08cd11be47785691115119e233833b08d7266c2af88a688cf222c2af88f288cb19dc33a81450235118e77c892c88bf0d840518f4b08bd1186526855f1869117e82684578abe24e2229d3292329111604382af2449110e06493230885108e50a81938326108c5274443a1e6112a211c373142d035e06b8f2a883f38b40ce85be87fb156c4cd43678abe34a2051c35f06ce3dd41a085890146130c1b08a950a263ed442d83b487cb2604453811f11fd0d9e1b380a30733269c2b288a6871b159451d4367871a0d9c1cbc56511210e3649d836786c20cec47a833b06c2077e2b2888a83270dac1b38a2881470d7c0c98b750145064e2618f750b1214bc1c640a38146062686b8c94826b0fb41b58a2e81470d7c1b084c30d2a14b41ba852f025e0ff420f80a30c2a188c7da8825031204d42a6885b0cf617cc22a845b0142421a09ac56d1fbe130c8cd81350832064a0c4c35f063e130c9ae83e5031104d60d0835f07024e0c0028e1905060a2405082b110c1028e1af84c306c21a541ba83fd083e04d430e8fb50a5e3f7c2b68825072e104c8cd81df070210640d0852d025e064c05180051c31077e9ae835f03be0e62051c35f06c21a54296852f07fa0fb420f81350c3a0dd47da8421104a0a2c8c180a2832722844518c371151028e1af84c30826466c20c8fdf072e0c7c9ae824921aa0e942f280a326a20014196891d122e332448a41358a5e14b41ba8fdf063e130c0c9856d026a144c42d90a0883b219445f419387da10744d48927134a22fc1b5819313451076210841d07d91086477856111e9107e34a852f0a5a0dd4261861f0c4a18647da856d0826466c20c83ed083e23ec4808c3711f1107e20e89a9134230dc4d1441d86722192209c85b2186058a1fec52d09860d7c385842f10b6058c33d801b0baa0c247d282830c85064e15e864b03250fce96a86a087db4bcc51f43eba30642149dc845c86ef0ddc49e43a79286231c19c88fc83bf0d7c982831f085e4c8c1d380a303be0a321f4c5fb02b20eb21f2c67707310efe2618597071a48821dad031064d0e9e37b8e8906510e9611e8e8905190e6e9e08c1c87330c9c19292c703710e5e16382cd10c10a6e14d89a2872b26944a1819511490e4e2618135071b0d042864387817e4de21c2c3751f690de60b18f7486ef230419c88f686eb13fc1a0813486e326c41a8c35111ed0dbe58a8b1686d303dc1244351867624f208bc11702d10d1e344868f17b50d1695b8412868715ac547432f865e066218fc42b25390c7633f8e6e86370c840a0428185024322162c69105890c6625d93f2862b03c4229430380563a7216cc2f5265d0b26774882a858b19f47e8420184021462161d30d12350b062eb8a0e857f0bcc7f142b398ca31d42bc8c6e85571c6c8ee845885470154865429f80a60e7c22883d2832f11d40cb407980f22f6420484050802376203cc079053e103c2058de0853f41042088dd480f301e4821429d8a6216f210dc2af04350a6e9558940852f12f45b24295a56e417a149c3db03f24c7a148c64f04150a1e29d8746850b08440e0427d8c9e4a1c944427b8a62137a135c053201d098625f80b525b109762e4875884b31724300407980f2413a12ac4bd16c248e2129ce2d095616f2126c3d500a61162117c22f1a9219546a6422f8c96193c6a340859a9635443248d4e80bb021402e9142845316e479840e1856e0382112c42f1026132c0968057009e3e92110c5c92512085695791a6841f192c9028fba84171eec33240758c9e)) (q (ReplayFast.packedGroup 6 0x15a44f5477786de1dda21dc85108752d4e19a888d0aca24425a7cd6910e613742728b4d897e1df2598c99f0aca227a555c565155525e64bc8569113d2c8625f86f2808b33a46788b37008a2fca58bc02f087128ee51d856b16412c562b38894954b2a9461445258a4a263a572c55f192529b653685610ad22a7a536ccd50aca29f241ac55914cd201e5728835100d28a65148a7f0ace29b2514c5690ad6326a291ca290a452a8e551855f1a21259e44f856b12cd148e64e856b15010d561aa852295cf39cc70a8e251dd52b0e5618ae6952319fc54840b1816215cc7a84aef95a60cd44714ae7992e29ea572c83514f9286650c8cb095c7247419a8946957f2afc4824a3f840e43da50cc3351432159451f4adf95be2a142b38a7295bf15a42b58ca095a730342b492c8959f2b3c19a8ad1921615a44464acf8d224f8c565c56912692b2650b856917192b161f68335142b28545d8856514352b0e2b492de954b2a9458e4abf9282233c022891e954b2f7c0228c2294432f740228c14943328642b18a2091c7238c5d2856b1435238e2b4856714312376471856911b92a76573856b13c11b2e17386ca95231a043418bc094e30cd449f47718b121dc2537c55d0ac63432534cbb50ad2289252fca5f0ad6316a52ec919066a250a52cca5914de157454b4a598ad6157c6554a558b1a295252bccad0b8129561ab86a6915f22cc19a88ae94a315ac2af8ba6949b1bbc01e4a3f8ad62ea251dca910aba29a23c6c78d144615945e54a298ad2159c5374a158ad22d4a508ce7f1889283e19a893c8f1b0cd43c64a0b818a4a62500c6910cad27ee1db8cba93f32ecc2b48a2293e7149c4bc41af835e085a40fc5f7103d277e086812c93a7045419249d18d0229d24cec677037124be2cb8fb4924f1bbc26e41d98982076248dc91b25d51e160a892bf0f09079e4d2856112fd07660f381d90065246e96b856d278d238e571856b13a923762b389d290f7175c2ec877c90d319dc33a936d03712186052845c90bf1d2c2e04857a54623ba429c69110931124423c56b209921162af856b195121064ef856b15c91dd69d78774905305140dc4825867e221a410c8a1032a268240fc4d50cf5111e2eb8446903b128c24d80d290334304086477b8ef62622405c97b0a36262a403c56714d520068608c908ffb498c24947f7867623e23f9c031003e07c209ec08702791fb625d85128a47148c68547eba3d611f43ec47e1837e190a3eec723278a47aa3ecc4bd10251f56377867a8f9b031c2d047cb897a19ea3e4c37d01a5132e07384cc89931324265843902c6154a181c01f06051f1633a85dd0efa137a3e1c9d10abe2b6a3e0c52111751df6094877c8dbb0bc492086dd1d91055e22a815708b11ede18c87b68f734fc426f46db8a4e1b6a3dbc3d302b91eae4c9851b13051e4620c82d08f1b30e42b28a468f17484c16c4789821605a23c3cfd725e91e162c492f68efb049c019477b8a3625e23bcc5690ab62a423bbcc431aea31123bac10910650b6616c933a898b1314399475b821604b236ac6d30da91abe357875b14ad1dc625d87708ee714ac0ae47719c8614ac61e476f856615cc2be8c668e6f1cdc52941bd837a09923b6c37b0d491d9e9e080168ecb0ce447546c792621b1c47547638b3a1a8a3b0c47f03051966394830c8a931a9435185490cb11d7e25d87328ebb1c3c0f181d70dde137a3adc55d14a11d5e3ab8759912615944a847579126157c7ed894e8caf195c49846df84a21b7a3aac11b019e00ca1c2c3850ad6159462a438594b2158c52842cd8b2e0e12163c2c7059a034a3a7c17d0e9b4734354474b818e06723a4c09d0c8d1d1616e828c8e8723ac19689068e7b0df4352473998ee156463846ab83ee1aaa232c6750cf2119239bca5d0a3629522d6c0ef0155005e00b85ac892f005c24b40db802e036a2d5c0170b55174600b85d0890f005c24342a3802e0a8a221c01708851cd600b92e48207005c0814123802e048a34fc0170d3d1cce00b91808e63005c89b4729802e396a392c0172709112e00b844a8e3b005c5f04719802e2e6a378c0170de11c5600b8e40835b005c0d64709802e4c9a24cc01709311c1e00b93228e0b005c95c4703802e47a2380c01713f50c0e00b83028deb005c75a46d1802e1b42371c0170dc51bce00b907081a7005c0694033802e00ca377c01720c91bb63d487a08dd7090c33646e986f60482372c5e1242d1b861de89488dbb4ebc19246db8ab6159c62946d98b1a4e6466385528daf10bc07486bd037d0e161c283be8dab317c2b28a528d9f1b3c4a546d38ad2158452c46cf8ad2224a365c251022514663658519189d1b2e2b4856714a11b2617481828d8f0ce445a46c18cee0bb4352906f0c81099e13386bd855a1a9235cc49f25ce171421280ed201e124c00f90988d6b176c9b0427384e63bf2358c6ef25b509ce139879c8a930ab40df85492795196632186590c8115262a486a28d5f15ac2af8c5280470f041e480228d4302b47c8805102b10d6607483590e151a26217802127aa154a011c01707a61c2c0b08022813b005c04e465f877a301a32dc01703ae4ae42f084968cb317849c945bf8b1a16fa126c24d217104161e084dc81cb0414072817b02d60e3c87f465792b60cd4483465381fa47b2328d32d0291) (q (ReplayFast.packedGroup 6 0x1884030411f823e25fa1d9c71f076629124cfcb3b00d2339a497cb1d184a308409c8bde923f123c0254061923e2d9419a86830232283c4f984ef00c21dca277c56512750ece49783b3244106a620c83488233046448b8b87023306a450892ef004a2a4434987d70f4a1afc08c83110c42287450f8a5d0b9a245208cd2ef004a2a4434987cf0f061f5c3d287d10f2a284408c86910a72267c500890b1f822efc5e884b30ace13bc5d5856d25ce2f124cfca911402267c9fa890a943f2e845868069174528765e18bc100d22c42508c3350351257e2b48b1483532aa408c86930fa22aa4977802503522e3448fc56913e506a653885cf126a24dc25981a9123d1fe652893be8e9f4b8c445411992be2a4434987d70f4a1a4432b89f302321fe43a78b9717322e3c2e6856b0aca29745c5855f17262e4424f84bd0b16283639a866c8e9f27cc9778a91121a245c48a856b0b9a0f842e7890914ba180432a8b530abe247424f835d121e4a542c6874e86230d849774119a5de1a4432b8a910d261f3c3c187d70f4a0cd45388941126e173c1f081190c0a19541888317128e1aec27a84b50ada24e435491eb05a205346f2871b06c23b144678251123f0d7448f49f38d224f8a43dc6ff10ea21ec5194835906a29924e8ca27143a173451249b39a8a0ae45a0499f97aa2f445e985cd177d266644f92b31279111e2e984468b07188c2c143478d020d1a13ec68504f9134623e84d08b0b127c22e43a1874216122c3c03b0b0d25ae25f92d880f7195403d480b901626e231cc2a11de51736345863887630ec42e685e892bf00949774925809e2a22413c9350a4e24c23f5c9210a36248a3e2c96b0ad6228a3d6c04f00920e9412443f18cee0fc4384434b86962fba3cbc7d9087204cc3f5402586c200923c3c67914aa4e623bbc3bb0772257a012c61700491b2633d914d09b24d922eec679098212fc382830c8a4b148449b44658976390c18c81270e650aee08a8b09032615ac5104115949e15ac60c40258c361194174820d064e009415d814905b200b40138109022a171c38781c30bba079c292878719fa26ba2eec6910f8a145429d87870d261f443ca86c9135d0aee2ee81e70e3e0aea2eec2e9041a0c9c17b85dd028a209c50f4045808a2ee2232c02514b9053e4cc85591349033634f87d4807303240664025829e009401c43f187e2184201cc46505d20834191832706ca0aec32893af029219d42e385dd06ba04240de83830e1e1ddc06881c30e7649ac3ef87d10ada1e542a8815b0bd600e42a08d1685770d74174820d06464684995838305760324389446586ba0ba41068323064e468499583830192034415d81c30e26194423285c706161ddc4d98993281217aa3bbc6910a2a137c100471385d208341938145254a1c1215dc70f21f209220aaccd70aca29fa0a7c14f004a0d7434886570576087c571815506df2e1c48b42bb8a42264c491890d11ae26244c682e706e6094432585cb0225061e69d856119d9055639d87d10f5219f4935864b1d260dbc58492a705763c9415c82510e25053e0aa86910cae00940c3835d0f2e249439d87d10f2a053c48989171f82242a0a7c9250e761f443a087770f5a3d0c2ad928b1eea053c8bf833517c51dde39d87cf20d219f419a8776924b284448e86830d261f443d6833518951eb63a087951f822a923cbc52711a227cc5ab890b1242260c128868306e6192c3d641878a5612ec721831909ba049c0f481ed030e1fa42af880e830f061c3994155804a05541ae869117ae285434186930f9e41a453c853d145e0e4c2b68b6106e643420aac35d02aa39b45d34155804a1a4432b81550f2d1ee668a85590abe2a9a3cbc4bb174e1e5c3dc87d10f2a1b2450c8fc3063e2eda3dcc6930e761a0c5a98b9c8f2f0dbc508926b14811c0e85880bb0a251b262e385dd0bbe17a43be8a0c82ab12ec28a93110a522e5438b87b9122223644d1899f13520ebc09381e90c963e7c0aa87970d3e0fc40c3854104a21f2c3808924877f14842938fdb14ea157c66040258e060efc4e88e3f0d920ba4106832306fa0c9c3ab869126764ebc0168027003600bc08481150e1e4e640e1843f004a14e4184824500f2126490e402589be005c28a83af07a6126422c8095004a1a0405e855f1131009634980fb0fa22f64396802511b527461df8703041a0ba419387570d224cec3288b9b0a7600b401381090b8e1f1438781c30b8617ac3cc87d704ea1a4c2b2856113a10efe38f870305d20834191837b0d222e9429e83be974b0ba4952820d064e051450f8e6d04ea2aae2ac880e943f1c145d2470386ba1c0a50dca1b0ad2156c50f4a1b975e157c50d4a4b8cf24b645d84a41955634aa381cba90e063f6c520890f0abe2232511ca230abe2f22520cba90e063f6c3ab8bcb14961a0c34987d1066a2f642e589390abe290451584b50351292e19a8a4b0abe30ca5ecca470abe30c25e5c521121a0cd449b47038d2214ec3818ac4978b2ecc2b08bca8e072e9c73684bd0e8e35a4a0787b9024e1c0c1cf8708877f0efc53c4bb794322ec6176877d019e1c225d4c71f16ea2e9e5a98a44974b12ec7e18fe3061a17743be4b9b8a5209d25c3c33512812a9619a8aa496ef0dac9354b65866a24d25b0c983161f15a445449eb983615a45204851961e) (ReplayFast.packedGroup 6 0x33cc2b48abc8a472b0c291880727162b7a586d1e3161715a42ad889a85231a141484645a80216aa216c42d0c89044e128865502252c265e68550868f0d1c4e1456f8b863c940aa40b1816234842b78d0495f702c469a45b3891e16ca4fdc9fb19b91ede2958773229a1eda57bcf1514f52b9e5de809c95cb03c422d4ad78c1a092255fcabf046208ac7b64acfa212144a564cd5504562b9a55fcd9d044636b2208c4111ccd2aa64d783bb12fd2a9e57d855f13c92a963048b0a94ab016452a4a67954a299c201840d20492a9680d8dc7080e405a53dc5db0989000670e8d550806386c0008a7b02da39e2262d27b098a00ca550c7db0df52a7e825863e9527359c75384031d592a1e20684071fed29fe6b28d6a94f73a2c2018e8c94e7176c7e14a718a4e22e2468c8d111c129be6e09011080e401a535c5d310d112366468c59091a31f2471c1dd0bf2238a534c0c7092525264ac8949091a2542533cdc907fe3732208c411080e397a244c489134a122c4b246478e36191a4d5c71b0df5248e55b855f1a45114e22989ab045a248a532c31711af35c446b8a64935726ac6de4a659aee35ca50bc0c9035d147e2b28892845f147c117492388a6285a3e0c7c111911b6e49186da89131224247896c8ddb0f045de877c8a3f147c3764a63879e27a41ea474989561cc4065874894c3416465f8cef260234f252ed3ed26f218b252dc88710df15a445c486d8c82190c049809c90d7015c4ef48599b3e3e6c2038f94909b015c1ea482f90de21ac42c884d105e054c43648db8bf229521eec51507ba3d7c46d422794b6089c1158dc094b736bc1198fa89487290c6d7431394b60c5c1898ed494b7372c7d8476f9f42100c7d1464d8c9a1dba52ad2cd07a9294e55b856919d52946017801f0259293e44688a91a062292521cfb908063efa520c3f500f116560688594946308cc118822b1ed1285e6cd8da30c6a364a4e8cd991b3a0ffc6cb476f93a236b2229c23104563dbc7b386351ed50ace3b782b308a631fa4e8cda707fe36a24d5cdc50c6a36c2326c64d081a101c7d9464d8c9a3ef2494cdb907fe36ea491cc851461236e6d98ddd0c6a375a46bc40d08063b8a1a3c991138e0d1c105c64b04151bb64d3851d132102ce63d856514b502be05980ae8d9737a435142e785ce264c2e7890d06e6248a173c4b302721bb434782e68b9f262c46b890d1246173c32486ca8ddb3f043c985690f3e274209cca1711b626ac09c892885cf172c1dd86b70ad20b9c44741398dda04e2518cc83191d28ae1288b38815f340469f857d015d02ce67c80b3015d1b361f086cc944f33849c58cec931b26344ab851d134507ee02b81fb005e04b236dcc811915146e28d85270a2a159c36d878518a1287e37887071f8520364068521100521163578a1f145621145188a27160a157c5394a319946157c5314a2fa7ce10fc84c874b25d1076e0ed8a32945b29bc6548559196528ae2ae856b15362a1c5828a92908b211453543438ac615741a14a27995e314c5828ca883b721d41e38f711512014400b81db014a031c078843f217528965728a6094472a142af8cd093eb4b9c8a593e683db07b43b949f193e215ac2ae89f493e327c42af8b28944328842b5855d146128865f3855f1459287e34080bd0abe15745314917922e30442af8a3c93ab27642ad89d4943b293c2b48c288d631e543d486b11f751de63bc8ccb0abe29ea50bc9af0b9a26aa034c4bd00d20e7c2aa4a118abe15745334a01953e157c68649db93b6157c57b46678712199a4fcd17d014a12842e24963856a09ca033c067061905560aa85610ad22a8232fc3b90cbd245e2b5855d1485242637e917d0b09241e17782ed0bf60f0c1e5803291c707ac00b48739cda21ca39bc69114ea148439b481994ea29f41f08a528fa70ebc391436f8182032416d42c38ad228aa08cc5cb0d6d01a625e933123d501861b7806100d204644858527120d046603480610a2a0b0c08c805f121215ac44642c380d2241434889130232223497782c3004a24545a987730e3e0ebc48e87d30abe10640a8890e823301a4990806080d30cd4034882700c101a619a811911224bbc03481e510f615ac49943318d5e14844b0855d1309046619a811886230c442b5855f12c50c4644d855d11290466188893d023220643b9871f075e251c7dd879306621cfc474835d157d046608c806090a315942b48976903301842928930823324ec294893080c3018408c930d1209046603081188ff3174c7e1477192fe1a0e2b488a48767273c2b48ad685770f1438441198d220b0c034c33711650186030891700c204641d98a1110321dc4977802503ca1fe415d87d70d061afc03447f991c621ec564477180c2206450883b302324bbc012877105761f443eb87950d7e1fe4034ca6910a201a47ee8a268ee30464030877107652066310881891c7285c2b58b8a9033018450883b302324bbc01282bb0fa21e543fc88e313f2286c1ae8fbb0b120de41d792e90036403c2c24771942e157c564877117211fe63b983af1f7607b451146838a561dcc02f81ed0ff10ece0308b531726159450b42bba1a62452030c061170d045640c812c80c32b3c19a81191402018497781e5062221ec34186930fa21d04012894307660454935835d0575284605181189403)))) (q (q (ReplayFast.packedGroup 6 0x7fc1d785c314f205540c38c1d08323e620ffc3811096189c34a81a10a6a29e41f681871fbe267c24a892e832b018430e800e832705b45de8037061a292c33b8b610c7d029e217842900b6027c0538a6701a64d2456b4123a56a116a01bc193006e048c1ae83610a6a1a5405c4193806e048c0b6835d0a6a07fc550403782460ea40b6835d07020d8410f8129024e3b9415582db000a1d640ca92e109b600dc3ec8a13080e2ebc4c68d310a3a173c4c7403783421e242cf819324be0c5401b41958702191c741934f026647ac0ca42dba24a496c8468b3708b2031c93183c109b204cc0ad42ab83422ef41c0809d16820014155912524b642341238b3708b2498c26d842f05f2497c5d842ab83420924689934905b6102c93180fd0556136c6b082f903262542091c3a9060e05b41b0835d15062b8c311816514a205fc09185e50cf6277c261892482472cdc528935b02fe089409187cc966f449492d845c8f9b1f345674123977a19d40918b29009e03149c64ae3950626bc0b68a8306ba0d841d48ae302b20f2c59b4b61885e29e25a0c0bf10d92cde2ea8381034214f45eb817f025a2ca41c3810926922e52571c3a90c4d2a0e1d4816d10f6435c31343a982da0d7430e83a9150626bc28b85331543212c1c0822517152a0e1ae838106c214ec117800517161f6421780b887530d7430e83070702062442583a9135f018400743a98bb619ec26187890a7a0ea2205cd1305b603f422e43a983422f5c4ef804f172d06261838a73075105b61b0835d02da188c2058189061a19e41778c9509c63e4421e8c1d172106260c48c948c8f299c1fd83f901a2031c0188b8683131d640b681890d29064e2cf925f150506260c981890816129c1ae8381135e00c43cb8646935f135c0c98189060e05b430e840b0c46129c1ae83810cf64b2c3ec86478b3e2d820c9c35d0325102e1b0835d0312102c18686790cee0bb41778b2901a2058c5848a9f09c63252205c6471929101695e840b2036101480b440b8802102c8124647860e0d741b0816d0c4618740c4819307020e1409484a70c8e00c42f1924307f2299c11f908d038203140639263037e04cc8f584368c8f049c09488712802191c594877d018a034421a908d153e299a438c09d0fbb02444364189831205b221ec43d273e1f72294c61702b20e1c5e98b29009a12369a482488327064c6588b550aca21c20b6c35d06c2129c0b6830d0cf2195c0028c950702138c7c881a109123a7c79c8e5302eb05d40b988a682eb05d44f9416d82da2e8a1d4c061060e0d841ae8fc30252049c300869e82db0c1c0b683a90baa1b240ac43a9992a0d7429d89ff172505b659b816d0c4e17540ac805707a20e7c31f41b78fb61f841d4863e82db2cdc58984a706ba0e041b08129034202b431381591d760f1426d877d036e04cc2468f391ca605b4785448d891a41644e141b78c4e2a840ac85d5015a06842538381036e091c11f8133135e195c2448529204a3ebc81c85ff134106de2538381036e2a7c1c9856d15c6195c2449025081237320dbc0d1018e190416d81b704912cde1838a7319292c4e1ae800494cb159c4c040438086427493248839e923d4c2018d8e86ab3f547c3826f1c9902c61898e39162502be05780b127160d52300c09107022204427885d110a220c5c48dde880f40ac81c84071ba5150e2e486011af617aa0c3c9b30ac2150c6988b41030d28ae6758a2b17e926ce53292832509044e6748ce319e22fcc59b85cb022518d681090171faa40647f58fab0c6a17fc4d98c46970307940ac442d8bc203e607c842c96fb178431f4afb848a299a07dcb7d01f52996678927119d9286e19a8a1a816302c457d464d94ca1932541cdd12052101c81b4a279b8e3934769918c933f374c810840d207124be79f838f1fe90d3e5ea8bd919bd01165138efd0f261e5439f87a70f7a0114497834f133d289e5138ce89097064c2b4884a87fb0ff4667855f1505212e425930b06d60db45c04bd9876e0eec65e4bd587720eec64f4bd382b21c5431f443192d605bc60e843124a9119e09d846697a326fc49689c311c2377c4e34a4f8aa238642b68a4f11452f3657183989797158444b4ae38fbe2b8a3e6c5a10f9a03445c34bc98cea50043774bc5813a19ea5dbc3551a3615646964bb1a62624ea01bcf0f1e7a374476b80371cad26be9548f8b1caa3ec47f88f1b22b905b60b693e2902f39b440b49899c324f8a09cc989027226ba5d7d0351b9e101c8134bab80c24bb2555c5a50b81205e55588169753023404780051c321fa24ffc9ff0fb12e962b28ca4974701846874ba1a1ae343a0cad25f1ba2407c20190288173001403089bf11c2229c4e189c7134e2514325819501712e76062821c96c3497c5b04b998c4a14f25abc2eb0e1203e45ab47e187ee1f6c06887e0972f3c6c9f14a0f9362283c48940738e2a01ca5cad2a9062624125b0c489206d05be0178b14806f00dc0b68b6102dd2e4e1c0822f0a7600145c54b91800a0e040d081691c3222742b18894971f0e04000819314cd2e366e78403204d2e2e2cf925f20752e1e16d931696cb3cb479f86631e712d862ac889a8c8f0fec7898646886b10d43ec4b578cee10b43844b53863e39c40194b418c9e34ba594c25f0c812c5621a8c1c957333bc2b48ab89623) (ReplayFast.packedGroup 6 0xc34033867905c219dc176884b0d2a2ca428a80c5269206740c880a7224a423470c803503a616d42a888a5113e093c0728f34849f0eec0ea8a8514ee15f453a41d390960e04062819d1c3217042b681d316ca039444f81d587760752072ce9b1e0e03947f541d594fa2a1440c822083a72acc5568a810ce62a32053c5710491016e01b803b1e9601141ae838106c248cc425805b014e496c0c4d14100921704096908d021e204c65640a7a4b61f6c02491251e96188c22e824713be18f402e850d15a60ae4724405b80b6190c73181bf054a092202dc3811e96212c323847500b619d434a85b5026601de2a88b0c80bb237c554835480b7190402d8e63095603f4124405b8c82398c246403b808a00dc1ae838106c2016c03b8061014e02145c4862700760c3433c82ed05de06f47ec805d0312449402682470e121c5442183c3183a27c20c4c08507b6062202ec3cd057500ee31380851f1e0d841ae82fb043e015c1d4803b224a017492d845926cd01768a0805714260e7c2e285c107a210942c485388077189c2f380851ba600ec1ed9033073a0c5483e8e59205611a42048a53207a16d42dd903f1e7e06042c3805d0d860a3c386826303a607541278fd8873b101c1ce83f714d20f421edc7db1426101a1d4c057060e049c26c86f10cf501de1b0835d0752175403b830d05da0bbc29440778752175403b886a875301143134077808a01dc313940101770f341e28709061a136433d405b808a0d741c080bb00b601840428b892042189c2fd86770bae0c341d4902b26b614221d4c40307fe374c92d9038817701141ae836100ce04a4093805b014e189c37885fa80b701145c08626808b187432b835d0c3a01141b0805b268201845c4838117a102c61cf8a130176217c21f40a780c2180202dc0370c3a0d74022806117120e0430b80a700b602c41d483cf06ba213418f83fc81630e7c42683d5061a006c0268679142602c438d853904022eba058c379028e1c0a02dc61d014e0d74022806100b602c41d4c30d0cf20bbc0c4cc1d07f902c630e80a706ba01140308b89070218741b0835d02fe09945e8405b80b60d741b080370c3a011403080a7224a062418683a901ee11d433c81bd05de0e04846801f087e0f6c29c82010296091c11f80b087b706447ba43a980c21174284418986c2016c89280a7006e01148a0925b00db11742e08a5119e9016e04980370c3a029c1ae804500c22e241c0806d061a0bbc0c4844f00b61c24103842b07f90d1e1ba83fc8313299c85883790e3501b605380370c3a0d74022806117120e041b0806d0311081e030850880db11d424080611712294421f806d032b04cc7ba418994ce4afc56b8d1308b9029e02280370c3a0d740ca820706ba0184053830d0cf20bbc60e92ed1056292a053c35d00c22e241b0818902521f6426d8bab13f2029c22c42078c2e024c509839f068e136c10391410b890d1e049830d149610f2103c4db0efa171410387110491065602280370c3a0654033877306ba01845c487d9014e018422a92ec832b00dc3b9861d06ba01140308b8906c20e04049871b032a0d1c1a5c5dd09c50d1e0308b89070204a459b908d24922f420cac77314ce029e240806d868e26fa022c35d0c3a185c022806d060a075c78a81e314f6029c25c842f07fa286c99b4117881e10046e440a790960f3c32b8381030e0652036c617008a0d7430e85db1e2a0d8428e830d05c20bb431f83a916ae10bc08b85db0d6a212c2ed838100da0a7c0268249269242044c4406d8cae212c21785db1e2a0e04053806d224a117424085db0c821844125825f07b605f470c8e33082e1da43a0834a87530d741b085db0a3a0c3431f8617008a00dc30e821f079e195c2ed8f150c660e040c3884b032a1ad417782ed0bfa3eac1f8801f0752097c0688379086d0ea67c38fd5075250142d68fea8a3b185c022835d0bb60d8428e80f9109a176c2e786b59cc619022e7cb37091b123404c451d808a1874577850887530d543d78fd485f30ee41dd8a24832b14e4100901c830f1ddc561413b82fa2aaa022c045006e390c1ae85db06c218fc38d86b4808b0c2c094835d06c20114103861d031202e62ed8b3e8133102c59b8248808b176c3208e6304be4d1c062931a806f0d741c08361006e070c18581d703ca078c182813b177a065405c861d0132212c2e1804514f2061c18f83d5204101164258a150daa29b434683bb008902664b586ef013102e61b0819506ba02e2155c0611531065609d8037060a078c0f2836106ba065415583090daa212c0db838115f60b6e0048fa514f10aae1ae8361006e075c09d819503c607941c08bc9000a189c86b81ff0b3e07940d081c304861ee452280af262507fe21786f9269e1ff20cac5db0c7e10bc53c8bbd060a078c0eb87d4827732541ae8361006e07940ca830b03ae078c18281ff027645341e9413ba5ba129c2718723002e12fc26084bb02d2032c09d882f247609145c741ff80c218746874195806e07940f181d7061605b464a81939792138a0b6c3d327821c545be403782da2ef401b830d0cee241c0c98037061a05b45de8a4b0cf20d741b081bd05de0bb41c08195224a091c11f82b103fe01345a98a7883ff117422d80f70e61065601b830d02da2ef45258193032a0d7433c82ef0daa)) (q (ReplayFast.packedGroup 6 0x51e2ad8a9a8273136c02e40ed8162124c22c80ed14ad04967678d6f08063b4208bc3671579044e255804481f729841a7904681e710f41cd40bf88223572039c49f08ba2eec249405393fa157c59e403fa6be0d2a00fc01f0c4a03cc00f862100e600fc1b08053093e02fc892804d106d02fe00f862100e6014c24f8f2706c2044c079803f017e05f43a5826b08b20e7c1ea801d03c6087439a8248817f127c79386fd25d214e42c78a0c80a70d74079801f017e1884002803f070206845cc8bd71d423cec9f1817302d63954786805310b60c22079c01f0c4a00fc00f80bf00e60f244b580f31e4e127c38486eb061903ce1ae8113003e02fc310803f075e01cc1e4896b102e177438484df061a14540e18005141e2f342b680f30a9e1be420c806102b903ce07d8a9880e700fc05f801f06ba0e041b086250c42121492193c1079e00142ee80730cb2137c7c8867701e616dc3a5816323d62a7c5d540f3a7c6064470c4073803e189405f803f0c420f3c24285dd09be14ec28a835d022600149e0924317462f342b680f3061a078c03940f38cee18fc3ed81470fd900fe00f86210c4a00fa03bc94b0dc2254a01fc0f30226007c1ae838106c2195c08b8005007e01dc24f93e70fb6101203bc005022e01dc8928381048a091c0ba901d1c9a3e1c7f5827111a101de32b8005070201dc3ed847707ee2df4103403f86ba0d8408980f3000a007c05f811707020bec0929125048a091c2c2830d02ea0bbc74d8e4d1f0e3fac0b18271007e3c1a092c657000a0e04092849f27ce1f6c53341258cae00141c081751d36061c09c8e4d27c616ec2db817114ce3c1c3ed8124830f16b48c5866c82eb061c32b41399c9a3a6c0ba8f34822f195c1c081a1173200145eb901d1e7626649f183bb0aca25da079c0bf06ba0e0401d834b00c2023c04680c1171220e40ce8e18817f007c31280f3003e188402e801f01e6188405f830709b6045c0149243093e17140be874b0dea19b208bc12700ae45341e98f27006502fe079805d01e6015c00f80bf24224234169866c817f03cc26d835d0cae044c1c08005017e4b841178b93175e27fc22687d8817f0d741b0811301e6049c185801f022e490c09c866b089a09243ec80bf03761904155413989b2136c0a3850f0fb629a483d4117902e049c02b877d0e2a0f045be8ba281e7007c3128139022e03cc024914124b61d6c2e2853902b73dd458640f386ba007c32b8139022e05fc52881130702212c079853907f201da079c35d0616188432b836102b60184132818914ce4d6c33685ad01e5062624f84a5015603ca0adc7e100ee299c33585b5049202fc3208675159d04e608b801f02260d741b08a5107022e6431280050cae26bc3f0807724b6101208bc117022648cc1ae801f0616188432b812907020d840ad8061171204e40c489091ad24bb20c4c773014e135c53381bd093e0024079415b822e04a4093830702b6450492d908d0b8a030426b8bc482b7044c08b923306ba195c0948127060e0e041b0800502b6137403b84bf0fc1056e26b88710cf5045e1ae801f0c4a045c0308361171204a4089815b0cda00245d1845b083205764df89b91992271a0adc66b1a2611745d1413b8a2a05741174117803e045c09cd25b048e19b208bc35d003e189418586570252049c089838106c2205c04e8b1310da18fc73187db049219ac53341138c36007a079c8e1136225bc1dc8354808b06742e2403b80ce138c0eb81e3179100de0948926803f00dc00f803b008a1a52036c53103f5011629886ce8077195c00fc35d003e07940f1803b008a0f3c1ea831f161901161ae8045003e079401d80370c4e3d2c425838100da091403b80e588ee0fea036c045003e079401b86271e9601b4053ce111d06217c1fd406d86ba011400f81e500da00dc01d884b060a078c0eb830b07022bec2da85bb17522c3406d84972596153a03bc0e5022e2e32036c35d0702007c1b08045036e07940f1830500760c2442581e315f600240f281c3161a3e94291403b803e079402280372466189a00fc35d06c2011401d8623006e3d2c036830d0cf209ec425801f0cee0bb41e7869500ee0e041d7805b082600d43c99069161a15542a8829f0b6e293a03bc63f16521134214842f027501b601b803b003e188c919805d94a2213202dc139135900d67dd8ef51369007e01b803b1e96188c022835d07020d8401a806d061a019c33c82ef10961a540de8077224a08fc123805d01e6423c2dd819f02c61d2c00f845d0aa20fec0ad863505f227ec5c283b700b50176892830d05de019c4258381022603dc2da80a700ba016c17389ac814f0c34033884b05c219e41c080a703223a0c1588e190aa21cc412786348227212c1c0845d0b8215b470881631c32229444f8e1903aa0d5428640a78d06044a03bc06d061a00dc01d8f4b0d2a0d741b080450c46019c4258035070219e432385b5082601da036c035006e00ec7a5835d06c248cc053912524b645040368188814f0d741b08045007600dc7a5923310960e0432380a70b761a52072d0171b8e102480e40a786c20d741c08045006e00ec3119233109600d410f817f14a209942f289df0266013c02e897900b60eec1aa8a2680b7235449089831bbe25f201ac03700763d2c311804506ba0e041b082fb00b6) (q (ReplayFast.packedGroup 6 0x2c8c40587eb18d21eac3bd85bd06d61954128856d21e102de05b82c5000e01240e18691040228a47928ac2827f00043f440b787ae1d5c34880b7077e145a05bc007009204fc05b40bda676430416c40b78386325405b86810cfe02f42ad8cc4816f091c3bc40498612062438782e9000e1a4402483c9040a08240888a510bca4ccc05b851517ae107c1c18505064902de5f79337028e0dac0a38a2924ee02da088d34b25960442024c025079e001c18481890e1e1a4464a841714a2080429c83f90a32104c20c881309d20f2400c8049041201e4252849d01a5105e20b8c5d0a32149c2af8736882f0b14514884516661a4a209ca29100e1b9c56f430986120f5e5ba8b0c86130624174870f000e05fc08a8a510036179433d84cd027f3f6c64a40a98bca49fa003c35d027e02a40c48007032708e41654007800e04fc0f181d7015206240c983d7024e0c221ebc3f101f10c2609f81d703c6064c5e48025000e1a4426f853b093e1baa0c9c0a9000e04fc0c9818885b74cac05241938d2200940f182e9061214e40c9849f217227d20c9c2db0dd5001e09f81d703c6064c0c480a9027e105c165835d000d0b2e0f181d705d2191419383230bc2051401c8704800f04fc18580a9027e105c0e181890d22090c10082cb105a091434881d70a7208040f183d706aa036c209864105d2001c1938365068215442b687df15bd104e96e8ea520de05f419492a906821dd45238ea90cbe28f20c9c30b03260f4c9e08412882f08e409f43d79f260f5c209c72516f90b2e56f873b0fa21e543bc8db5016d04fe054802503120ba4387813f059610440948127054a1f74243441186ba1c3c0bf83c9037e08243218315080b128c3984225844a49fa09fc1890e1e0ba401282cb027e04a40938fc31062027209fc18905960ba41ae870f015200940bf8a51037e0f242028643027e0c52202c20907060c941a08f7519290b2e0c4835d0e1e0ba41658129024e4cec731886c83831c3c0938129013a0ba41ae84bd02de1df410281c104b7096c202440f86d6245a202c38306450f6e16286910d261f3c8348bf9184e245c1b58b1a85970624174835d0e1e02a40bf81bf0596006c99d82090c820f661c183da862b08f433642cb83121c3c174812d02120d740bf81bf0152190498192c7064d07a601583d526bd03e604e80f9006506fe731906f268e0c5419440a9804a0624174873d1de21a8c05481d703c61bac17c86e3103a4f041858017192902a60128ef103120d74174870f015206de0948127051d02a63518ef10e7a1a440bf825f0c8611f406987350af619b45eb8b99103a02a471c88d50ace234a0c4c35d00c2009400f81890dd6078c0eb8ef1037e06dc377830b0d4a138c9e590750c8506de0128061031206fc00f86eb03c63bc434882cb13d2127c20484a30012068438283d50cae06dc8418b99098e07a40b3800113e50b2e0df8549003d06fe18581be84831bac752906f018a4a6435441bf803e1b5c7ed8b750d821bac0f18ef10d460d540a684230a9a190c50581be8313009400f80611de20d74360830d031204a4093886d013a398c31f824105960f641698d130cd6117426d8045174d0b2e73183d905964d1c018840487b319b492d824884833bc40948127013a18fc436835d086a10cc3be825b0e6a034c1b4866c8313018412086a5031205041bf83d900ba2cda120c0610d2204dc2a4853900ba242453c41379dca29440bf8ef1043e3f6c36b86a30a2e068429b94070b32090439a866d0cae12a45ce81368813127c24d8762880f3f6c2994405a7261d32200c02b07ff17947e143f1807250041edc149260506460f181910cf620343774191a182064201bc127025200cc8a68036832308e499d402583220ba4393820d064e00942ed867b05b2141c30843c985d20c8c387835d23420cd21d4c31f0bca4d2a1cec37d230d0e6e282841e8703043c9ac436797de4cdc0a3836b0a450d560eb80db162a1c121a7c47314f10cd61938315a116092217cc09d0066402c31f42ef8cf6138c1d185e485cf0a2c64842e18e4612f41e993c108610b0e15285e5006619ec26c935e8577177400b867b21821962158c4bd0f960aac9658812855739b43e5872321821ca2152c3c12016003214fc2cd0f961f6499d82052595081e2f587990fae081c349428f813a19ec17b82050ddd05d67368174848f1a4c79287d10f2a36d468e855b19c102de666855b016d081e33f86811315067e217863f0cea1c2c1a0819f260507fe3b887cf20d21f5c35f82070ad2091c0ff42718b8e18fa025d0dd009509ae2e48602849f19fc792424796ee4c1c6af880702ba2ac20ffc1ff048e28e451a864f218d051e5118569028d081e4d990c7040e2c62123c2c317bd081e59a9307167507fe4f68569163107ee06d81fe83ab19940e9c4810d61067e9e580e88323007c0c889f31fb6157c49c8335121d06465628ba700c20d7400f8e6d1432069c21784b915221f6401f874714960ebc28a830d038618fc34985c70fa21e542f6878c807b12f40b78e6d0bb61f2c176877d007906265ba8548826f0f3c92d8a43141e19ac3bb81711ffa376c09b8ede830f23642b2888882eb02743e541719b163cc47b18f291e9e3d1c76384030c7101ae6c18f41081a01aa0b5cce50ad22ad20aec56d0c0d) (ReplayFast.packedGroup 6 0x4de174870f01ff075c17740bb83ca175c2ec877d0e1d011e05d8c950176011c0038ba081771c7c02340ab800e1422034c79720161f62033c2e90155011e023813700ce01a434a8fdb0a6a1e5c3ec8307201501a60038d0f00ce011c09b81890b7e14e42c6813323d5019e023813700ce188c34a8fdb0a6a1c8c9e2806880cf001c6878047026e1e1c0c4830d0b7e079405d8538808f04dc19081a100ce0d8417481bf280e0cc431186250d2a1b2c05e84a7047e08f43ab853509b601ac07f8489008e2912120c88110722174427887702a621f20dfc06705d204dc055c70f03ca0c72033c32114f2019c19081a1025202ac31286950d96129c3ab84db048242340358489148a0d84023c38f07163fec0238a668157001c687406786420c4c1b0832103420cc431186250d9605343ab84a702ce0904055806703ae08e412281bf27821214182872880cf18941b0830d05da06cc03391c30492011c3524331800e4bb2190c321161902a652880a88643001c91992ec863b08e405e4137826e0d8436043139eaa0c4a120c0c70ec506fe000864d111904de188831d06620904185831d06220c8412086271fb614dc28b8ef102fe0d84a0380070d4604dc2cc81bf0e6a38e459685671671090618e831104820cc634a8fdb0a690906188831d061a0d8496e81d7000e0cc47ed84070d46090432181a10a2e0d6c41988a686630c74313832183ca2e049b3830c863b0c4418e8127025205d218ec31d062212f40b7830d0e46078c1e9431d8622001c31181e50c4226ac5c0830d09b63f6c0d089c3045e129c4ad9059209e3d744c8894507c22082189c00716b10c461b0854882370c340f181d70bba046c17c43099dda500c41c885d1c1e2152170c18f0d4506ce0d986a4831316343a584c90db2153c58b8162824316dc35140bb8e46163421e82d081130dfc352404982421644362400786c2001a005c4891291001e0038617000e0794348800b05d21c3c1ae8049011221ec05d81890c4217ec9af86750bae0ac440983c9084e08249d08383064a0d0408485510de2013c1ec91ab08ba3dd49488bd725520fb205dc00703ca022443d804900160ba41ae870f073a14bc0c486210bf632d420586a50cea175c19a935b047e0c841588fdb10261a4405d85390402061c71c844f00f21b52158ca89009e00240528455018e4a6a0c4c00b000e02240f2870f10f617cc4354089800e0794005835d01121c3c09983e9062102ee223871f0a79022600582e9000e45340f2870f00ae0f44026c4d90be619ea024c00703ca002c3878b810baa00dc43d886a806f0ba40f2870f17021754364400b800e018475d8b8100160f0c1e5870903ca21ec2ea886b0619002e1ae800a804b0f143be400b800e01842ea8b81003e002c5ba863f0b36412a005c00703ca01842ea8b811d7602ec030800703ca2e0466d8387216e1a8431085d5003e1a4431f8bd3073e015c026824902c6052c351934921024e4c1bf8fdb011214ec18988331119001e012861b06ba001c0c482e9004a00dc024800b056200a420042b185d20ac409481270612496c170820780661c14102820686130ac40938129052e0ba416282e18062051a169d32b06450b161748033040a0b0e23d8322856325ac158429785d21cf42cd82cd10024a3c0698735103a116422a9125013e0f0401987050ae9002e0128189000e00dc02482971e4e127c174800b058604e4528817f075228ba14bc049004a00dc003818917320a5c005c2e9058a1c3c15882c303c640348a6800a858b29440bf805d07520e04544804f02590b0e17482b1201a055a158c70f10021c1214fc2e90e7a166c5ba928f02ae207414bc01903d1091e40e8454809300dc0c48049000e091a127c2052675091e17480bd040a051c11c870e828f04a409382c28093009401b80070d22012428a8517093e06440a34049804a00dc3488539009204ee24f813b008906467ed86b8809306240038191058a1a4c3e887950d2214e401280370ade055453c85c30daa070c7dd831f00921c3c1d783f903f22cdc03c82078cd609220c8c189000e0ba43ab80bd03f2012602487d70f4a1f443ca81550b8629b47e0831d10320f842b28cc280e703bc039813b85a615ea077c0a501de15ea05bc56907763bd455840498d26434c3408cff0ac2331201bc00703120ba43488049016e064425d87b7040e145426f93110a2a00dc921813a840f12ec1748b5516e610ec33e8f2503861c3c09381630cf60eb418841918322012428a880d048e075c0f186ef040e137a123c1910312012428a870f040f27fc1984191816e001c02481910386078c1038419048e28ec3ec82e0848f0b1479287c4832306240038049016e0b140c886930fae1e94387820708321f6442287c4840f0b1434987d10f521e544b387c50b9618ec31b820725ae255497e8be904a22caa103ca5f25fa2fb41288b2e83230b1434987d10f2a1a445aa8b7308763eec1d7829707b6195451640b7816e0b3418840b78312001c1748049017a081405b81910a2a062410282e90e1e203401b40b783120ba400380bd040a012405b81c3056228ec10385cb0b9226d205bc00703120ba4024870f024e0a7c1884049816e001c02481c3048e145464a8785192a091c28d91e2848f28a4561824f100d051e34885151a66))))) (q (q (q (ReplayFast.packedGroup 6 0x188c3ab86cb01d20ba41ce862506c20c3c01b85a724663cdc24c815716f2034c06a816f0e1e05940bf936d166e102c22e88d7026e45f404f806b05f204042d8416f806e01cc07482e9073a48cc79b84991fb6188c3ab86cb06c2078c121824514c604dc22e900f00d60e3c99b41379ff6046e543892881d30d8401b842d01d219dc183863f012610bc5258b0c81d301cc31280370c4603a400c935f177a48cc1ea40e980e61a543128037026e14d407481270252135c573867a81d301cc00f86950a6a053401b830d0236075c0b386a520de03a209bc01f00e604467ed80a5a4662c32039c35d00e5027624c845880e700dc052801f06c20ba404e813700e605bc310811103ae078c40081e901f1044600f82e9006e1c3c1e4820502220454528823682df029400f8073026e02741b0803703261042039c073026e02740038189001e0d840b780368313188404e4073826e00dc04e80a5003e0d84003870f0c42078c039800e82df14e402e8908826f0274052813702de04a40938037003e07041b082e9028e0a94014818882df04dc0948127006e029400f809d05d2001c147816f1e4e21f42ac887e826f06cc25d80a5003e0ba4003870f04f2390c6c2813703ae0b2c17381670342196411a808d007220e4433854b08cd06ce0f2830b014a007c0f281b3047200dc0eb81c112d61794103c2e905b107960d980a5003e0d84176870e8367029400f82e90366049c09483f1051d06ce052801f0e1e075c0f18bc909be00dc04e82e90a76127c11c82c282d728dc2af8bfa813b029400f82e9000e00dc0d9809d040e05ac0eb81e507520ff211bc057124905ae052809d003e081c1e48209000e0ba41fe8383064a0d041ba8f7503422f5c11e92a9128904de01b81c1026d027604e830b014a081c04e800703660d8411b808502fe080429c826516223e747f48a2b02d6013c735826f11c105ae09684e927d6204c2b6841902d615a461b8ab6846f0bbc103c0370c4e07060f2887a836700dc11b86268177007c174870f040e075c0f18645051621c204ec09d014b0d8401b829b014a0ba41ce80bb0366166c184829703820a7a14bc03705d20e742cd83091f8604a418582a510f61794014829686133bc440e8a0c836702ec05282e9073a00dc14d81b305da070408a8057009e1174202845a85db0ba401b812706164cec43d82ab840a051a0d9c2e9073a3bc440e831502774db419340bb814a0ba41ce803705361c3c31081d703c604ec05d81b3100203e401583ff03d106ce778881d0dd504ee36b831f055617940f4849681770294387829b036600da052c007014a1c7c007829b014a166c01b82cd097604ec0938129060e0a9433d925701760ac426d92fe82770a6c05282cd02ce00dc38f81a10c4212ec0038717061204ec07fc0ff061904ee176813b14950c2677886c102360aee27f86a28367102437540a5800e02941cc413b83660c22052c29b006e029429c813a814b0a6c7ed8037057604a409d84db0b0a344c2bd80a485773c9c525830d03ae0aea07cc5ab006603e496583a300190bbe00383fc85a743540d942c5887e426442f42bb8bba292c4b5814d02ce1d5214dc1c10c4d08de0f2887b1702175475d83c30796277c14d830c838300dc0f2887b038208da14dc6770e120f2c2fd4237800e003a0e0c03703ca21ec003816d9fb60ff207dc6bd011102ee77885e305f102ae11b82d32119011e1e78757094e2f5c29e80fa806f0d7401b403b973e204a01bc037008e007c17480bb007602ac13c80430412036e34a838306ea0c9201dc047003e02ec311803705d200ec06d806902da078c08a416d806e011c00f80bb05d200ec06d80690c460f24102820914a2179433d83830ca2021a06dc01f05d21c3c0eb81e30472036c193867b06820eb201dc047006e00ec185816f003e0ba41b083c9041205b41c1832502120f620b7c01f097a39b40b781270e0a070201dc047003e0ba405d86230c4a1c3c01d81c304720c8c1b2852284f3007c174934b09861c3c0eb81e5040e20049658c1c840f007c73b870f03c60ba4165865b0412051488e41bf87c2150a06dc0db00724c7205dc0070a1202ae0558037008e049c09480bb003e0ba403440bb9cda007c1aa81c0815700dc25e8047003e1c3c01d84e303ca03ca021c01f06160f2201bc037008602ac7a58c94815702ac01bc04321ae00dc023801f00860d841748007048202ec3db8d0e8313007c162925b040d02ee25d80bb2665026e174870f03ae07940f182ba806f011c00f804305d2001c01b803b0f6e3f0c09381290bc2178c83f909d0b420d4c6874043808e007c198809b0312010c054c62305d205fc0544043808e007c198818905d2049c99d82050252026c1b086250d2a010c11f823d09b614c42cf84a7034206fc9d1829b14b232c44f8925f202906fe2cf806b05661b6c7b241898136011c00f82e90e1e070c0eb81e503c606243128239064600e415d83668313001c2848047003e026c387800706c209040f281e303ae0ba415d409d803e09e4387409b81360c2c023801f0136027417483c904124db488e409b808e007c38782e903c608e419191b507060344436809b0c850276023803b0252007c09383f1013a007c174836105b205b61028209165100ee00f80370e1e075c0f1816d0075) (ReplayFast.packedGroup 6 0x2ec0d782d881f702ec3f984ca817b14ec1b080bb019a02f407d8539000e1fcc33a80b7097a13543208a2f0c6103ee05d8007017a039c3f980cd01f603fe7ed84cc81f702ec96e801f000e02f40738163019a19d471f81c3016e0ba426a864107ce060c3ab86a30b6e0004443888f1112228c44f8963112102f605b9379017a007c05b80fb26f23f6c003861305ae38fc05d82e922ee17e429c818311c60304417841b033a12ac03340fb8176033429c801f05d2001c260862d03ba1cf410b933a81db16d424c837d0d4d03361b080cd003e03b405d82e9000e039c99d80fb06363a0207eca410ead03ee174867b0c160c9a07ccb4b0b3a0b54065871c81db033405d8361003e0ba400380e70e7a03a60d7933a81b727242af8ac0819b007c17480cd0cf5035699c86a4819b17d405d40bd815e14e205dc70f003d02de1b0835d003e0ba473180b70cea0b6205bd3cb0d4902c64f28ae9012e2b1a00fc35d003d01869878049a61a3f2a01ec03d067e48aa01ec007115d007e00f800700921a9200fc007003e00f2024c37f055a4fb401e401f80c2012400f80b1034e2a62058c0610092343a030c01f059a2e9c024c049003f001c9878061003e03ec9f64047800e18c200fc361008e1b0400f40af8e42076a038c39f00d9007e00f8071001e007c0388ac4803f007c03880af000e4c3c00387d900c210bc9868cb0815f01c40038ba7261d01c603880ab800e18b2038c01f000e01c4185803d10f6001c2ea81590c7e113431785390b8a02a602287110af501c6023801f0baa3f6c038864105be1aa49e9830b02b1029e2ac89d8813727542af856915d5026619f8a4480f716bc4e7407181f6190a036cf730871016e580856513c9007e1868007003e016c7ed803d01ce01b42178c1d0cea18fa036c2871929016e186800700b6007c038806d192a00f4039c42f0df501c67ed801e80b7023c0148019011a030410c819d222e1fbc56487e8803f007c02d406d83ba07ac526405b974e2a62029c0070c5d007e00f8047800e00f6030930e803f001c186801f0baa178c0f8805900a200dc2c28548806f001c314401f800e0c343178549081219047be8ea4800f0d7401b861d003e014c01e8007105600dc174820d064e051430b8361000e1c4c02d83c9041a0cd41ce859b0c36034c02e908101fa102c9b4804680b704a43af4053806e00f400f82e906c2001c38781d703c61c4c57b80c11072213c42e8881033a3a1200fc01f007a2dd400f803d000e1c7c54c403d806e1874003807306c201c4029828700e212f401e81bd1cda016c029812702521f640368709063e15da01ec07100a600f401b407380a6003a038c0071532014e0398053006e01c4174820d06460c9c1b2800705b24ebc33a85c70bb64e642aa8551083215b430d8b11137e0fcc3258ab880e70bbc029c07105d200dc10683270646185c1b080070682014c3e584bd1cda47ac2e385db075a4e642aa936d06964f4420c84510e1e11ec0e18073137e26c42f587930f4e18ec5a38251185e2d12039cbfd180630146178c0080a7001c038803705d20834193861706c20b6499d936d0cea171c2ef85db004e006c387875d09c61d9c0e18515075e02c403980ed093e05ac230811700a6248c4d885ef205e1e4c68384f11a4901ce1ce861b013a02540b5846100e626c42f7879d0e5e09dc02940739a862d0c6a682b9160d01c600f8fdb000e11aa036c0370d3e033433d81d7147d016e30b8036808712f41438e6d1fc61df201dc067007500de1ae803680771934482403780e600dc02d801f05d201b401d804304123d2c06d8a7880db01cc86b803a806f016c00f82e906c201cc01d86251e96188c01b80bb0e1e075c0f18801177a03e2033c137071e01aa02dc073007600fe7a590d716ea29e201dc35d007e01c402d8067007602aa033c07305d20d843118037024e0aac99d405b807601cc0388625007e00dc5de809b015500ee01f807300e20d84174852f0c4a188c01b821f0d2a145405385310132019c08e80a900da05fc021803b047a08fc11c81150962013c22e845b0b76106436781f900b602dc4f58a1d015e1a1c611807b184102de05789b311060e3c7258f851fa637140bb9334815f0eec269877f0f323f0405b409980e6188c03886950a620ba401f80bd1fb608e4054870e80e301cc34a80710a6a007c351858d161a01c601f801f00e61a5405980af00e61a5426b8623027204a401b83612466189459b830b060e051c33d81bb0132092435180c500e22182059ce7b0d4502be01b80730c46292c2ee80fe807f00fc08080ab9eaa01ca01fc037020201cc074862505d22ef40db807301d2189401b8101177a0d8421683f901aa0ba4311870f007e1d742ee81c303ae078c1d785150cf607ec05585c7048608e42cf832306ca4cac1c180d1095a02bc05982b302ae17b43c98bf9148a1ee439c9069260d055e0d08999164e302c15c8f32815f055c52285ed0f361e3c3c99069015e2a8c2b28a8d157613c454b40af97f21ee40579307140220842d941578b3e06844cc8bb71b19040601b80e906c201cc34a8531033e2c3206ac0730d2a035429a80d500e603a431282e9006e2ef40db807301d2189401b80d5177a0ba41ce83610e1e177411c8ea5064e0d0438586a30c862de42ce40d580e6)) (q (ReplayFast.packedGroup 6 0xba4003841d0136127c2f9934b0a7202a437e407fa6ce1c3a034c007270d019e0038691001e1cec04d81ff0765017606e870e804b1a44007800715e215a44f3401f804a464400f8025246204a4093815910f617ec378835d1cda0cfc20d401f804a1a4401e805b246204a4093815910f6003c003807f0bf6175c2ec86f10582007c84e80c106ba00e4736841b105e20fc3b984a906d6299a012c35d004a00f42e9887b05d21b243874025807a0f1402d887b05d21a4400380250e1e1e5c02e862f00ce0cfc48b4067800e1a4403387c10d5d019e003873b0f9e41a44208a9d272a195475e806d0ada0b440334025807a001c1748691001e3aec387802526f23c5c12d4067881e288200fc2e9000e1bc400f80391f9d01762f98fc280b71a440078007200a251a029c8c1067e24f2026c233071e35f2018c8dd067e2b4a00fc1bb0de2032410b400f86ba003c5ba801f00a629e200fc01f009a00c400782e90c163f0a029c71f001d01361b0804d001e007c17480310e3e1a8c02d86750ba602f402a805900a62f5c29e86a300b6174c33a80bd00b201443ab800707ce1c7c39e82e9240e02b412b807880a747bc270404d86c2014c026801f0062003c1748007017605fc033873d0b361c7c351825f0b2e4fb4947875717ae14f48bd805d240e02bc03c94070cd602b2033c007009a18c202dd3330a061842029c361003e003c38f803105d23f0c2ef84bb14e601349528007037a02ec09381290efa4274046809301823c649a691170c121d5c029845b09b6019c440845300b5019e0468b9b013238e441d40538182068420d84a907a6019a026c00f003e0ba401887f90ba6040405d4031800e00c402690df0d4901360268031000e02ec0bf80d4809b001c018800f003e0ba47e181bb01a900c6018830b00620134034801f001e014c2cd873d05d202ac5ba928f015f0ba41938145025a006402b82468157013401880ab192902b60d0822710c605c2055c00f0266056a026c3610156007c007871f034201a416680310252049c1748fc30b36001c43d86f101824d3420d917b058220bc254804d00cd01a600f800f00620ba400386e51de201a406e862c80d30ba47e185e30ef9010e9928326806300c4007804316ea0d3a021c01f001e0ba401bc2bb064d00c61b0800f0976007c1748fc3000e02ec0da803103e2033c9694031801e12ec00f82e91f8617dc271400f86ba02b4185801f001e1cf405682e9000e00c4528817f01f6085c305860d0cf6277c8bd85390eae425400c8fdb192a21ac40e80788063007c007873d015a0ba40038127025200c443d8361054a4cec01b80ab0d46010c07c403786c2007c17482a5000e3c9c01982110c5900c60568129024e007c007873d05d2001c01b806900621a8c18180af04223a243be909d011a03042ce836105aa106c120866d101a16d471c833f01b500c6056801f05d2003c01b80690e7a001c0578217005200c486a84d709b20d8407e80f90d4503f639e80071c7e45ec20f86e301f902be00f82e9015a049c99d40378252049c0ba8310801f02b41858361006e001c057800f083a045619f83ec815f3f6c056801f022a0ba401b80af022e044c52890950cf60174158411794a2176c1124115806e325400f82e9015e03ec056803714a23f6c84a823a8227174c080c86b0bf503ee00f80ad05d204ea06ec5d510d60562057c01f015a00dc0bf82e9000e02bc99c80b7a6da0c92057c0ad000e007c17480af021e04240dc40af803e0ba499d403786c200da023c091011a03040648744806f02b4094801f05d2001c0578047016e00dc06e81010cea1e2c00f82e9015a00dc181804701ba010c08980fb015e040426c8675050a4d7c3be4113803e02b40578047006e037408086750c82398c1034101803e0ba426e8fe30dd9037600f82e9015a00dc02380af01ba19d426c8b4f04220b6207dc26303ee165435540dd806e011c00f80ad0252049c17488730e6500de01b80b7803e02bc056812705d203ec05b830319b212f426c80dd02021bcc40287f110461fa440781530ff504060568127003e0ba405780fb016e336426c919081f74ff422f8875164102de0568129024e007c17480b702ea01a205bc0ad024e007c1748007016e19ec25f80fb0de6285c16c40fb815a007c17480b70cf60e842fd40b7803e02dc0564047808e02b400f82e900a63f6c66c83a10ba60c2c2fd40dd9d761bcc0ac40cd805200ac2f240bd800e48e205bc00710d102be00f82e9015a135c00380af19b218c2057c0ad000e049c00f814909ae0ba40dc40ad86ba0d8405680bd019a19d405b801f05d2001c057873d0c82064408086a30226387c10880bb01f21f2c18f861303e249d4028845a815f001c31880cd015a037405d80fb01ba02dc0668675015a19040578a7881f72ef408140dd819a02f4056801f1fb6107c2c980b70cea190439e8e1f008e02bc06e80270056133206ec499013a1b442e240ad86c202b406e80fb1929044e35187610c2103ee06680071fb603ea06ec01f019a02b405e86750e1e0ba400382d92426016427240ad8226325406680dd015a12f42608169097e007c08981a1017a1c3c379822f10661fa2089c1131fb62c32089c1010c2638fc05e80cd097e130405d86f30182044a080c01f019a19d417480070e7a) (q (ReplayFast.packedGroup 6 0x264434382f1041a4b3c97c82f706ca4db433a85db09c626fc1d781430c36270a0a1c64b02861a72022c05b000e07040228fdb03ad011602d8007132207046a081751372056c4df8655039a01144cd857d0aba4bac22481bb8fc6127c3584045800e26fc32a86870bce30ec0228b05093e06ea0adc00700b6076c4e181d7000e07a40ad836283d3001c22481e38ad6229a0edc0071a82016c0ed899b0afa08841f08c3a83b7001c6a0864f0b92078c0ed844883c712f46a086f9187615b41f0822082eb186c02d800702ea26fc2e58d411386192c0f18449000e350402d89bf138608344c8868703ca0d940b441e5a6122dea0f1c00703b74e3c61d4175800e05d40ebc99b0abe41320bac5db041a194419483830dee13ac0ba41d588c62f920e9c3b9052a12420e6c5e70c4d070602d8398817304ac17a81090171066e3c9879520d21ef40cd41bd85fa1ada0ddc6b10f4104661728118835706ac3cd41b78f76431a080c101036b1e943d187e70f7e066a0cec19d123d06ce2bc8220835f0bfc35d41ab8f02134a0cdc64f0335067e1a28ef4833b3e342e6419b8cce499a0aec48f0af24fa20acc48f272104762aa859c807b0d0c01e4115897a2c22067c0cf01ad02761c5918480b7179c348809d00b600a400c8027023a07c408a8bcf029304b4387411580b604742f386910292045479386308293205c02d411d80b61a4400382c8822f073494b4105897a066a07cc5590aca226a05cc20d064d01be2b081aa807b00f407c8ba480b704140378007023a057402d8acb03da115a02dc09d000e047402d867d0d22052408b8d330171052649b800705d2052429089308293233c459867d0e764b143e889410abe1e5449c8189097a168a082c06f000e04740ae833f029221bc00381ed02090526003833f023a21bc19f80071176052429088b482930274003833f023a016c2f3873b0fa215ac2af87950f52052445e8255000e22ac1ae870f116205643ec88c508321b7a0c4c8cf116648bc49f415d80de001c08e84ef067e159445f414786f61b72037c18900de1a448268bcf0ad615a422488570a560c64721806701ba04ac383935680df01bc348904d031202742b4855f10ae24e47ed8147033a12f446786930fa2066c474406f86761a4482681890abe23cc7ed8147067623c434086930fae1e94348904d0ad2215c2af88f30ad611240c48bcf0bce35040cf88e705e2057405a806f241e2c14055820d0275057617884bd0b16057437c835900460e2c1c483230b6a194c11441a78aba11220cdc795033634648ad419f8d222f3c1b5906b02ba02d45bb86550afe186c05540b9800e0ecc34987d10f2a027499b80b90ad227bc95d8f5a81731a4c3e88795000e02742f38b1d245e4b147ad8c2101720ebc2ed8fa52172067c07890e50e1d067e7d282810041067633e8c2c832715944e5418d83f20c9a012c2310049060e302836509ea07e4961416388860e0a04ec3610139044e174802700723a0204ec09d067902e6611833f15d9027e014801903e5027605180070d2230ec164809f02c6186c106857f10a6063404e8d4103061f443eb86bf022602e405a41918ad2215a089c64b03a9027671f873d0226034c24c80a1013a3f6c35941638d22179c313811502c6063600381898d2241342b2940c83074bec643417581a249b2043c383010d05c61bd924082df0fb419d8420805b00b4179824e82d7001c261854482d3192c6ba820b03a61f8a0aec15d0fbd058e24f82ce82b7127c2178459051219b2011c4bd004642e20acc42f031a0ebc13885e882af10bc12640a793b615940534153a69a38f20a8c0a306c5045608a8853000e0526499833f116d051e04f8c3a826b1a8c35285930f91045608a80070ad604764128890822f001c01841158d22211a089c20d0171043e2ed8718820b157c45e41018b9227da07ec95f0a22225a03bc77700ed03ee834928880d3177c03440f98ab22842079c6210b0503be33a84d081bb12fc08240db80aa1eb206bc0bd23fd02ee2ea828280db08e41d24045897a0114079806c816b23ec19d8940815f159c22440ad8ad61122055c7f7127d02a60ac85d5079a0f14383828f098219ea04fc5210a4a0cec478409987c2397a03fc675133901c625d83c526b20f341e28a1e80db0114391406985e60a12033ce43063212ec29580b526b204aa02ec8890ad22352022c0b50f2d00f641a855d0ac62a3a012c7b501ad007e1b0803d003e0094089870e804b0d74012801f00ba1a4400380450bf6175c0ac801f00d2464c02d806701321a44036853d05620e4c2b681350fbd01b62c28a2f01de006c1bc4069808a17ec00f806700d2111c1a083e9243901a6033801f004a01140ac8691000e17ec9c485d70a7a01b40a8921c80cf011401e80070bf621a404c405d867e209a022c045007a0174034801f05d21a4403883c307960264096810f26b2019c29e4071800e42dc038921d09863072022c03d00d21a44012801f0a7201fc003804502290266387803c80d34e2401240678796127c07785f308b24d2c1624045893e1bf4022817d218a15ea02ec01f00ba00f2012c35d003e001c0128a711169009600f8691000e01a40ac802500ce026420e809b093e1614077801b013e0de429c80448133001c46e4069803e00f4034807f0d22) (ReplayFast.packedGroup 6 0x10740e4806e81870ba434a8535016f02dc09381b121aa4cea01ec015007900d60618695002a0b5c0e185e70eae18ac01a82e906ba1c3c8bd81390606056429a817f02b62dd4552859b06fa41bc9f6928f02ba034c57284a6824705fc05bc0b7267204ea061c0150386179c09180c3038d048e00a81c30bce053c061c2e90e1e1a5409c862b0606056429a815b01864394091845d1929048e09184a682bb068409b806b045a218a0adc3250646182c99241598efa06c415f414f8bce064a0a1c8bf1176230c45a81d3116d04f646388bf119622d40ac88c4823304f419441179f0608cc6d0410f9afa08cc79040f19ef208cc6cb40b980da02e2066cf1f045635f205cca310c1e3642036c22d044608c46d2403d822e22ac0e588cc806b179c0c981c6802b001c00a82c90c4a005406480c1011a00ac01380190052023c00385e7006a3d2c34a861d20fe4234298813107aa00f405c835f00da07941c191cd0eae16dc09f40b98bce005401a861d000e1894014802b004e006483f86950a6200f406680c1211a3d2c1b781f5049202e473a86a5099a41b205cc015003200d4312800700521874015802720fe1a54298803d1e9602e201ec5e7003200ac1ea802702623bec07840358c3a005431280c10056009c00c80070bce04ac01e86950d4639ec8439329211a00d43ab403d8c4a00f400a403587aa3bec01a40f18182006484680c9004e024479b8749006a200a01ecbbd1ce200f2022c2f526a900d65498a7e804710bc37c85530cea19e49d786890649005602280151e96008c312861d006a435c3ab81e702aa172c07889a112ee19242ad83bb132a06a47cc40f18ac21564247897b12ea19241a48419251900d60228023002a18747a58625006a079c36a8119077603c201acf4b0c4a12ec50383af006a1e4c83487a7021e04640ba895712ba246c4aa4119806a1e543de879320d204640a1819b251201d42d4893a828726a448f89c0823326ec4d089b5091e083a087c9c5029e26f448d89b681e3214444b401581e2011400a802324661d5c30e86950a2a051c31280070232056c7ed85c902ba23bc4b9897d1242043c4ba41198bce23f44c7897f137a26dc4958aa90d1612cc08c410f896a0b94324868b0d9904063d185cc802b01140788625004618743ab800702860404087819f0346001c0ce801511e9067e4c38559130900560ce93f90029043e33889a2820314fc08081a3021e23d40ce88f0821f00544c385651131005632485cb0d1606742e681bf102a20443d087a305fa07140e787950f521f1c3df8035076212dc00a939a8203268c2b288a281e3008c022862501e21a5430e85310173040449a89411262251c49b80b9127d0406087819f0202262c0de89728203056c08086ce82b7056c4bd419f92b2263c4bf89bd017226da087c9c112ba27144c189bb021e3f020c6c6750cf20b6208ad3af022903c602286250046050c078803f928224c449d8947007e24da078c7590c3a03c40c68565034e26a20c6c8a902022262087c79303361e7c4e085cd132503c64dd89b51342262c01fc579091e1a1c5d64023808a043c01f8045021e1d5c30e86950a2a001c01184cf0a6a03c47ed815d87763bd42ad87930b92261447984b30d1606bc0d540f18ab63f6c4cb4023808a043c0ae8111008a043c34a861d0a2a18940d181cd28221d5c4c383e10d161a5429a851500460ebc1dc896501e21a8a011c4bd0b92179c77a819f0f261204005879f00461c2c30293af10b606320e6c757091e158c2b2855911361d5c0e683af033e0f8444c41cd8d462254078d0b91f4a03c484341a393421594450415d808a18944bf9233028726942b288a4821f0114312810f1e96187486b8a6d02ba079c0a181a307761b4a0d1cef50ac2066c49d415d92ee252c4bf8983091e01d49f485590eee15b40d18974821f01143128007021e18740ae41ab83563bd20aec15b0d062c3c0de815d11d2040447541bd926e25340cd825c82bb193c34285c9096615a40ae8931077606f40df415d8202224a0adc5691141050e2b089a8821f0114312810f0d2a1874298894b12f625cc4bf89350202260a087c0450c3a18940a1810f02ba056a0d3c101130d05760ae8175929e15644a8415d829e497c3dc822127d20f84247898682b726842ac89968287252c4bd897712e625fc0ae8982821f011430e86250bce03ec08783850286158c24887950f7a056c6208a03187d056e4d4819b1349050e0a18c13182e30640ae8c0e828725b44b0810112e1043e4d0856312d103ee25e8d610df21c2c33b9263275e421c1928023219902e63458fc11af62c12022c05b000e0114033c9810ad24132022c1c1008a02e430d800700cd02e602d8007008a070408781ed133626fc38f8d410ee60ebc18c8e43138602e44dc8ef51f3e1e4c2a080fa8173001c05c410f83820114003810f0c36019a087c1c1008a1dcc1d780070e3e3504295805b1386043c4dc85c90d0a193c77a879320d21e7c9339289234e09ac1b2856d0525043e02d8007008a070418c84bb0a56043c0f680dd034e266a022c0450eda011402d8007038235040a1815b02ea001c4df89b91322075c32a8687000e0cac2b6869b0fca1e8c5828c3a82eb001c2f3904d0abe15ac4cd8449093e008a0adc045000e35040e6814380b6)))) (q (q (ReplayFast.packedGroup 6 0x2cc2034c5db0d69019609b822d0466274202ec0cd044608c46bf405b822e08c41168dc280472b7400089dc80434c9419240158bce016c00a8021004601740148019225e0d7442e800f110a219c01c836106d6054c427405d80460d84034806f00ba008c1748021002a016c2f380a506ba4a940328093013e014402c80cf098616247ba8341076a144a04fc2e91706035c03d83268127008c174805b0042176c9a583fc80cb016c010802305d201740378069014a4a9438780650126013c02b80cf06ba0652049c06f00460ba402e8069014a1c3c0bf84c5025a024c0a2936e80cb179c00a802300ba01bc03480a50e1e05fc02d802105d22384952835d001e176c57b934b26660194435804f154e01ec0e48981064a027c9a2896f077a03c2052c2e908c901a601183610042016c011806f00ba0ba400a85e700d2260405280e7267601049098051013e13e2067c981151213e2052c05b0042005401185e705d21c3c09d8093009e015c284809f8b0a18c2049c0230e1e182c4ef40698042016c00a809300de008c17485e706ba14bc03480e70fe6095499d80412426014454492ec80d30ba43878069012b0c0c3be409380460ba403785db05b2084c108836106ba097c9f6407b8cea0ba4992839a80df00542f380210c59017601081c0808f12ec06792d2804700545e780218042009c00c8029002a179c0118047225e0522023d2331cda435c06587630225008e01080c1002a006488b80cb0192023401580270052023c2f3809f004601747a586950a620fd41ea8131101201bc1dd80470c32085c05c8711027d011e04f80c10032445c064804705ba050c41e80f080bb008c2f380150042027c0608019222e0234013808f00ba04c40d2807b0b7208c46aa405da1ae00540108e6d01c2008c2f380c1019603240148fc70b3a017430c821700fe04649128b5b2399017604f80c90182024c0468091008e0e9c16e8143107a3ae415b8e370a8e3e0a011c021002a1fba010c0150bce00847a586950a62029404a80f9007e1864011836106ba15a402e81c901d1008e01080a51e96179c00a86950a6203e401f8619012a25fc1b0835d0bce235449a8921039240bc4be802301f903e60108695012a14c406f856900f503a62f380fd1112223c4528023056e09cc4514095802a00847a586950a6203a430c8515061e22e445a88c30776172477a87930f361e0c3cf876b117612cc1f0868b20ae3a8c20a84f30c0a0964071818b0129008e18f802281d3029401086950a623d2c00a80e91fb6179c1ae88b911ba15a418f89cf13ce278c4eb89cd00461a1c1b5816913c103a60108695002a14c445c85690139008e01185b502ad02960528020807f0d8401f40df91de0ce449a402180420d8406f8015024d038645e88f3067224e206fc015014f159404ec07b110d02561509104807f0ba4091830d007b039c01ad33b21be3a02010c035002a00fc17480210d2a186404e803d0a6a25dc2ad8995269601fc03bc35d06e900f603b8619002a179c86b81a1007a24ec4a888d9130e22744d089a9056a0f8434581bf0b9215ac06f865512ca02540bc8177134627a45f88e8d06163c8a04ec09d0aca2f2a04ec035007e008403b80150bce435c01e809d014e0e3201ec61905d21cf401e80e701d1027617480fb0fc6061c15a80e1274602749d240e185d203ec3a9839106ca0ba4192811501f1029e010803f006a01dc86b86950a2a186400a85e7027a1b2c0a7855904aa24e203bc015083a435c30c80150bce029c12a803d81861c3a010c035002a179c01e8139004224ec4a889a512ee236415e83bb23ca17c43ce872f20b6092c03b89a904ea18aa03bc0e10c9626849f689a280430fb40f380210ac2252a010c2bd0bce123c93c866900ee0eec3de88d50f2a1cb439585eb20b605542e3824b0ab200844ba4139807a005420e403d807e00d400a85e7007a18ac13a875705d20e5c07d87bd0aca22945458888807b005401a803f007a0ba42f38139113a26944d488d901c226842af899504aa12f438782bf1ca21df209cc015007a0ba41cb851f030e0ad407d87530f7a2a2c4e2839507220dac1ae892a81f71e542f585590aca171c3e5889a807b22fc2f38565014e278c12a803c807f00d400a803f020a03ec09c414f8eae24dc0c4893f0d161e4c2e481d307c21e7c499860504560fac6cc4143919e0ce446640fb802a03ec093413d926e251c0c4893f0d0e15e43c985c907c241a43c1879f0306461209cd0d702721d5c30c86950a2a005445d88ad11861a2c2e48db507c21e4c39f87830f3e1a94351860506ca0dec2b688b109ea0d348b2924e8273005409390d70c32005445d88b51196050c46186870ab206fc45e8655022a231403f8d60807f005401f8105820a0fb419c8420820b2194093403f802a049c01f80fb8aca01ea01fc03f002a0e9c093875701f6123c45688ab0ab2418c45e81050f7903ee00a88b2807f00d486b8015074e0b5c09385e703de04e401f82bd06724edc4758f83091e498c8438f7e807f00541d381270bce00fc2ac8563127203ec4994139802a049c2b185590bce04f445b80fb1179049e9ff88be80f7224419c888a80df1d94498403d83420b5c4318f210aca01ea01ac015038600d434a8619007a1c3c061852d00de10740e488d880df) (q (ReplayFast.packedGroup 6 0x187c007835d00460ba48bd801b0646468405c88c8803700440068001006a0d74010861f001e006c011800722f60d8400f88e105d23c5c012817f14a204b410b933900ae013c06882a702fa297419285fb07ee19d41a38e390a162f5c2c49099128a26fc464895b009a0f72012c02305d2001c25d8fc30252435401240358046001c02a803480430044003862f00220d74006800106c2001c16b802305d23d2c86b8695034245ec5288021008a0c9c05c812d264a14041ba886300ae175415884a700d61f0a010c011001a000401190d714a205fc003917b0d2a3d2c1ae836105ae0ba406a8217267203140688021064a12b41fb85f309fe0dd401e805b00ca2c7c2b4894a807b0684431806b009500d60ee80250359008e1748007061a07740f580250b5500060088007002a0004019869522f6008c1b0800d00220ba419384fb008a001c00b87f30545005e006801105d20c9c00a800700663d2c4cc81a100ee017400b40238022003400a8007000200cc86b82e902ca1a541b08011000e4ab400a8011000e254c8bd800d00663d2c1748a51133206840bf80d5042e4ce406882a7064a0fdc27f807711062abc00b810f00b608b411886991b6d005e4ee855f15f10006006801105d2001c00a835d061a0d8401980470fe63d2c34a81a107ce49d40008327068213ec28080d700a2008c564889e80030054008800705d2254c18683e7001a00cc7a581a10d2a0d745c190df00a20c941a085010002227a006c017006a184c0064035802a00440038017001a18640194031800e464a006c01105d2005c006813b006a084430a85d319b204345a6886b000e037c096400d806a005c0088615001e00d400b801105d2174c16c86150cf60c340f581dd0dde00c4174830d03d60d742e983610bf201a401e83ab001900f6174830d0cf6040c0f5835d06c21bcc54482db00f900d600a8011000e00cc00b82e9006a1a54020813b007a0c0c30585350cf63f6c84a4041806a005400880070066005c17486a506fa1d5c351835d0d2a0c341b080e722ee09fc3f9933b00822e0c305860d00a219ec077845b0aae01bc91980fe80df26640d0806a806b005401a8979007b005c00882e90276084404a40358022001c00b82e906ba0c341b080e72676084c1c18e80802f00d4008830b006a004401e806f002e007c2848361280e007c1ae800f000e29ac47085fb09b64b84038896f128a0ad44ad89c7132226e4453892d07c20dac04b80cd268a393a038cae116062bd405887c1013101be008803d006a21ec1748007024500c600880070062078c4b74017807a004401a8007002e0ba40914035807a00441748007061a17d401a82d921be01f200bc0072466030c174830d03ba07ac00b881f0d29017e0288a88807b00f40084053800e18aa01ec007002a00bc019c053136100be1748007007e02dc1748007061a0d8401e401180222f3c0199233002200bc04e404d845a0132025cad90ab62b6a019c0110149009633a85d70e0e20a401940118022028c012402d888a021a012c0250c42017a012c05f00de012c02f86230022160461d861703c2413403882010a7204bc042835f1fb61a8c016816701ca164c163802504ce0a34050873d01a500962208269026a02ec2508833212e02fc42c8a6f004a37ac3318dee810b413430b809303220212049c5d51ac24bc41fe407d93a619ea038c04b0c461604008861700fa078413083c7019e28cc37f80f30a2a19dc0388365012635040768fdb08ba11548cb843f08fa1702038c6dd00e1024e93392930fca264408089be80fb02ac4dc407186460c9411e810901b604aa02fc01500960dc491989788097012c02f806f8c46212202fc04b002a2dca025c06f0c4614ec11780cf02de04bc0d089a707ca03ac748874f16a10046049801100e2017c3488093002a0d440088bcf00fa215c7ed855b01d1004602f8691209a02b402f8691002a0d445e780110c4215fa008c0af00be00541a88691209a350433e8bcf0abe15a40748857078e004405a804b01c102be02f801506a21a445e78515019e215c2938c3a815322ec4788339126d017e02f8093179e0274919802f8ad200ba039c8c3127e0ce447c405f81f6185c02f40718dd2054202fc09301f6188c039805f08922994033c52b00e21dca02fc0670a56017a039c0fb0c4203ec30b809301f6188c039816d01f6188c0398d411322270c4c089b90c9e30ec29c820107c202bc82993ab1d0603e2039c0fb0c4203ec30b807301f601f61b1814702e208e40544073812648cc4c88c3b1a82270c47089b9243e193c03990c7036e1efc1b2836b0f46075403e81f9248101ce049923301f630ec4c889b91386487c6a0904d0abe15ac4cd844900e6312458280f10f4215b43d48f9705a103ee07d801512f103ee00a8093246626c2042c53907ca080409780851d6d012e34987d70d7e012a07cd2e108a903c634392eb255e2c12075cbd70a7a26040d0904d025e49844a240df80aa464a049c09301be5032049c0df0126269a074c939067623ca070c6170155037e0498a04819f037422f81d927f903367bd8231044636ec7d180eb1e2e39141378fcc814f193c2574093812602960538126805f037c45c401b803600bc0a281630895027e00a86250c3e0dda021c04305b1024e311806f802a) (ReplayFast.packedGroup 6 0xa400b802f001a0172017c00f0c3e001c020402985d2059474b870e802f1a9415480888027003c35186950c3e1864009800705d200bc27b84ff0371004e003800f0c32003434a801327721a8c2da866b00ae02e401a800f0d46187c34a90d7002e1eca009c007002603d43364013801e1d5c34a80290c321a8c7088001031e001c006861f0c9a00cc919890b122624141dd801280670684481806a80531a8c014800f0d2a00fc01985350b2e2912020c36114a900fe0008029001e1a5400380330a6a165c0278333122215644874033801e1a5400390850c320004006861f09aa0d840208abf00b202f2014c00f0c3e186400392330b22421401f8361001a295455f80568027003c34a86190eae001c000800d0d463844009904109ce0f840a68f771229004e00786950c32384433080070d2e4104000800d1f6e412423882a10bfe19743d8915122e60fbc0098203066607f2004c6951e96001c033800900523de47bf84031ef6426c02e4029800e00a409b8001006601a67d3822b00ad00ce306922880533d2c2da8001000e0bec0148057045600cc3f980e720ce052c3b7835d21c6006400281251fda13b47f94033800e077430a82191d061dba004c0670a623d2c2d380071b7e36546dc85bb0b6a36046e18181006607ac2fa89df0012358c6ac80d902e60edc44b403380021fcc07390670296467401940679e96001c08d800100ce36546e280690c2a183430487f301ce36949368eb1029638fc5b88dc31ada36dc18b8699123901a600086cb020e0fec1758b71000a36da033c40d01c63de40338305020d019e800871b1ff211b40458001000e17f430a860d0c121fcc0738fa124da3ac40a582a1045638fc5b88fff1d961ab4a0d40658a5a00d2031c05b00c3001c02b405f9222188c3a8405d8172015a027c8b9006a156c027405794b6010602088c9110e159491988be80a31a54010404f9fb622f2024c619005d011e0008a4880830004024401f8002007a01ec05911b500de1f3917b0e1d004631180268007011c5e7846f21ae00f447e804f00062dfc47a4003807a23f402388ad00a223dc0278481120211bc298829d0ada09f447c88eb0022122c47680dd00ae0ebc00185a51ab612f401b85550e1610647cf88fa8007240447b803d11fa011c456856d04fa23e400188fb0c96010202bc07909ba35a486d4051809e1204237803d11fa1854475848f091623d44768531053a17141e3845f01ba4ca41f18078809f2404478868708de00f447e804f11ee017430a93b7014e23e2027c047115a11bc01e88fd1202014447d804f11f209f403a9319276e0ebc0e84051807a23f448088f10d0e11bc32585cb175a4a342b687912631013e027805111ea120c5044047808e015c30e88f880af011c23790d712021a14475803d11fa015c47a848f276e029a023c04711fd0176298805d00be185447c405f91e21a1c02f93fd097a4c64053405f91e21a1c33080a70ada4c6412984bd256101763fa84bb0ee60c641e285f30c2a174447c88e705220dcc03388e480b7015c0ef88f480af011c47f8051a46611ba027c8ed0ad6222a026c6250041012e2988020808f1a4401040298066001c4784027800200a2010c0270041011648a832d127d00b6016891880830004445856511ea11bc445855f11e623a40f688f111ca1a3c7ed890106da077c47a81690d3a06ec47e403d80022394010832f0c4a22b201cc36105ad00a657f8028806f015c047810b0e0204ca01ac3ed0002285401a832d084100d60008a15000e0ccc20e40238c46008a019c001121a22ec19989368063113483a8197094e490c1e793c12012356a013c007004d00b647e832d1285007600e93d8805700ac49880010e8500ae000800700560614566402b800e00ac19988b480570004003818515a900a647281991159009e0008060804b0c3433b8679001e1a541ae8019004a1a9430886a306ae11fc33784fd02390096007830d0cf209ec3c38b0c8047001c010c0011529007e98780071529006e00d88cf057a0ad446f401b856e0ad44a1401982821a9200bc00706c2095200ac7b30d45004604080f726fd003610d86a480030004060800d00220d84003934d002a005c007803905d2044c3fc85d319b20d7401693250ffe01ec0d28bd72551005e00a86150019005617480070002032c06480c1004e3f141918039001e1a5401b933a8023000400682c90c2a0004164809f001a3aec06580c901820234041802b004e00640488029011e00447e2911700e60b741d380151e96049c0d284ad0d8e41fc24780170c92208a00bd0511f923f9c6f68f1d202639a47b0806307be0a64115817b04da44c200ac0010592004403980c10032032c0648fc5011a00ac013808f1f8e48ec05481e5031a01fc5ad83830d2a1a8c73d86c7026204141f085b71c3a1fa2008c001001a188c164400d8002005440d40018002003400882e9002e184c2e987f9035a1c3c30a886b0061005e00b80110002005400380330c3200347a582e9254a0d844cc81a101ce435c34a83e712a649d4552815b00d6129c00d832700ee4c942ed805f0d3d006e1ae80071706182c034805102d62a2200bc011000200540038033001a0ba41ae870f0d2a45ec0ad8017055e182c99984f72399000600880070002003401a801f0042))) (q (ReplayFast.packedGroup 5 0x4401285c905c614c402789470d96053477183170c0a3ef43d08ed905a50046010800700210096000802480af031c068847900ad018e49a8063065a2d8c5af8b5d0056468c2e4821480c724d45dc8bb5176600ac2e481b5234d01867a5802080bf008449a8001000e3d2c592405d800e00045b340598d0a1a1c00b40578e6200da029c053262a26a2029c57d0ae6261a027c9371276250c0d9893c801f003c01b402f805e00d2024d0d70041010e23c91b8806f00e401b402b87c200aa007c42f001d00fe0b0800e805b00040164013865a004a01ec48f005500260108625001100ee0888020807312f400740378a9e003a019d1eb001d00be7ed8b0a8053047c1808d86804b244c196893c803f2d2406b40138026018a007c007001e016a003c0070037004c02b4019877600aa00bc0191856001c00b8b6a8033004c579401780020cb45e040158ae64fa2009c01500260ccc44880170aca48cc49d401780260ccc5658890802b004c19b801e8027008400986950a620004568401380260004020401380022442007c939000249a2004c009004d003606291ac80130004004830b06c2001c004917b0032004c16b80b9001a001c00792331fb6026a004c0190026001c0048025061a18ac33b836100660b5c02e4009801e00349198013000e070c8bb805700560d8416b801b007a0022006c00700ae001c00980390002003c0068019007601b40148615000e004c01b803f008624f401a8013002a0d8400d4015801e005c2968029001a1d5c2478001003200ec003802f24f21f4c00a4043866601062b2888c807f0004006803b00320c2c05c403b800e45dc8bd8024806f231c48c8333128500360098007001a18aa017c0691b7d00360008007001a004c0178677006601841828007007202e2019c007210a45dc2fd402f801e001c000800d002e004c1b082d7005e14d43658033061a21ec8bd84db094e02e401f88b48067003c0ee81eb0bea19ec05986ee805f003c032801680330d7400c40298026001c01c802900c2005c0078007005e0ba430a8033061a00dc8bd80b8806f001c06a90d509ae05fa019c00f0c2a0ba400381dd0bea0354021402f801e017c014c2750026014a00bc695001d004e0098481005200bc1ae80170cd900be00380368053003c30f8619000e00cc1ae80290092003400b803b246600bc02e403b801e187c019835d0d2a001c00b803509aa0d8402b80b900b2035a014c00f0c3e00cc1ae86190d2a001c296802880670d740098481001e186434a8757000e00cc000800d002e0b8401d8121007f000434a82e1034200ea019c00f0c321a5470886a28053) (q (ReplayFast.packedGroup 4 0x11c02480090d2e009400d800b006200b4008800d269e003c0028013007200cc01b8057007e0084271801d0256087402a802e8027016c023869700a60054020893e801f012402c82910416156400789b48013005c003802700120124939805a8013004c0048003000e006400986a30006004c2738043003e005a009c02700262472013c9470012000c01a893b128600f40088559003f000c00d8009001a009401c805705a60224017835f003d0096015801a803300c4008400b894e002c0084017806a000e00380030056009a001c051009600ec0038027002e000c011804d10f2057c57e80290049005e003802700460134028804b00c200ec28a8007002e000c02e8025096600640d580448083004c48e93e91229005e00b80650032017a00bc937002e01040328ef50336013a02ec06300b9019649b8bbf065a2da2020c93700822f0a027cbc7065a2dba020c32d16d900c6016805b007a011a017c4ad092a0da2010c031004100ae30e80208023008400380270c4a008434a8021000e009c000861d00b600ac1968915005a0044012802f0a620104023402f8002242c00c8075005e2472015c021000e009c30e802d00b60044012893f005624d400c8075005e251a015c0210d2a008400380270c3a24fc024893700560004482868d00b6) (ReplayFast.packedGroup 0 0x10036008c001803500360134003805b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36433 : (runProg 6 (evenMask 217) (s36433,get4 s36433 0) p36433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h78 h79 h94 h96 h100 h116 h119 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s36433 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7711 u119 119),(R u1 Z4 1)⟩,⟨Z942,(R (R Z4939 u78 78) u96 96),Z942,Z942⟩,⟨Z1820,Z5582,Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z6893,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4716,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1108,(R Z5018 u78 78),Z1108,Z1108⟩,⟨Z2030,(R Z5698 u100 100),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z7068,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4798 u12 12) u76 76),Z387,Z387⟩,⟨(R u28 Z1302 28),Z5176,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z5799,Z2224,Z2224⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4866 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5421,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2423,Z6782,Z2423,Z2423⟩,⟨Z3713,Z7518,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4032 u12 12) u76 76),(R Z7775 u119 119),(R u65 Z25 65)⟩,⟨Z971,(R Z4959 u78 78),Z971,Z971⟩,⟨Z1895,(R Z5612 u96 96),Z1895,Z1895⟩,⟨(R u116 Z2705 116),Z6928,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z289,(R (R (R Z4746 u12 12) u76 76) u78 78),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5038 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5716,Z2071,Z2071⟩,⟨(R (R Z3235 u61 61) u64 64),Z7141,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4816 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,(R Z5246 u96 96),Z1384,Z1384⟩,⟨Z2250,Z5831,Z2250,Z2250⟩,⟨Z3519,Z7400,Z3519,Z3519⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96),(R (R Z4884 u12 12) u76 76),(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5449 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u79 79),Z6803,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3786,Z7580,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u100 100),Z7798,(R u1 Z41 1)⟩,⟨Z1008,(R (R Z4982 u78 78) u96 96),Z1008,Z1008⟩,⟨Z1924,(R Z5637 u96 96),Z1924,Z1924⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6978,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4762 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,Z5065,Z1205,Z1205⟩,⟨(R u121 Z2119 121),Z5753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4834 u12 12) u76 76) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5303,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u46 Z2297 46),Z5852,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3591,Z7461,Z3591,Z3591⟩⟩,⟨⟨Z859,(R (R Z4900 u12 12) u76 76),Z859,Z859⟩,⟨Z1743,Z5476,Z1743,Z1743⟩,⟨(R (R Z2504 u110 110) u128 128),Z6835,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3829,Z7618,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4428 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z5002 u78 78),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R Z5668 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z7022,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4782 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5136 u100 100),Z1235,Z1235⟩,⟨(R Z2186 u122 122),Z5779,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3390,Z7272,Z3390,Z3390⟩⟩,⟨⟨Z644,(R (R Z4850 u12 12) u76 76),Z644,Z644⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5378,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6733,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3645,(R Z7482 u119 119),Z3645,Z3645⟩⟩,⟨⟨Z903,(R Z4917 u78 78),Z903,Z903⟩,⟨Z1773,(R Z5515 u96 96),Z1773,Z1773⟩,⟨(R u121 Z2550 121),Z6864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3881,Z7674,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u12 12) u76 76),Z7718,(R u1 Z12 1)⟩,⟨Z948,(R Z4944 u78 78),Z948,Z948⟩,⟨Z1827,(R (R Z5590 u96 96) u100 100),Z1827,Z1827⟩,⟨(R u116 Z2642 116),Z6897,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1116 94),(R Z5023 u78 78),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2041,(R Z5703 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3031 57),Z7073,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4802 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨Z2233,Z5815,Z2233,Z2233⟩,⟨Z3473,Z7364,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4870 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1611 28),Z5429,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2428,Z6788,Z2428,Z2428⟩,⟨Z3754,Z7533,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4042 u12 12) u76 76),Z7779,(R u65 Z29 65)⟩,⟨Z976,(R Z4965 u78 78),Z976,Z976⟩,⟨Z1900,(R Z5616 u96 96),Z1900,Z1900⟩,⟨(R u116 Z2714 116),Z6935,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z296,(R (R (R Z4750 u12 12) u76 76) u78 78),Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5042 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z5727,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7148,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4820 u12 12) u76 76),Z486,Z486⟩,⟨(R (R Z1392 u92 92) u123 123),Z5260,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2259,Z5837,Z2259,Z2259⟩,⟨Z3525,Z7419,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4888 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5457,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2456 46),Z6811,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3803,Z7584,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4187,(R Z7811 u119 119),(R u65 Z63 65)⟩,⟨(R Z1017 u92 92),(R (R Z4986 u78 78) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,(R Z5648 u96 96),Z1931,Z1931⟩,⟨Z2826,Z6988,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4766 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,Z5078,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z5761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7239,Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4838 u12 12) u76 76) u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1464,Z5317,Z1464,Z1464⟩,⟨Z2332,Z5866,Z2332,Z2332⟩,⟨Z3609,(R Z7467 u119 119),Z3609,Z3609⟩⟩,⟨⟨Z877,(R Z4904 u78 78),Z877,Z877⟩,⟨Z1756,Z5482,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3839,(R Z7626 u119 119),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4469 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5006 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5676 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7030 u119 119),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z5146,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z5783,Z2196,Z2196⟩,⟨Z3418,Z7293,Z3418,Z3418⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4854 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1556,Z5384,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6742,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3653,Z7490,Z3653,Z3653⟩⟩,⟨⟨Z909,(R Z4921 u78 78),Z909,Z909⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6873 u119 119),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨(R (R (R Z3976 u12 12) u76 76) u78 78),(R Z7684 u119 119),(R (R (R Z3976 u12 12) u76 76) u78 78),(R (R (R Z3976 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4021 u12 12) u76 76),Z7723,(R u1 Z16 1)⟩,⟨Z958,(R Z4948 u78 78),Z958,Z958⟩,⟨Z1836,(R Z5600 u96 96),Z1836,Z1836⟩,⟨(R (R Z2665 u119 119) u123 123),Z6911,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4738 u12 12) u76 76) u78 78) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5030 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5707 u100 100),Z2052,Z2052⟩,⟨Z3071,Z7078,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4806 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1343 28),Z5213,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2240 u123 123),Z5820,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3495,Z7371,Z3495,Z3495⟩⟩,⟨⟨Z772,(R (R Z4874 u12 12) u76 76),Z772,Z772⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5435 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2433,Z6793,Z2433,Z2433⟩,⟨Z3763,Z7540,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4080 u78 78),Z7784,(R u65 Z33 65)⟩,⟨(R u28 Z984 28),(R Z4971 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1908,(R Z5626 u96 96),Z1908,Z1908⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6940,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4754 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1177 u119 119),(R Z5047 u78 78),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1398 28),Z5268,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,Z5844,Z2280,Z2280⟩,⟨Z3545,Z7440,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4892 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z5466,Z1715,Z1715⟩,⟨Z2472,Z6818,Z2472,Z2472⟩,⟨Z3821,Z7601,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R Z7826 u119 119),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4991 u78 78) u100 100),Z1032,Z1032⟩,⟨Z1957,(R Z5654 u100 100),Z1957,Z1957⟩,⟨Z2831,Z7003,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1224,(R Z5102 u96 96),Z1224,Z1224⟩,⟨(R u46 Z2147 46),Z5767,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨Z602,(R (R (R Z4842 u12 12) u76 76) u100 100),Z602,Z602⟩,⟨(R u94 Z1475 94),(R Z5350 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5872,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3614,Z7471,Z3614,Z3614⟩⟩,⟨⟨Z885,(R (R Z4909 u78 78) u100 100),Z885,Z885⟩,⟨(R Z1760 u100 100),Z5494,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2521 57),Z6853,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3859,Z7639,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4516,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1088,(R Z5010 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5682 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4790 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),Z5156,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z5787,Z2212,Z2212⟩,⟨Z3427,Z7298,Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4858 u12 12) u76 76),Z657,Z657⟩,⟨Z1565,Z5390,Z1565,Z1565⟩,⟨Z2403,Z6756,Z2403,Z2403⟩,⟨Z3665,Z7503,Z3665,Z3665⟩⟩,⟨⟨Z913,(R Z4926 u78 78),Z913,Z913⟩,⟨Z1805,Z5544,Z1805,Z1805⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6884,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7701,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4026 u12 12) u76 76),Z7770,(R u65 Z20 65)⟩,⟨Z967,(R Z4955 u78 78),Z967,Z967⟩,⟨Z1871,(R Z5607 u96 96),Z1871,Z1871⟩,⟨(R u116 Z2697 116),Z6923,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z268,(R (R (R Z4742 u12 12) u76 76) u78 78),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5034 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5712,Z2058,Z2058⟩,⟨Z3231,Z7122,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4810 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨Z2244,Z5826,Z2244,Z2244⟩,⟨Z3503,Z7384,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4880 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5439 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,Z6799,Z2441,Z2441⟩,⟨Z3780,Z7554,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u78 78),(R Z7790 u119 119),(R u1 Z37 1)⟩,⟨(R u116 Z1000 116),(R Z4978 u78 78),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1920,(R Z5632 u96 96),Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),Z6955,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4758 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R Z5054 u78 78),Z1197,Z1197⟩,⟨(R u57 Z2100 57),Z5737,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z7173,Z3326,Z3326⟩⟩,⟨⟨Z506,(R (R (R Z4830 u12 12) u76 76) u96 96),Z506,Z506⟩,⟨(R u28 Z1405 28),Z5275,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5848,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3564,Z7456,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4896 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5470,Z1724,Z1724⟩,⟨Z2489,Z6831,Z2489,Z2489⟩,⟨Z3825,Z7608,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4376 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z4995 u78 78) u100 100),Z1049,Z1049⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5661 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2848,(R Z7008 u119 119),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4777 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1231,(R Z5128 u100 100),Z1231,Z1231⟩,⟨Z2171,Z5772,Z2171,Z2171⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨Z620,(R (R (R Z4846 u12 12) u76 76) u100 100),Z620,Z620⟩,⟨Z1487,Z5374,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6720,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3627,Z7476,Z3627,Z3627⟩⟩,⟨⟨Z894,(R Z4913 u78 78),Z894,Z894⟩,⟨(R Z1764 u100 100),Z5502,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3866,(R Z7659 u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4564,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5014 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z5689 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4794 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z5166,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z5793,Z2217,Z2217⟩,⟨Z3443,Z7303,Z3443,Z3443⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4862 u12 12) u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1579,Z5399,Z1579,Z1579⟩,⟨Z2407,Z6764,Z2407,Z2407⟩,⟨Z3690,Z7514,Z3690,Z3690⟩⟩,⟨⟨Z917,(R Z4931 u78 78),Z917,Z917⟩,⟨(R Z1815 u100 100),Z5559,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2602 116),Z6888,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R (R Z3992 u12 12) u76 76),Z7706,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4004 u12 12) u76 76) u100 100),Z7712,(R u1 Z5 1)⟩,⟨Z943,(R (R Z4940 u78 78) u100 100),Z943,Z943⟩,⟨Z1822,Z5584,Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z6894,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z194,Z4724,Z194,Z194⟩,⟨(R u94 Z1110 94),(R Z5019 u78 78),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2032,(R Z5699 u100 100),Z2032,Z2032⟩,⟨(R u57 Z3022 57),Z7069,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4799 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5185,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2226,Z5800,Z2226,Z2226⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4867 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5424,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2425,Z6785,Z2425,Z2425⟩,⟨Z3716,Z7519,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4036 u12 12) u76 76),Z7776,(R u65 Z26 65)⟩,⟨(R u28 Z972 28),(R Z4960 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1897,(R Z5613 u96 96),Z1897,Z1897⟩,⟨(R u116 Z2707 116),Z6932,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z292,(R (R (R Z4747 u12 12) u76 76) u78 78),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5039 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z5717,Z2072,Z2072⟩,⟨(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),Z7145,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4817 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5248 u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2253,Z5833,Z2253,Z2253⟩,⟨Z3521,Z7404,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4885 u12 12) u76 76),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1695 65),(R Z5451 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u79 79),(R Z6805 u119 119),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3787,Z7581,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,Z7799,(R u1 Z42 1)⟩,⟨(R u116 Z1009 116),(R (R Z4983 u78 78) u96 96),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1925,(R Z5639 u96 96),Z1925,Z1925⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6983,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4763 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,Z5066,Z1206,Z1206⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7223,Z3352,Z3352⟩⟩,⟨⟨Z519,(R (R (R Z4835 u12 12) u76 76) u96 96),Z519,Z519⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5308,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u46 Z2299 46),Z5858,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3594,Z7462,Z3594,Z3594⟩⟩,⟨⟨Z864,(R (R Z4901 u12 12) u76 76),Z864,Z864⟩,⟨Z1744,Z5478,Z1744,Z1744⟩,⟨(R Z2505 u128 128),Z6836,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3830,Z7619,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z5003 u78 78),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R Z5671 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z7023,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4783 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5138,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5780,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4851 u12 12) u76 76),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z5379,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6737,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3647,(R Z7485 u119 119),Z3647,Z3647⟩⟩,⟨⟨Z904,(R Z4918 u78 78),Z904,Z904⟩,⟨Z1776,(R Z5517 u96 96),Z1776,Z1776⟩,⟨(R u121 Z2551 121),Z6865,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3882,Z7675,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4014 u12 12) u76 76),Z7719,(R u1 Z13 1)⟩,⟨Z950,(R Z4945 u78 78),Z950,Z950⟩,⟨Z1829,(R (R Z5592 u96 96) u100 100),Z1829,Z1829⟩,⟨(R u116 Z2643 116),Z6898,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4735 u12 12) u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1119 94),(R Z5024 u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2042,(R Z5704 u100 100),Z2042,Z2042⟩,⟨(R u57 Z3032 57),Z7074,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4803 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1331 94),(R Z5209 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2236 u123 123),Z5817,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3488,Z7365,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4871 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1612 28),(R Z5432 u96 96),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2429,Z6789,Z2429,Z2429⟩,⟨Z3756,Z7535,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4044 u12 12) u76 76),(R Z7781 u119 119),(R u65 Z30 65)⟩,⟨(R u28 Z978 28),(R (R Z4966 u78 78) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1902,(R Z5620 u96 96),Z1902,Z1902⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6937,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4751 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5043 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z5729,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z3263 u119 119) u123 123) u125 125),Z7152,(R (R (R Z3263 u119 119) u123 123) u125 125),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4823 u12 12) u76 76),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1393 u123 123),Z5263,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨Z3527,Z7428,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4889 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5458,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6812,Z2459,Z2459⟩,⟨Z3805,Z7597,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4204 u96 96),Z7819,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4987 u78 78) u96 96),Z1023,Z1023⟩,⟨Z1937,(R Z5649 u96 96),Z1937,Z1937⟩,⟨Z2827,(R Z6991 u119 119),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4767 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1215,Z5081,Z1215,Z1215⟩,⟨(R u121 Z2128 121),Z5762,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7240,Z3359,Z3359⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5320,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,Z5868,Z2334,Z2334⟩,⟨Z3610,Z7468,Z3610,Z3610⟩⟩,⟨⟨Z879,(R Z4905 u78 78),Z879,Z879⟩,⟨Z1757,Z5488,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3840,Z7634,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5007 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5678 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2923 116),(R Z7033 u119 119),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),Z5149,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z5784,Z2198,Z2198⟩,⟨Z3422,Z7294,Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R Z4855 u12 12) u76 76),Z653,Z653⟩,⟨Z1557,Z5385,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6743,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3658,Z7495,Z3658,Z3658⟩⟩,⟨⟨Z910,(R Z4922 u78 78),Z910,Z910⟩,⟨Z1788,Z5538,Z1788,Z1788⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6874,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R (R Z3978 u12 12) u76 76),Z7697,(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4022 u12 12) u76 76),(R Z7726 u119 119),(R u1 Z17 1)⟩,⟨Z961,(R Z4951 u78 78),Z961,Z961⟩,⟨(R Z1839 u52 52),(R Z5601 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2693 116),Z6918,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4739 u12 12) u76 76) u78 78) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5031 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z5709,Z2053,Z2053⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7089,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4807 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1346 28),Z5220,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2241 u123 123),Z5821,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3498,Z7373,Z3498,Z3498⟩⟩,⟨⟨Z773,(R (R Z4875 u12 12) u76 76),Z773,Z773⟩,⟨Z1659,(R Z5436 u96 96),Z1659,Z1659⟩,⟨Z2435,Z6794,Z2435,Z2435⟩,⟨Z3775,Z7546,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4084 u78 78),(R Z7786 u119 119),(R u65 Z34 65)⟩,⟨(R u28 Z987 28),(R Z4972 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1911,(R Z5628 u96 96),Z1911,Z1911⟩,⟨Z2719,Z6942,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4755 u12 12) u76 76) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5048 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7160,Z3321,Z3321⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4827 u12 12) u76 76) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u28 Z1399 28),Z5270,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2289 u100 100),Z5845,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3546,Z7441,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4893 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,Z5467,Z1717,Z1717⟩,⟨(R Z2479 u64 64),Z6821,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3822,Z7605,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R Z7829 u119 119),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z4992 u78 78) u100 100),Z1044,Z1044⟩,⟨Z1963,(R Z5655 u100 100),Z1963,Z1963⟩,⟨Z2833,Z7004,Z2833,Z2833⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4773 u12 12) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1227,Z5111,Z1227,Z1227⟩,⟨(R Z2160 u58 58),Z5768,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R (R Z4843 u12 12) u76 76) u100 100),Z609,Z609⟩,⟨(R u94 Z1476 94),Z5363,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6713,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3615,(R Z7473 u119 119),Z3615,Z3615⟩⟩,⟨⟨Z888,(R Z4910 u78 78),Z888,Z888⟩,⟨(R Z1761 u100 100),Z5495,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2535 121),(R Z6855 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3860,(R Z7642 u119 119),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z164,Z4524,Z164,Z164⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5011 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5683 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7055,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4791 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z5160,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z5788,Z2213,Z2213⟩,⟨Z3428,Z7299,Z3428,Z3428⟩⟩,⟨⟨Z663,(R (R Z4859 u12 12) u76 76),Z663,Z663⟩,⟨Z1566,Z5393,Z1566,Z1566⟩,⟨Z2404,Z6757,Z2404,Z2404⟩,⟨Z3666,Z7506,Z3666,Z3666⟩⟩,⟨⟨Z914,(R Z4927 u78 78),Z914,Z914⟩,⟨Z1808,Z5548,Z1808,Z1808⟩,⟨(R u116 Z2589 116),Z6885,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R (R Z3986 u12 12) u76 76),Z7702,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4028 u12 12) u76 76),Z7771,(R u65 Z21 65)⟩,⟨Z968,(R Z4956 u78 78),Z968,Z968⟩,⟨Z1879,(R Z5608 u96 96),Z1879,Z1879⟩,⟨(R u116 Z2699 116),Z6924,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z269,(R (R (R Z4743 u12 12) u76 76) u78 78),Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5035 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z5713,Z2059,Z2059⟩,⟨(R (R Z3232 u61 61) u64 64),Z7137,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4811 u12 12) u76 76),Z436,Z436⟩,⟨Z1378,Z5234,Z1378,Z1378⟩,⟨Z2245,Z5827,Z2245,Z2245⟩,⟨Z3505,(R Z7387 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4881 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1680,(R Z5441 u96 96),Z1680,Z1680⟩,⟨Z2444,Z6800,Z2444,Z2444⟩,⟨Z3782,Z7557,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4124,Z7791,(R u1 Z38 1)⟩,⟨Z1002,(R (R (R Z4979 u78 78) u96 96) u100 100),Z1002,Z1002⟩,⟨Z1921,(R Z5633 u96 96),Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),Z6965,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4759 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1198,(R Z5055 u78 78),Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z5740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,Z7182,Z3327,Z3327⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4831 u12 12) u76 76) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1407 28),Z5276,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5849,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3583,Z7457,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4897 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5472,Z1726,Z1726⟩,⟨Z2498,Z6832,Z2498,Z2498⟩,⟨Z3826,Z7612,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z87,Z4408,Z87,Z87⟩,⟨Z1062,(R (R Z4999 u78 78) u100 100),Z1062,Z1062⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5662 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2849,Z7010,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4778 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u96 96),(R Z5130 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2177,Z5773,Z2177,Z2177⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩,⟨⟨Z621,(R (R (R Z4847 u12 12) u76 76) u100 100),Z621,Z621⟩,⟨(R Z1499 u125 125),Z5375,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6725,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3635,(R Z7478 u119 119),Z3635,Z3635⟩⟩,⟨⟨Z897,(R Z4914 u78 78),Z897,Z897⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z6859,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3868,Z7661,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4624,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1103,(R Z5015 u78 78),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5690 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7061,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4795 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z5170,Z1288,Z1288⟩,⟨Z2219,Z5795,Z2219,Z2219⟩,⟨Z3445,Z7308,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4863 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1592,Z5402,Z1592,Z1592⟩,⟨Z2408,Z6773,Z2408,Z2408⟩,⟨Z3691,Z7515,Z3691,Z3691⟩⟩,⟨⟨Z938,(R Z4932 u78 78),Z938,Z938⟩,⟨(R Z1816 u100 100),Z5564,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6889,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R (R Z3996 u12 12) u76 76),Z7707,(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4008 u12 12) u76 76),Z7713,(R u1 Z6 1)⟩,⟨Z945,(R Z4941 u78 78),Z945,Z945⟩,⟨Z1823,Z5586,Z1823,Z1823⟩,⟨(R Z2637 u52 52),Z6895,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4732,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1113 94),(R Z5020 u78 78),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2033,(R Z5701 u100 100),Z2033,Z2033⟩,⟨(R u57 Z3029 57),Z7070,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1319 94),Z5198,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2228,Z5810,Z2228,Z2228⟩,⟨Z3471,Z7347,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4868 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5425,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2426,Z6786,Z2426,Z2426⟩,⟨Z3722,(R Z7521 u119 119),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4038 u12 12) u76 76),Z7777,(R u65 Z27 65)⟩,⟨Z973,(R Z4961 u78 78),Z973,Z973⟩,⟨Z1898,(R Z5614 u96 96),Z1898,Z1898⟩,⟨(R u116 Z2710 116),Z6933,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4748 u12 12) u76 76) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5040 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,Z5725,Z2076,Z2076⟩,⟨(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),Z7146,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4818 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5249 u100 100),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2254,Z5835,Z2254,Z2254⟩,⟨Z3522,Z7405,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z4886 u12 12) u76 76),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1698 65),Z5454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u79 79),Z6807,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3789,Z7582,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,Z7804,(R u1 Z43 1)⟩,⟨(R u116 Z1012 116),(R (R Z4984 u78 78) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1928,(R Z5642 u96 96),Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),Z6985,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4764 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1207,Z5069,Z1207,Z1207⟩,⟨(R u121 Z2123 121),Z5756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,Z7231,Z3353,Z3353⟩⟩,⟨⟨Z535,(R (R (R Z4836 u12 12) u76 76) u96 96),Z535,Z535⟩,⟨Z1447,Z5310,Z1447,Z1447⟩,⟨(R u46 Z2304 46),Z5863,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3606,Z7463,Z3606,Z3606⟩⟩,⟨⟨Z873,(R (R Z4902 u12 12) u76 76),Z873,Z873⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6838 u119 119),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3833,Z7620,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4456 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,(R Z5004 u78 78),Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R Z5672 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7026 u119 119),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4784 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5143,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5781,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3413,Z7278,Z3413,Z3413⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4852 u12 12) u76 76),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1553,Z5380,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6740,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3649,(R Z7487 u119 119),Z3649,Z3649⟩⟩,⟨⟨Z905,(R Z4919 u78 78),Z905,Z905⟩,⟨Z1777,(R Z5519 u96 96),Z1777,Z1777⟩,⟨Z2556,Z6869,Z2556,Z2556⟩,⟨Z3883,(R Z7677 u119 119),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4016 u12 12) u76 76),Z7720,(R u1 Z14 1)⟩,⟨Z952,(R Z4946 u78 78),Z952,Z952⟩,⟨Z1831,(R Z5598 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2649 116),(R Z6900 u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5026 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2044,(R Z5705 u100 100),Z2044,Z2044⟩,⟨(R u57 Z3033 57),Z7075,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4804 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5210 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2238 u123 123),Z5818,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3489,Z7366,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4872 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5433 u96 96),Z1614,Z1614⟩,⟨Z2430,Z6790,Z2430,Z2430⟩,⟨Z3757,Z7536,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4072 u78 78) u96 96),Z7782,(R u65 Z31 65)⟩,⟨(R u28 Z981 28),(R Z4968 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1903,(R Z5624 u96 96),Z1903,Z1903⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6938,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4752 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5044 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),Z5730,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3317,Z7153,Z3317,Z3317⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4824 u12 12) u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u28 Z1395 28),Z5266,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2271,Z5842,Z2271,Z2271⟩,⟨Z3528,Z7435,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4890 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6813,Z2461,Z2461⟩,⟨Z3806,Z7599,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4208 u100 100),Z7820,(R u65 Z65 65)⟩,⟨Z1025,(R (R Z4989 u78 78) u96 96),Z1025,Z1025⟩,⟨Z1951,(R Z5652 u96 96),Z1951,Z1951⟩,⟨Z2828,Z7001,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4768 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1220,(R Z5090 u100 100),Z1220,Z1220⟩,⟨Z2131,Z5763,Z2131,Z2131⟩,⟨Z3372,Z7242,Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z4840 u12 12) u76 76) u100 100),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5342 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,Z5869,Z2336,Z2336⟩,⟨Z3611,Z7469,Z3611,Z3611⟩⟩,⟨⟨Z882,(R Z4907 u78 78),Z882,Z882⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨(R u57 Z2515 57),Z6851,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3854,Z7636,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4484 u100 100),Z141,Z141⟩,⟨Z1079,(R Z5008 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5679 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z7037,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4788 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),Z5153,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5785,Z2207,Z2207⟩,⟨Z3424,Z7295,Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z4856 u12 12) u76 76),Z654,Z654⟩,⟨Z1560,Z5387,Z1560,Z1560⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3661,Z7496,Z3661,Z3661⟩⟩,⟨⟨Z911,(R Z4923 u78 78),Z911,Z911⟩,⟨Z1790,Z5541,Z1790,Z1790⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6877 u119 119),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R (R Z3979 u12 12) u76 76),Z7698,(R (R Z3979 u12 12) u76 76),(R (R Z3979 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4023 u12 12) u76 76),(R Z7731 u119 119),(R u1 Z18 1)⟩,⟨Z964,(R Z4952 u78 78),Z964,Z964⟩,⟨(R Z1842 u52 52),(R Z5604 u96 96),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2694 116),Z6919,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,(R (R (R Z4740 u12 12) u76 76) u78 78),Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5032 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z5710,Z2054,Z2054⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7101,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4808 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1347 28),Z5221,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,Z5822,Z2242,Z2242⟩,⟨Z3500,Z7377,Z3500,Z3500⟩⟩,⟨⟨Z774,(R (R Z4876 u12 12) u76 76),Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z5437 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6795,Z2438,Z2438⟩,⟨Z3776,Z7548,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R Z4092 u78 78),Z7787,Z35⟩,⟨Z997,(R Z4974 u78 78),Z997,Z997⟩,⟨Z1914,(R Z5630 u96 96),Z1914,Z1914⟩,⟨Z2735,Z6950,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R Z5049 u78 78),Z1193,Z1193⟩,⟨(R u57 Z2095 57),Z5734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z7162 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R (R Z4828 u12 12) u76 76) u96 96),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u28 Z1401 28),Z5272,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5846,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3547,Z7453,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4894 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5468,Z1720,Z1720⟩,⟨Z2485,Z6823,Z2485,Z2485⟩,⟨Z3823,Z7606,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,Z7837,(R u65 Z69 65)⟩,⟨Z1046,(R (R Z4993 u78 78) u100 100),Z1046,Z1046⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5656 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2836,Z7005,Z2836,Z2836⟩⟩,⟨⟨Z334,(R (R Z4774 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1229 u96 96),(R (R Z5115 u96 96) u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2164,Z5769,Z2164,Z2164⟩,⟨Z3378,Z7261,Z3378,Z3378⟩⟩,⟨⟨Z611,(R (R (R Z4844 u12 12) u76 76) u100 100),Z611,Z611⟩,⟨(R u94 Z1479 94),Z5366,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6715,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3617,Z7474,Z3617,Z3617⟩⟩,⟨⟨Z890,(R Z4911 u78 78),Z890,Z890⟩,⟨(R Z1762 u100 100),Z5496,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3861,Z7652,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4528,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5012 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5686 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4792 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5163,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z5790,Z2214,Z2214⟩,⟨Z3430,Z7300,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4860 u12 12) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1574,Z5397,Z1574,Z1574⟩,⟨Z2405,Z6758,Z2405,Z2405⟩,⟨Z3670,Z7508,Z3670,Z3670⟩⟩,⟨⟨Z915,(R Z4929 u78 78),Z915,Z915⟩,⟨(R Z1813 u100 100),Z5549,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2590 116),Z6886,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7704 u119 119),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4030 u12 12) u76 76),Z7772,(R u65 Z22 65)⟩,⟨Z969,(R Z4957 u78 78),Z969,Z969⟩,⟨Z1893,(R Z5610 u96 96),Z1893,Z1893⟩,⟨(R u116 Z2701 116),Z6925,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z270,(R (R (R Z4744 u12 12) u76 76) u78 78),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5036 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5714,Z2064,Z2064⟩,⟨(R (R Z3233 u61 61) u64 64),Z7139,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4812 u12 12) u76 76),Z440,Z440⟩,⟨Z1379,(R Z5237 u96 96),Z1379,Z1379⟩,⟨Z2247,Z5828,Z2247,Z2247⟩,⟨Z3506,(R Z7391 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R Z4882 u12 12) u76 76),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R Z5442 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u79 79),Z6801,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3783,(R Z7563 u119 119),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R Z7793 u119 119),(R u1 Z39 1)⟩,⟨(R u116 Z1003 116),(R (R Z4980 u78 78) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1922,(R Z5634 u96 96),Z1922,Z1922⟩,⟨Z2764,Z6973,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4760 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,(R Z5056 u78 78),Z1200,Z1200⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7196,Z3328,Z3328⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4832 u12 12) u76 76) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1409 28),Z5290,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5850,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3585,Z7458,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4898 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R (R Z2501 u110 110) u128 128),Z6833,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3827,Z7613,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R (R Z5000 u78 78) u100 100),Z1067,Z1067⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5664 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2850,Z7016,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4779 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1233 u96 96),(R Z5132 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5776,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩,⟨⟨Z623,(R (R (R Z4848 u12 12) u76 76) u100 100),Z623,Z623⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5376,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6727,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3642,Z7479,Z3642,Z3642⟩⟩,⟨⟨Z899,(R Z4915 u78 78),Z899,Z899⟩,⟨Z1768,(R Z5510 u96 96),Z1768,Z1768⟩,⟨(R u121 Z2547 121),(R Z6862 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3875,Z7667,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4644,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u94 Z1104 94),(R Z5016 u78 78),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),(R Z5691 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z7062,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4796 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1290 28),Z5172,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2220,Z5796,Z2220,Z2220⟩,⟨Z3446,Z7309,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4864 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1597,Z5403,Z1597,Z1597⟩,⟨Z2413,Z6779,Z2413,Z2413⟩,⟨Z3696,Z7516,Z3696,Z3696⟩⟩,⟨⟨Z940,(R Z4935 u78 78),Z940,Z940⟩,⟨Z1817,Z5575,Z1817,Z1817⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,⟨(R (R (R Z3998 u12 12) u76 76) u96 96),Z7708,(R (R (R Z3998 u12 12) u76 76) u96 96),(R (R (R Z3998 u12 12) u76 76) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4010 u12 12) u76 76),Z7714,(R u1 Z7 1)⟩,⟨Z947,(R Z4942 u78 78),Z947,Z947⟩,⟨Z1825,(R (R Z5588 u96 96) u100 100),Z1825,Z1825⟩,⟨(R Z2638 u52 52),Z6896,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5021 u78 78),Z1114,Z1114⟩,⟨Z2038,(R Z5702 u100 100),Z2038,Z2038⟩,⟨(R u57 Z3030 57),Z7071,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1320 94),Z5201,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2230,Z5814,Z2230,Z2230⟩,⟨Z3472,Z7362,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4869 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u79 79),Z5427,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2427,Z6787,Z2427,Z2427⟩,⟨Z3750,Z7531,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4040 u12 12) u76 76),Z7778,(R u65 Z28 65)⟩,⟨(R u28 Z975 28),(R Z4963 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1899,(R Z5615 u96 96),Z1899,Z1899⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6934,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4749 u12 12) u76 76) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5041 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),Z5726,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7147,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4819 u12 12) u76 76),Z476,Z476⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5252 u100 100),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2256,Z5836,Z2256,Z2256⟩,⟨Z3524,Z7417,Z3524,Z3524⟩⟩,⟨⟨Z811,(R (R Z4887 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1700 65),Z5456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6810,Z2454,Z2454⟩,⟨Z3801,Z7583,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4176,Z7808,(R u65 Z62 65)⟩,⟨(R u116 Z1015 116),(R (R Z4985 u78 78) u96 96),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u46 Z1929 46),(R Z5643 u96 96),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6986,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4765 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1209,Z5071,Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z5757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4837 u12 12) u76 76) u96 96),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1461,Z5312,Z1461,Z1461⟩,⟨Z2310,Z5864,Z2310,Z2310⟩,⟨Z3608,Z7464,Z3608,Z3608⟩⟩,⟨⟨Z875,(R (R Z4903 u12 12) u76 76),Z875,Z875⟩,⟨Z1755,Z5480,Z1755,Z1755⟩,⟨Z2507,Z6848,Z2507,Z2507⟩,⟨Z3835,(R Z7622 u119 119),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R Z5005 u78 78),Z1075,Z1075⟩,⟨(R u7 Z1987 7),(R Z5673 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7027,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4785 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5144,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨Z3415,Z7279,Z3415,Z3415⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4853 u12 12) u76 76),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1554,Z5381,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6741,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3651,Z7489,Z3651,Z3651⟩⟩,⟨⟨Z906,(R Z4920 u78 78),Z906,Z906⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨Z2560,Z6871,Z2560,Z2560⟩,⟨Z3884,(R Z7681 u119 119),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4020 u12 12) u76 76),(R Z7722 u119 119),(R u1 Z15 1)⟩,⟨Z956,(R Z4947 u78 78),Z956,Z956⟩,⟨Z1833,(R Z5599 u96 96),Z1833,Z1833⟩,⟨Z2655,Z6901,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4737 u12 12) u76 76) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5029 u78 78),Z1129,Z1129⟩,⟨Z2047,(R Z5706 u100 100),Z2047,Z2047⟩,⟨(R u57 Z3034 57),Z7076,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4805 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨(R Z2239 u123 123),Z5819,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3491,Z7367,Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4873 u12 12) u76 76),Z758,Z758⟩,⟨(R u28 Z1623 28),(R Z5434 u96 96),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2432,(R Z6792 u119 119),Z2432,Z2432⟩,⟨Z3762,(R Z7538 u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4076 u78 78) u100 100),Z7783,(R u65 Z32 65)⟩,⟨Z982,(R Z4969 u78 78),Z982,Z982⟩,⟨Z1905,(R Z5625 u96 96),Z1905,Z1905⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6939,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4753 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5046 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u100 100),Z5731,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4825 u12 12) u76 76),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u28 Z1396 28),Z5267,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2274,Z5843,Z2274,Z2274⟩,⟨Z3534,Z7438,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4891 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5465,Z1712,Z1712⟩,⟨Z2463,Z6814,Z2463,Z2463⟩,⟨Z3818,Z7600,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,Z7823,(R u65 Z66 65)⟩,⟨Z1030,(R (R Z4990 u78 78) u96 96),Z1030,Z1030⟩,⟨Z1954,(R Z5653 u100 100),Z1954,Z1954⟩,⟨Z2830,Z7002,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1221,Z5098,Z1221,Z1221⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨Z3373,Z7257,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R (R Z4841 u12 12) u76 76) u100 100),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5345 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5871,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩,⟨⟨Z884,(R (R Z4908 u78 78) u96 96),Z884,Z884⟩,⟨(R Z1759 u100 100),Z5493,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2518 57),Z6852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3858,Z7637,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4500 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R Z5009 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5680 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7047,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4789 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z5155,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5786,Z2210,Z2210⟩,⟨Z3425,Z7296,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4857 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1563,Z5389,Z1563,Z1563⟩,⟨Z2402,Z6755,Z2402,Z2402⟩,⟨Z3663,(R Z7500 u119 119),Z3663,Z3663⟩⟩,⟨⟨Z912,(R (R Z4924 u78 78) u96 96),Z912,Z912⟩,⟨Z1791,Z5543,Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6880 u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R (R Z3980 u12 12) u76 76),Z7699,(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4024 u12 12) u76 76),Z7769,(R u65 Z19 65)⟩,⟨Z966,(R (R Z4953 u78 78) u96 96),Z966,Z966⟩,⟨(R Z1843 u52 52),(R Z5605 u96 96),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2696 116),Z6920,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z267,(R (R (R Z4741 u12 12) u76 76) u78 78),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5033 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,Z5711,Z2055,Z2055⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4809 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1349 28),(R Z5222 u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨Z3501,Z7383,Z3501,Z3501⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4878 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5438 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,Z6798,Z2439,Z2439⟩,⟨Z3778,Z7552,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4096 u78 78),Z7788,(R u1 Z36 1)⟩,⟨Z999,(R Z4977 u78 78),Z999,Z999⟩,⟨Z1919,(R Z5631 u96 96),Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z6953,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4757 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1195,(R Z5052 u78 78),Z1195,Z1195⟩,⟨(R u57 Z2099 57),Z5736,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,(R Z7169 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z493,(R (R (R Z4829 u12 12) u76 76) u96 96),Z493,Z493⟩,⟨(R u28 Z1403 28),Z5274,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2291 u76 76),Z5847,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3550,Z7455,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4895 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5469,Z1723,Z1723⟩,⟨Z2487,Z6830,Z2487,Z2487⟩,⟨Z3824,Z7607,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4372 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R (R Z4994 u78 78) u100 100),Z1047,Z1047⟩,⟨(R Z1973 u118 118),(R Z5658 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2839,Z7006,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4775 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1230 u96 96),(R Z5117 u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2166,Z5770,Z2166,Z2166⟩,⟨Z3382,Z7262,Z3382,Z3382⟩⟩,⟨⟨Z615,(R (R (R Z4845 u12 12) u76 76) u100 100),Z615,Z615⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨(R Z2347 u125 125),Z6716,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3620,Z7475,Z3620,Z3620⟩⟩,⟨⟨Z892,(R Z4912 u78 78),Z892,Z892⟩,⟨Z1763,Z5498,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3862,Z7654,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4548,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5013 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5688 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7059,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4793 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),Z5165,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z5791,Z2216,Z2216⟩,⟨Z3441,Z7301,Z3441,Z3441⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4861 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1578,Z5398,Z1578,Z1578⟩,⟨Z2406,Z6759,Z2406,Z2406⟩,⟨Z3689,Z7513,Z3689,Z3689⟩⟩,⟨⟨Z916,(R Z4930 u78 78),Z916,Z916⟩,⟨(R Z1814 u100 100),Z5550,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,⟨(R (R Z3990 u12 12) u76 76),Z7705,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u12 12) u76 76),Z7773,(R u65 Z23 65)⟩,⟨Z970,(R Z4958 u78 78),Z970,Z970⟩,⟨Z1894,(R Z5611 u96 96),Z1894,Z1894⟩,⟨(R u116 Z2703 116),Z6926,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z286,(R (R (R Z4745 u12 12) u76 76) u78 78),Z286,Z286⟩,⟨(R u7 Z1146 7),(R Z5037 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5715,Z2070,Z2070⟩,⟨(R (R Z3234 u61 61) u64 64),Z7140,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R (R Z4813 u12 12) u76 76) u96 96),Z459,Z459⟩,⟨Z1381,(R Z5240 u96 96),Z1381,Z1381⟩,⟨Z2248,Z5830,Z2248,Z2248⟩,⟨Z3517,Z7398,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R Z4883 u12 12) u76 76),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5447 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),Z6802,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3784,Z7572,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R Z7795 u119 119),(R u1 Z40 1)⟩,⟨(R u116 Z1006 116),(R (R Z4981 u78 78) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1923,(R Z5635 u96 96),Z1923,Z1923⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6976,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4761 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5061 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z5750,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,Z7209,Z3335,Z3335⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4833 u12 12) u76 76) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1412 28),Z5292,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2295,Z5851,Z2295,Z2295⟩,⟨Z3589,(R Z7460 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4899 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R (R Z2503 u110 110) u128 128),Z6834,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3828,Z7614,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4423 u96 96) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z5001 u78 78) u100 100),Z1070,Z1070⟩,⟨Z1977,(R Z5665 u100 100),Z1977,Z1977⟩,⟨Z2851,Z7018,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4781 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1234 u96 96),(R Z5134 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5777,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3388,Z7268,Z3388,Z3388⟩⟩,⟨⟨Z625,(R (R Z4849 u12 12) u76 76),Z625,Z625⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5377,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6732,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3644,Z7480,Z3644,Z3644⟩⟩,⟨⟨Z902,(R Z4916 u78 78),Z902,Z902⟩,⟨Z1771,(R Z5511 u96 96),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6863,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3880,Z7673,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4668,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u94 Z1107 94),(R Z5017 u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2021 71),(R Z5692 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7064,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,(R (R Z4797 u12 12) u76 76),Z386,Z386⟩,⟨(R u28 Z1291 28),Z5174,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨Z3447,Z7314,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4865 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5407,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2417,Z6780,Z2417,Z2417⟩,⟨Z3712,Z7517,Z3712,Z3712⟩⟩,⟨⟨Z941,(R Z4937 u78 78),Z941,Z941⟩,⟨Z1819,Z5576,Z1819,Z1819⟩,⟨Z2632,Z6892,Z2632,Z2632⟩,⟨(R (R (R Z4000 u12 12) u76 76) u96 96),Z7709,(R (R (R Z4000 u12 12) u76 76) u96 96),(R (R (R Z4000 u12 12) u76 76) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36433 ok36433)
