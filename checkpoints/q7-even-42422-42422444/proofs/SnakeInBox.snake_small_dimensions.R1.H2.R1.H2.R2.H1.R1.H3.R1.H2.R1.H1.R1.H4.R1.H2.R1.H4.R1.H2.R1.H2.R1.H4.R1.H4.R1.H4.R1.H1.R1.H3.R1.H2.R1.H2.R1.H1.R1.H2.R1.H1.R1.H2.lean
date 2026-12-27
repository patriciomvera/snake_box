import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s24915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562176995392) (lf 57349) (lf 57349)) (node (lf 58827831877675) (lf 1116991671688364084) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 134704670638136) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211025) (lf 8781415882289246978086) (lf 7584211025) (lf 7584211025))) (node (node (lf 614411) (lf 8456634379) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 1026926274868150330) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531272257522516036) (lf 7969741112153366380552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 14295670931) (lf 1035933474257109032) (lf 14295670931) (lf 14295670931)) (node (lf 69823350956087) (lf 1026930674659786824) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762043081) (lf 7969876222341210996748) (lf 136903762043081) (lf 136903762043081)) (lf 3162439)) (node (node (lf 6510092321) (lf 819749698637578284) (lf 6510092321) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 123153758896224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 792723697592205344) (lf 1876069) (lf 1876069)) (lf 98965375057960))) (node (node (node (lf 1335431) (lf 109960491827272) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 7896071254737473241142) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7674728331454972461094) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 8265042150715703230492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 169328347856932) (lf 125352782102586) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 909801896486043656) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 819742003734659206) (lf 1008918473160097832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953567408) (lf 1035940071998275660) (lf 12953567408) (lf 12953567408)) (node (lf 120960373571738) (lf 6272631657866327261206) (lf 120960373571738) (lf 120960373571738)) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 954857686519414828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1117019159881777254) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 118753161838624) (lf 61029808136231) (lf 61029808136231)) (lf 125353654517800))) (node (node (node (lf 9463472261) (lf 117656804786262) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 918834387058524214) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 7969669054559328321544) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 936845484885475376) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 1035922479140667432) (lf 1695879) (lf 1695879)) (node (lf 1107989974220161190) (lf 8412724209487914467392) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976533143) (lf 8191246156226359771144) (lf 122609976533143) (lf 122609976533143)) (lf 3408169)) (node (node (lf 1269787) (lf 117656200593448) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1035944469642133588) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357932668928030) (lf 8781415873493153955862) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457381)) (node (node (lf 810742502000967812) (lf 8412535051706494795828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270279) (lf 134699570102284) (lf 14564270279) (lf 14564270279)) (node (lf 16711999689) (lf 6272640672762163413028) (lf 16711999689) (lf 16711999689)) (lf 900818890580885556))) (node (node (node (lf 1237127) (lf 126453166194790) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 8486529194683838267446) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 6272631650169745866760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16376496348) (lf 972885277557686328) (lf 16376496348) (lf 16376496348))) (node (node (lf 11879456909) (lf 864791188308672552) (lf 11879456909) (lf 11879456909)) (node (lf 4362543157) (lf 9150503904843137646664) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 7674521151578461880332) (lf 5973401673) (lf 5973401673)) (lf 3522869)) (node (node (lf 2214846487) (lf 8456585256) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 1035945569556414550) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 7305793441184017317910) (lf 123710025179345) (lf 123710025179345)) (lf 3391859)) (node (node (lf 1035927981531652230) (lf 8412670159695316156468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198019) (lf 1103490771497566246) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 882795691481956388) (lf 1957999) (lf 1957999)) (lf 1116992772475125814)))) (node (node (node (node (lf 286731) (lf 954873081225707592) (lf 286731) (lf 286731)) (node (lf 95669055742090) (lf 900819985864540214) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707800064226900869260) (lf 1103496271203270726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 855775192826708006) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 136348771008632) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 918844280247222330) (lf 3959873587) (lf 3959873587)) (node (lf 14564368595) (lf 765686707202113544) (lf 14564368595) (lf 14564368595)) (node (lf 3293449) (lf 8781623061066245931070) (lf 3293449) (lf 3293449))) (node (node (lf 14295670917) (lf 918844280247222312) (lf 14295670917) (lf 14295670917)) (node (lf 106115691372703) (lf 109958679838792) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930377) (lf 8781650055176219508748) (lf 136904298930377) (lf 136904298930377)) (lf 3342663)) (node (node (lf 2886000675) (lf 8265006130714777223212) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1035953265735155812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 972867685371379744) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 109960223064104))) (node (node (node (lf 1597579) (lf 1026932871938015243) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 864791191529979958) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 7305541231908302716936) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 792726996664057898) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647215) (lf 1008892086894460956) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 8456634426) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1071931485487300616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277083)) (node (node (lf 7896026205551422750854) (lf 112157702848552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581232) (lf 1117004866230616140) (lf 1581232) (lf 1581232)) (node (lf 1810637) (lf 7969732112650693017622) (lf 1810637) (lf 1810637)) (lf 3539285)) (node (node (lf 55528894308389) (lf 8412724198492798189612) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 136347898544240) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 972881979022753824) (lf 15504007367) (lf 15504007367)) (lf 9329049640))) (node (node (node (lf 1155205) (lf 1035951068658057312) (lf 1155205) (lf 1155205)) (node (lf 7449468971) (lf 954863183674900534) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 7969687068957837836296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 7969849220534656024624) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842271574581133446) (lf 94566456066088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 1008911878103760960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 8191291192222633558024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375405)) (node (node (lf 10671595675) (lf 123152819290152) (lf 10671595675) (lf 10671595675)) (node (lf 1613893) (lf 1117009263874359380) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 855766396733685782) (lf 15101321375) (lf 15101321375)) (lf 3408231)) (node (node (lf 8412526040113556504708) (lf 98964502691892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 16442130464) (lf 14564270277) (lf 14564270277)) (node (lf 15436906696) (lf 7453232293481722200100) (lf 15436906696) (lf 15436906696)) (lf 98965375500340))) (node (node (node (lf 4899086345) (lf 1117019160754192486) (lf 4899086345) (lf 4899086345)) (node (lf 35737416605737) (lf 1035927977370370102) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (node (lf 1040481) (lf 936857579513495608) (lf 1040481) (lf 1040481))) (node (node (lf 14027202705) (lf 1008906378532012072) (lf 14027202705) (lf 14027202705)) (node (lf 4362543145) (lf 954873079279550536) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 8781388846397831544844) (lf 6510288981) (lf 6510288981)) (lf 3277113)) (node (node (lf 4228112411) (lf 7084360466799689891884) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 117656200757334) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095056) (lf 8191237156723686408214) (lf 123709958095056) (lf 123709958095056)) (lf 3449251)) (node (node (lf 22542605918217) (lf 963869283820683316) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 1103512761730449446) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 999889283538419748) (lf 62129856897071) (lf 62129856897071)) (lf 116553870163979)))) (node (node (node (node (lf 548899) (lf 1008916274136809479) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1008906378532044854) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1103496271471706186) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 936839987327336486) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 85769423487004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 112157300195386) (lf 12148170899) (lf 12148170899)) (node (lf 14564368581) (lf 8781415865796572561416) (lf 14564368581) (lf 14564368581)) (node (lf 3244301) (lf 7969903274725300846660) (lf 3244301) (lf 3244301))) (node (node (lf 116560313335940) (lf 1026930672914726952) (lf 116560313335940) (lf 116560313335940)) (node (lf 105565935485086) (lf 109959619412040) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454570696) (lf 747680004065984534) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3342667)) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 125352782151780) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789605) (lf 999890383049900064) (lf 15369789605) (lf 15369789605)) (lf 116557292929064))) (node (node (node (lf 7158066364012550996100) (lf 112157702848523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 8265042165009354391606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 6051207670890045292552) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 972870983906426922) (lf 2007221) (lf 2007221))) (node (node (lf 1302673) (lf 1116978477951549468) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 900825487046672448) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 7305793433487435923464) (lf 122610110881991) (lf 122610110881991)) (lf 3277089)) (node (node (lf 3825393673) (lf 1026937269984591912) (lf 3825393673) (lf 3825393673)) (node (lf 5033746499) (lf 963886876006727764) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 747680005273993238) (lf 15101304989) (lf 15101304989)) (lf 3244383)) (node (node (lf 88255274414891845003001860) (lf 9150611975841031946284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852041) (lf 134699301666824) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 999906875724562464) (lf 16040911015) (lf 16040911015)) (lf 9329164328))) (node (node (node (lf 1613957) (lf 1117015860944044043) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 963870383332311094) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 855758700152094728) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 891817184522125368) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957261) (lf 954862082686615592) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 1035933474928508992) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 6051207673089068548108) (lf 53332287348821) (lf 53332287348821)) (lf 3522861)) (node (node (lf 18143888236557) (lf 125351439925288) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8412724221582542372950) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 936831191234314262) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3441003)) (node (node (lf 30239724216359) (lf 864790092957876276) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 1103489671851704356) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076604459) (lf 765702100364902436) (lf 61030076604459) (lf 61030076604459)) (lf 98964502642699))) (node (node (node (lf 900799099506311300) (lf 9329049706) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 1116992771199991862) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 8781388844198808289288) (lf 14295916739) (lf 14295916739)) (node (lf 991297) (lf 936859778536783928) (lf 991297) (lf 991297))) (node (node (lf 1466515) (lf 100064014286888) (lf 1466515) (lf 1466515)) (node (lf 94300641436780481776877608) (lf 8265105225299742343240) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510288969) (lf 792710503989641228) (lf 6510288969) (lf 6510288969)) (lf 3506491)) (node (node (lf 12819095707) (lf 8264952087519248678956) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1026943867859796064) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 7674755344256643710998) (lf 7181475939) (lf 7181475939)) (lf 3416479)) (node (node (lf 31339370061861) (lf 1008905281033994292) (lf 31339370061861) (lf 31339370061861)) (node (lf 1495237412451287052) (lf 1103490772168654896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291503) (lf 7674737337554715590692) (lf 69826438291503) (lf 69826438291503)) (lf 9329000506)))) (node (node (node (node (lf 1204357) (lf 1035937874518523976) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 1116992771199549494) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 5534653800828964536328) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 7305766428382346068006) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 819740901605031964) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 117656200593466) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 7969786148149640167432) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162383) (lf 8191291226307494019142) (lf 3162383) (lf 3162383))) (node (node (lf 5838725143) (lf 1117002666804314152) (lf 5838725143) (lf 5838725143)) (node (lf 35738356228145) (lf 1008918474234003532) (lf 35738356228145) (lf 35738356228145)) (node (lf 14966939803) (lf 936831191234117654) (lf 14966939803) (lf 14966939803)) (lf 3211601)) (node (node (lf 12013854883) (lf 900814490990870572) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1117019159479009382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369543845) (lf 107756703383584) (lf 15369543845) (lf 15369543845)) (lf 123151745089547))) (node (node (node (lf 4630585349) (lf 116555749425163) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 7822338321638029361206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 7010438362724686807048) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 855780690384846896) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 954857684640038952) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 954868681635692608) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 8191237149027105013768) (lf 119311441649815) (lf 119311441649815)) (lf 3326245)) (node (node (lf 5972959241) (lf 116556688949288) (lf 5972959241) (lf 5972959241)) (node (lf 14161584323) (lf 1008922872280514644) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 7969741119849947774998) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 99517413499013) (lf 1116987273641852972) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512069) (lf 1103496267042521096) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 999907975236206624) (lf 135805189808295) (lf 135805189808295)) (lf 94565113888779))) (node (node (node (lf 188423) (lf 125351842578443) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 972852292208558088) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905708437720) (lf 1071961172301299768) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 98963563118632) (lf 3288604689) (lf 3288604689)) (node (lf 3825655849) (lf 1116998268758130752) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348809) (lf 675616913677795340) (lf 53332287348809) (lf 53332287348809)) (lf 3391797)) (node (node (lf 14832345229) (lf 126450951569448) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 1008923972731666518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332689952801) (lf 7231979443291280621590) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 127005875298467) (lf 900818889037381684) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 1103512761596231716) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906676941) (lf 7674638258362913259556) (lf 15906676941) (lf 15906676941)) (lf 1008906378532012043))) (node (node (node (lf 109960827576452) (lf 136348502524016) (lf 109960827576452) (lf 109960827576452)) (node (lf 864788446912544912) (lf 918839882200645690) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 7231871349203642138632) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 1071971067906097208) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 918839882200645672) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1008916275210747976) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 119311441764553) (lf 891789696731381772) (lf 119311441764553) (lf 119311441764553)) (lf 3178821)) (node (node (lf 14966841503) (lf 819749694074175532) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 1035951067114553440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 747682203089240090) (lf 15369789603) (lf 15369789603)) (lf 900805696441352220)) (node (node (lf 10920724719606218145828) (lf 1035926877858742324) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 121510062301381) (lf 134703328297016) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407076245678) (lf 8781587017975575740452) (lf 131407076245678) (lf 131407076245678)) (lf 1026926277485690944))))) (node (node (node (node (node (lf 155653) (lf 105561572507659) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 98964503134260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 134705073340472) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210993) (lf 792724797640802342) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155211) (lf 9329164400) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1035933474257109050) (lf 1466419) (lf 1466419)) (node (lf 186922882998354) (lf 8191102041038283653128) (lf 186922882998354) (lf 186922882998354)) (node (lf 3178761) (lf 7969876249829001691198) (lf 3178761) (lf 3178761))) (node (node (lf 12147990661) (lf 105560632983592) (lf 12147990661) (lf 12147990661)) (node (lf 69823216705591) (lf 1035937872572366920) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622493385) (lf 8781532961585907662860) (lf 123709622493385) (lf 123709622493385)) (lf 3211591)) (node (node (lf 87046201075363972919820304) (lf 864785690750566444) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 1117015860944175200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848542276) (lf 90163711868960) (lf 195719848542276) (lf 195719848542276)) (lf 100064618266664))) (node (node (node (lf 1597575) (lf 109960223506504) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 8265006136212335362102) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7969876236634862157862) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 900805694897848348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328549208100) (lf 126451354222650) (lf 169328549208100) (lf 169328549208100)) (node (lf 52232641372183) (lf 936823494652919816) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 963857191810515078) (lf 1026932871938015272) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581246) (lf 1035940072937799756) (lf 1581246) (lf 1581246)) (node (lf 122059885199514) (lf 6493992586751244533782) (lf 122059885199514) (lf 122059885199514)) (lf 3424597)) (node (node (lf 1351717) (lf 8412679162496524402732) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 136347495825514) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219142) (lf 122052099375136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 126453166161960))) (node (node (node (lf 1122437) (lf 117656804900950) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 918834387998048310) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 8191029983444245594120) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 972874282441310256) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 94565113888808) (lf 1433759) (lf 1433759)) (node (lf 1107989974220161174) (lf 8486511185782886891584) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 8781541966586139164680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457321)) (node (node (lf 85231410240267290920763402) (lf 1026943867054456872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1035944470044786772) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424395685918) (lf 792716001547780118) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506533)) (node (node (lf 1026919682631049378) (lf 819754095744565300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512009) (lf 1103496267310956556) (lf 13490512009) (lf 13490512009)) (node (lf 16711983305) (lf 6494001601647080685604) (lf 16711983305) (lf 16711983305)) (lf 954862082686615563))) (node (node (node (lf 1368199) (lf 126452897808486) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 1026920778115612726) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 6493992579054663139336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438225983) (lf 999906875724562488) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940557) (lf 900819985864507432) (lf 14026940557) (lf 14026940557)) (node (lf 3825639465) (lf 918844283602698312) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 8781325796003048243212) (lf 8120901719) (lf 8120901719)) (lf 3359031)) (node (node (lf 4228128799) (lf 136347495825448) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 1035945570495938646) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 7453367393773962166294) (lf 123709890961617) (lf 123709890961617)) (lf 3506547)) (node (node (lf 8486322024707295297670) (lf 954862084565925940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 1103492970520854566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929895) (lf 891802890870915108) (lf 62129856929895) (lf 62129856929895)) (lf 100064618856502)))) (node (node (node (node (lf 548875) (lf 954873081494143048) (lf 548875) (lf 548875)) (node (lf 94569476931722) (lf 918834384642457654) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 1103500669249847366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 882796790993584166) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 864776894657396764) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 109958679560250) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 7674611221371986198536) (lf 14295916741) (lf 14295916741)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 98966516678788) (lf 954873077803057192) (lf 98966516678788) (lf 98966516678788)) (node (lf 864796144030826654) (lf 1117002666804592712) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008925627905638600) (lf 6125012669280108625942) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3408201)) (node (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 1035953266137808996) (lf 127008023060679) (lf 127008023060679)) (node (lf 195719848296484) (lf 91263223513120) (lf 195719848296484) (lf 195719848296484)) (lf 109960491499560))) (node (node (node (lf 1335443) (lf 1026932874555457612) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 9150449851752004452406) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 7453115184498247565320) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 855777391849963562) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 8486529180390187106332) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638441930791) (lf 136347898544186) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 7231979435594699227144) (lf 122610110882003) (lf 122610110882003)) (lf 3440925)) (node (node (lf 2214780937) (lf 112158642372648) (lf 2214780937) (lf 2214780937)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 1810589) (lf 8781388851895389683734) (lf 1810589) (lf 1810589)) (lf 3359063)) (node (node (lf 55528894341157) (lf 9150593961442522431532) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 1103472077786349576) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 891820483057057824) (lf 15504007335) (lf 15504007335)) (lf 136348770959400))) (node (node (node (lf 11074117765) (lf 123154362925152) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 954863184077553718) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 738665108095631368) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 7305793455477668479024) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 819754091852234792) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1026926275673751616) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 8781587002582412951560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440941)) (node (node (lf 10537361555) (lf 1117015860944044072) (lf 10537361555) (lf 10537361555)) (node (lf 46734412161093) (lf 1117009263874408532) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025162959) (lf 882787994900561942) (lf 123710025162959) (lf 123710025162959)) (lf 3424615)) (node (node (lf 1026919682631049348) (lf 8265006135112823734324) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502109321) (lf 1103473179177041956) (lf 119310502109321) (lf 119310502109321)) (node (lf 136354878750920) (lf 7674593222366639472676) (lf 136354878750920) (lf 136354878750920)) (lf 98963563118603))) (node (node (node (lf 4899282953) (lf 126452293746699) (lf 4899282953) (lf 4899282953)) (node (lf 62125695672361) (lf 1035927978309894198) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 7674584199774221926408) (lf 5839167571) (lf 5839167571)) (node (lf 1040449) (lf 972886377069330488) (lf 1040449) (lf 1040449))) (node (node (lf 1204243) (lf 1026920777309929512) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 954873079682203720) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865737) (lf 747674507715854348) (lf 66526426865737) (lf 66526426865737)) (lf 3359035)) (node (node (lf 6375596059) (lf 7379508371979579588652) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1117010363386036310) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958062288) (lf 7674737329858134196246) (lf 123709958062288) (lf 123709958062288)) (lf 3539321)) (node (node (lf 31339370061863) (lf 8412724202890844700724) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336231399437) (lf 1103478677137915946) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 1071946878650089508) (lf 69826572574767) (lf 69826572574767)) (lf 117657073008698)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008916276754251848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1026920777309962294) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103512764146368586) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 972868784883171366) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017446539126980612) (lf 7084324429206577840156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 112157702848570) (lf 12282388643) (lf 12282388643)) (node (lf 14832804037) (lf 792708304966385672) (lf 14832804037) (lf 14832804037)) (node (lf 3260685) (lf 7969930296323065118788) (lf 3260685) (lf 3260685))) (node (node (lf 954862087519223940) (lf 1035937872303685672) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 864796144030826654) (lf 1117002667207360584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454554312) (lf 82467130441750) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375437)) (node (node (lf 12013838499) (lf 864785694911365164) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 1117018059967430756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 96760781733920) (lf 125909316706469) (lf 125909316706469)) (lf 116557561364520))) (node (node (node (lf 1089541) (lf 112159515082828) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 900819988549009462) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 6124994647185017716744) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 1071950177184972842) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 864785690750451752) (lf 1433745) (lf 1433745)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 7453367386077380771848) (lf 135804653084887) (lf 135804653084887)) (lf 3195173)) (node (node (lf 5972877321) (lf 116555346772008) (lf 5972877321) (lf 5972877321)) (node (lf 6644359235) (lf 9150548947436481200212) (lf 6644359235) (lf 6644359235)) (node (lf 14832804045) (lf 7010510428015306260502) (lf 14832804045) (lf 14832804045)) (lf 3277151)) (node (node (lf 99517413499043) (lf 1026915281496997932) (lf 99517413499043) (lf 99517413499043)) (node (lf 12101460473106039078920) (lf 1103489669972656136) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781959) (lf 1071964470836232224) (lf 16577781959) (lf 16577781959)) (lf 900814492534374444))) (node (node (node (lf 13221798021) (lf 1117015862219309152) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 9150548930943806783542) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 882780298318970888) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 936853181466918968) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 963869282075574312) (lf 2214731785) (lf 2214731785)) (node (lf 35737953558569) (lf 1035933475868033088) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 6124994649384040972300) (lf 48934106603593) (lf 48934106603593)) (lf 3211569)) (node (node (lf 156132597514252) (lf 125351842578472) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042021381) (lf 1008923971389489238) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 972859988790149142) (lf 1843297) (lf 1843297)) (lf 3457387)) (node (node (lf 56628540153895) (lf 7527172400960118521908) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399305) (lf 1103490771363348516) (lf 14027399305) (lf 14027399305)) (node (lf 1630363545429098538) (lf 7674611236765148987428) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064886734902))) (node (node (node (lf 900799099506311300) (lf 136348770959466) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494649641645491191824) (lf 100064014762038) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 6272640657369000624136) (lf 14295916691) (lf 14295916691)) (node (lf 925793) (lf 1071967769371164728) (lf 925793) (lf 925793))) (node (node (lf 1728659) (lf 105557411708968) (lf 1728659) (lf 1728659)) (node (lf 34638576050203) (lf 963880278936961096) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 8781442889593360089100) (lf 8120967257) (lf 8120967257)) (lf 3211583)) (node (node (lf 14966579355) (lf 810742498443296812) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 9150612004428334268512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 7969930271034297679894) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 26940786647049) (lf 1026919678603984948) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 1103496269726875696) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332299202606) (lf 7969885242734605287460) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9329049658)))) (node (node (node (node (lf 1335429) (lf 109960491778120) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458380) (lf 7379562420672666271798) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 630578716770140168) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7969849215037097885734) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 8486367050803601473564) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387139475112869924) (lf 123152819290170) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106587159) (lf 855758700152291336) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 8191327255104513048646) (lf 3211535) (lf 3211535))) (node (node (lf 5838921751) (lf 109959619084328) (lf 5838921751) (lf 5838921751)) (node (lf 35738356228129) (lf 9150593979034708475980) (lf 35738356228129) (lf 35738356228129)) (node (lf 122060556353738) (lf 972859988789952534) (lf 122060556353738) (lf 122060556353738)) (lf 3244369)) (node (node (lf 15235080355) (lf 900814491930394668) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 126452293779558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 108856349229088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 123154631229480))) (node (node (node (lf 2483134469) (lf 116557561593940) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 8265060179407863906358) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7231799291609604079624) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 882802288551723056) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 963864884028997672) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 954868682575216704) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 7453376393276635529224) (lf 135804250415255) (lf 135804250415255)) (lf 3162407)) (node (node (lf 5973155873) (lf 1008923970718318632) (lf 5973155873) (lf 5973155873)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701911) (lf 8781397859094644441110) (lf 69825498701911) (lf 69825498701911)) (lf 3375461)) (node (node (lf 125906229502117) (lf 94566456623148) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1103500665089097736) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 1071965570347876384) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116987274916986924))) (node (node (node (lf 319495) (lf 125353654616164) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 1008906379203444790) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 999873890375434248) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 891820483057057848) (lf 2007277) (lf 2007277))) (node (node (lf 5436088337) (lf 1116991671687872552) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136297) (lf 105561572900928) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 7010438364923710062604) (lf 66526963769431) (lf 66526963769431)) (lf 3424565)) (node (node (lf 120956816408716) (lf 126451354222632) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681115943859833552900) (lf 1026938370301657174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332287299617) (lf 7674701301061115166742) (lf 53332287299617) (lf 53332287299617)) (lf 3309935)) (node (node (lf 819750800901554310) (lf 900818889976905780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1103478676869480486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 7969786163542802956324) (lf 15906676909) (lf 15906676909)) (lf 100064887128118))) (node (node (node (lf 106507) (lf 136347495825419) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 954868679756480570) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 7305658325498614562824) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 999917870841004088) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 963875879145439272) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 909804095509299212) (lf 136903762043093) (lf 136903762043093)) (lf 3195205)) (node (node (lf 6509830175) (lf 7084369473998944649260) (lf 6509830175) (lf 6509830175)) (node (lf 8412670172895966150788) (lf 1035951068054077536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 747682204297248794) (lf 15504007363) (lf 15504007363)) (lf 85770362912779)) (node (node (lf 10920724719606218129416) (lf 1035926878798266420) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130306155323589) (lf 134703462531128) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040706222) (lf 8781623046772594769956) (lf 16040706222) (lf 16040706222)) (lf 105562176880704))))) (node (node (node (node (node (lf 286725) (lf 918844284206678088) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1116991672091082804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 1103500669115629636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 7305703377987562766374) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 136348502573176) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 105560632983610) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647172) (lf 8781397851398063046664) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211529) (lf 7969885257028256448574) (lf 3211529) (lf 3211529))) (node (node (lf 14295474309) (lf 1116998268757737512) (lf 14295474309) (lf 14295474309)) (node (lf 96114251522628260181950494) (lf 1035937872975020104) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904298930389) (lf 8781541968785162420236) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 2617548835) (lf 94566456180780) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 123153758945376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 195719848542244) (lf 891802890870751264) (lf 195719848542244) (lf 195719848542244)) (lf 100064886702120))) (node (node (node (lf 1204363) (lf 954875280517398604) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 8412580088802280210486) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 630578718380752904) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 8486511165991677591580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170917) (lf 126452293746746) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 972852292208754696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522841)) (node (node (lf 963870385950048390) (lf 1035940071326973992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953567408) (lf 1117004865827897420) (lf 12953567408) (lf 12953567408)) (node (lf 1843421) (lf 738672806019235862) (lf 1843421) (lf 1843421)) (lf 3473749)) (node (node (lf 29140078370853) (lf 963864885774172204) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 8456634474) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012121219110) (lf 130849266139168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9329000488))) (node (node (node (lf 11074084997) (lf 117657073336406) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 8412670160794827784246) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 8781325793804024987656) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 999895880608186416) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 94565516541992) (lf 1695903) (lf 1695903)) (node (lf 1107986125593821334) (lf 1008911877164236864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191327264458147414166) (lf 7674755336560062316552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195179)) (node (node (lf 10404098780955983101962) (lf 1035951066443415592) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 1035944470984310868) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 7010555464011580047382) (lf 15101321431) (lf 15101321431)) (lf 3539301)) (node (node (lf 1026915284114751620) (lf 819754096684089396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 1103512759985618956) (lf 14027399365) (lf 14027399365)) (node (lf 136354878750920) (lf 747687701855387684) (lf 136354878750920) (lf 136354878750920)) (lf 963869282075574283))) (node (node (node (lf 1630343) (lf 126451354222603) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1026920779055136822) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 738665109437841416) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040505) (lf 1071964470836232248) (lf 1040505) (lf 1040505))) (node (node (lf 11879456905) (lf 954863182198259752) (lf 11879456905) (lf 11879456905)) (node (lf 66524279119913) (lf 7896161336625625464904) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287332425) (lf 76969572302860) (lf 53332287332425) (lf 53332287332425)) (lf 3408183)) (node (node (lf 6375612447) (lf 8456634408) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 117655261233238) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764496) (lf 7674728322658879438870) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619)) (node (node (lf 26940786663461) (lf 954862085505450036) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1103496269055787046) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 936838887815708708) (lf 69826572574827) (lf 69826572574827)) (lf 100064014286859)))) (node (node (node (node (lf 286739) (lf 963880277192015879) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 954863182198292534) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 1103503967784779846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 891803990382542886) (lf 811091) (lf 811091))) (node (node (lf 42334217805837) (lf 1008892084880736284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 109959619084346) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 7969759126551875895304) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 7969885260326791331908) (lf 3178765) (lf 3178765))) (node (node (lf 116558702723204) (lf 963880277192015912) (lf 116558702723204) (lf 116558702723204)) (node (lf 105565935550638) (lf 109959619362888) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117015867454570708) (lf 693636809745448982) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162443)) (node (node (lf 6644097059) (lf 8486367059599694495788) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 1035953267077333092) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676963) (lf 891803990382395424) (lf 15906676963) (lf 15906676963)) (lf 112155286634507))) (node (node (node (lf 1597587) (lf 112157300195339) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 864791192469504054) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 7674476113383164837896) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 882798990016839722) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 1035913683719208988) (lf 1187979) (lf 1187979)) (node (lf 34638441930775) (lf 8412616123096857378880) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748167) (lf 7305766411889671651336) (lf 119311441748167) (lf 119311441748167)) (lf 3490077)) (node (node (lf 3825475607) (lf 963886874261880872) (lf 3825475607) (lf 3825475607)) (node (lf 4765294659) (lf 8412679184486756958292) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 6272640665065582018582) (lf 15101305045) (lf 15101305045)) (lf 3490135)) (node (node (lf 88253503491431971867082756) (lf 8486529189186280128556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 1103473177297993736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 936856480001851424) (lf 16577847527) (lf 16577847527)) (lf 9060728872))) (node (node (node (lf 13221601413) (lf 123152819290123) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 954863185017077814) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 747672307484590088) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 7969876242132420296752) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 864790088797028392) (lf 2214731789) (lf 2214731789)) (node (lf 31339772813353) (lf 9150611986836148224064) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 8191327221019652587528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457325)) (node (node (lf 711654513434574986) (lf 123153758814248) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 116556689178708) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 891795194289520662) (lf 14967038159) (lf 14967038159)) (lf 3359083)) (node (node (lf 1368103) (lf 8412580087702768582708) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1103478676735262756) (lf 13490495625) (lf 13490495625)) (node (lf 16644882632) (lf 8191102056431446442020) (lf 16644882632) (lf 16644882632)) (lf 98965375549492))) (node (node (node (lf 79791760605864921497911300) (lf 126453166358630) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446957) (lf 100063075188790) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 7969732104954111623176) (lf 14430150867) (lf 14430150867)) (node (lf 991345) (lf 999907975236206648) (lf 991345) (lf 991345))) (node (node (lf 1237139) (lf 100063074762792) (lf 1237139) (lf 1237139)) (node (lf 8120705081) (lf 9150539933640156676168) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 7453232280287582666764) (lf 5973385289) (lf 5973385289)) (lf 3440955)) (node (node (lf 6375596055) (lf 7822230229749414133804) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 117656200806486) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709823844560) (lf 7969885235038023893014) (lf 123709823844560) (lf 123709823844560)) (lf 3187075)) (node (node (lf 26940786663433) (lf 1008905280094470196) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 134701986021424) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 7969849213937586257956) (lf 69826438324327) (lf 69826438324327)) (lf 123154631229498)))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 1035927976698921014) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103512764549021776) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 999890383050047526) (lf 2023669) (lf 2023669))) (node (node (lf 112710479126669) (lf 8264916049926136627228) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 112158642372666) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 7231916385199915925512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 8191327254005001420868) (lf 3293453) (lf 3293453))) (node (node (lf 116560313417860) (lf 109958276907048) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015575691422) (lf 7896161338824648720460) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967005387) (lf 855766396733489174) (lf 14967005387) (lf 14967005387)) (lf 3490125)) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 125352782200932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 972874282441244704) (lf 15906676933) (lf 15906676933)) (lf 117656804573224))) (node (node (node (lf 872488965) (lf 112158642372619) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 9150485880549023481910) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 6493929528659879837704) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7969876238833885413418) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 900814488306286632) (lf 1695889) (lf 1695889)) (node (lf 93696104703966975552176150) (lf 918839885556187200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 7674728314962298044424) (lf 122610110881943) (lf 122610110881943)) (lf 3260709)) (node (node (lf 5973155863) (lf 116555749425192) (lf 5973155863) (lf 5973155863)) (node (lf 13356277955) (lf 963886876946251860) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 7231871356900223533078) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 125905692565667) (lf 1035922479812231212) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 1103490769484300296) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 936857579513495584) (lf 15503777959) (lf 15503777959)) (lf 918828887084204043))) (node (node (node (lf 1105927) (lf 123154363039840) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 963870384271835190) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 891787497707929608) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264353848) (lf 972881979022753848) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3288473609) (lf 1008905279020367912) (lf 3288473609) (lf 3288473609)) (node (lf 4362543159) (lf 105560633327680) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882133) (lf 6272568601973985820684) (lf 66526426882133) (lf 66526426882133)) (lf 3309873)) (node (node (lf 156132798865420) (lf 1117018059967332392) (lf 156132798865420) (lf 156132798865420)) (node (lf 97926090784102505085681668) (lf 1008923971792142422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 999881586957025302) (lf 53332690018385) (lf 53332690018385)) (lf 3506539)) (node (node (lf 88859811084653856798556166) (lf 8265042163909842763828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 1103496268921569316) (lf 14564270217) (lf 14564270217)) (node (lf 1630363545428901930) (lf 792723698129174564) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 900819990092513334))) (node (node (node (lf 109960357789828) (lf 8456585227) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783085) (lf 1116992771602710582) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761491) (lf 6494001586253917896712) (lf 1761491) (lf 1761491)) (node (lf 925761) (lf 972891874627551288) (lf 925761) (lf 925761))) (node (node (lf 10403111059) (lf 7516667944) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 9150548940839411433544) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901705) (lf 855760899175546892) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 12819095703) (lf 9150395803058917769260) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 1026943868799320160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 8191291199919214952470) (lf 15504023779) (lf 15504023779)) (lf 109960223064075)) (node (node (lf 31338833158153) (lf 9150611980239078457396) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 1103500667773452336) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 8781541981979301953572) (lf 16040902862) (lf 16040902862)) (lf 136348770959418)))) (node (node (node (node (lf 1597573) (lf 109960223391816) (lf 1597573) (lf 1597573)) (node (lf 1351104630041640972) (lf 7527136373262611120182) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 6051162634893771505672) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 8781505954281794551846) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 864776897878818844) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328549208114) (lf 123153758814266) (lf 169328549208114) (lf 169328549208114)) (node (lf 52232775721031) (lf 882780298319167496) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 7969930299621600002122) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 954875276826345512) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356162593) (lf 8486529206778466173004) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060556353690) (lf 999881586956828694) (lf 122060556353690) (lf 122060556353690)) (lf 3342673)) (node (node (lf 12013887651) (lf 7896161321232462676012) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1117019159479058534) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 111055640920096) (lf 1892455) (lf 1892455)) (lf 125353386082344))) (node (node (node (lf 4630618117) (lf 1008923973335646294) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 8412634131997808754742) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 7305586267904576503816) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 891809487940681776) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302663) (lf 1008900880973791272) (lf 1302663) (lf 1302663)) (node (lf 135802505322647) (lf 963875880890449984) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 7674737322161552801800) (lf 122609976631495) (lf 122609976631495)) (lf 3309863)) (node (node (lf 5973155849) (lf 117655261069352) (lf 5973155849) (lf 5973155849)) (node (lf 13624729795) (lf 1008922873220038740) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418639) (lf 6494019608349008805910) (lf 69825364418639) (lf 69825364418639)) (lf 3391845)) (node (node (lf 125905692565637) (lf 1116987274044571692) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 1103512759717183496) (lf 119311039013063) (lf 119311039013063)) (node (lf 16711999717) (lf 972891874627551264) (lf 16711999717) (lf 16711999717)) (lf 94566456066059))) (node (node (node (lf 581639) (lf 1117018061242564708) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 1008906379606097974) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 1071931485487104008) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 909834881834975288) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 98964502642728) (lf 5436219409) (lf 5436219409)) (node (lf 8120639543) (lf 1116998269160849472) (lf 8120639543) (lf 8120639543)) (node (lf 6510288983) (lf 7231799293808627335180) (lf 6510288983) (lf 6510288983)) (lf 3473717)) (node (node (lf 1302559) (lf 126452293746728) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 1026938371241181270) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212121) (lf 7969849206241004863510) (lf 123710025212121) (lf 123710025212121)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 8412634130898297126964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 134701314932774) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 8781442902787499622436) (lf 15906480301) (lf 15906480301)) (lf 100064618741814))) (node (node (node (lf 221195) (lf 136348770959472) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 963875879145439290) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 7453232278088559411208) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 1071975465952673848) (lf 3195139) (lf 3195139))) (node (node (lf 12147990675) (lf 1008911876090232872) (lf 12147990675) (lf 12147990675)) (node (lf 35738356244535) (lf 1008916276150272072) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509769) (lf 936825693676175372) (lf 123709622509769) (lf 123709622509769)) (lf 3227973)) (node (node (lf 4362346525) (lf 7822239236948668891180) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172896167501956) (lf 123152819372128) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 7305658335394219212826) (lf 15504007331) (lf 15504007331)) (lf 94560953106443)) (node (node (lf 1400875) (lf 98963563561012) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 134703730999352) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 8781650068370359042084) (lf 131407076245678) (lf 131407076245678)) (lf 105560632983563))))) (node (node (node (node (node (lf 548869) (lf 918844284475113544) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 864791188308705334) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 1103512763743715396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583965233) (lf 7969786164642314584102) (lf 7583965233) (lf 7583965233))) (node (node (lf 1400971) (lf 136347898544139) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 1116998268757737530) (lf 3959857203) (lf 3959857203)) (node (lf 186922882998340) (lf 6494019600652427411464) (lf 186922882998340) (lf 186922882998340)) (node (lf 3227913) (lf 8781541996272953114686) (lf 3227913) (lf 3227913))) (node (node (lf 14295670941) (lf 105561572507688) (lf 14295670941) (lf 14295670941)) (node (lf 106115691372719) (lf 1035937873914544200) (lf 106115691372719) (lf 106115691372719)) (node (lf 136903762026697) (lf 7969930265536739541004) (lf 136903762026697) (lf 136903762026697)) (lf 3293511)) (node (node (lf 2885984291) (lf 7896071249239915102252) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1117015861346893920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 936838887815544864) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 105562444922920))) (node (node (node (lf 1335435) (lf 1008918476045942860) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8486367065097252634678) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7231754255613330292744) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7969930279830390702118) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 1008892085954936860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134152566751396) (lf 136347495825466) (lf 134152566751396) (lf 134152566751396)) (node (lf 103367511432038939215151126) (lf 999873890375630856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163)) (node (node (lf 963870386419851398) (lf 112157300195368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953567408) (lf 112158642667596) (lf 12953567408) (lf 12953567408)) (node (lf 1810645) (lf 7010501420816051503126) (lf 1810645) (lf 1810645)) (lf 3490133)) (node (node (lf 55528357437477) (lf 963864886713696300) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 136347898544234) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 936853181466918944) (lf 16040911075) (lf 16040911075)) (lf 9060614184))) (node (node (node (lf 13221568645) (lf 1026943869403299936) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 8486457137089800208438) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 693629113164054536) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 1071953475719856176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 1116987273641295912) (lf 1695919) (lf 1695919)) (node (lf 1107989974220062870) (lf 9150593972437638709312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 7969930263337716285448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309867)) (node (node (lf 10404224882845128286218) (lf 123152416636968) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8338874188302428700867) (lf 116555749605460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 7969786155846221561878) (lf 15101321423) (lf 15101321423)) (lf 3359079)) (node (node (lf 1026919682161262724) (lf 900818886352912436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 134700241190934) (lf 114912455598217) (lf 114912455598217)) (node (lf 16644882660) (lf 7305658340891777351716) (lf 16644882660) (lf 16644882660)) (lf 1026919680415924276))) (node (node (node (lf 1122313) (lf 126453166243942) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 1035927976967716918) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229187940496) (lf 7231862342004387381256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040497) (lf 909835981346619448) (lf 1040497) (lf 1040497))) (node (node (lf 14026940553) (lf 963870381587218472) (lf 14026940553) (lf 14026940553)) (node (lf 8120639541) (lf 8265096218100487585864) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 738667308461096972) (lf 66526963769429) (lf 66526963769429)) (lf 3424567)) (node (node (lf 2080595991) (lf 136347898544168) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1117010363385987158) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095064) (lf 7969876227838769135638) (lf 123709958095064) (lf 123709958095064)) (lf 3408249)) (node (node (lf 31338833174565) (lf 8412679166894570913844) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 1103500667102363686) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 972867685371543588) (lf 69826572574823) (lf 69826572574823)) (lf 100064887291958)))) (node (node (node (node (lf 548883) (lf 963880280480464968) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 963870381587251254) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1103512763877933126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 909818389160460326) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 85769020833820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 1035940071326974010) (lf 12148170915) (lf 12148170915)) (node (lf 14832836821) (lf 8191120055436793167880) (lf 14832836821) (lf 14832836821)) (node (lf 3195149) (lf 8191246189211708604484) (lf 3195149) (lf 3195149))) (node (node (lf 116560313417874) (lf 1008916274136809512) (lf 116560313417874) (lf 116560313417874)) (node (lf 105565935550622) (lf 1117002666804641864) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117012018962530504) (lf 738672804677025814) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195211)) (node (node (lf 11208532131) (lf 864785693971841068) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 125351842627684) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789637) (lf 972868784883023904) (lf 15369789637) (lf 15369789637)) (lf 112159514787880))) (node (node (node (lf 1597603) (lf 112159515033676) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 7527172402059630149686) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 675614713043927048) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 891806189405798442) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 1035913684658733084) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 900825486107148352) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 7969849198544423469064) (lf 119311441748119) (lf 119311441748119)) (lf 3178785)) (node (node (lf 5972959255) (lf 1008922871206674472) (lf 5972959255) (lf 5972959255)) (node (lf 5033730115) (lf 963886875604074580) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 6494001593950499291158) (lf 15101305037) (lf 15101305037)) (lf 3162463)) (node (node (lf 88255274378863047984037892) (lf 1026915280557473836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 1103478674856214536) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 972885277557686304) (lf 16040911047) (lf 16040911047)) (lf 8456044555))) (node (node (node (lf 1351813) (lf 1117015861950873696) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 8265105215404137693238) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 74770549047304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 882809985133166648) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 900818886352863272) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 1026926276613275712) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 8781650052977196253192) (lf 1777753) (lf 1777753)) (lf 3506477)) (node (node (lf 1286173) (lf 1035953265466703912) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1117009264277127252) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 909809593067438102) (lf 14967038111) (lf 14967038111)) (lf 3391851)) (node (node (lf 30239321546787) (lf 864790092018352180) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335817) (lf 134701180715044) (lf 14564335817) (lf 14564335817)) (node (lf 16644866248) (lf 8781397866791225835556) (lf 16644866248) (lf 16644866248)) (lf 1116991672963498036))) (node (node (node (lf 79174032212100) (lf 7517061131) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446953) (lf 100064014712886) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 8191093033839028895752) (lf 1745107) (lf 1745107)) (node (lf 991329) (lf 1071965570347876408) (lf 991329) (lf 991329))) (node (node (lf 1269907) (lf 1116992771199516712) (lf 1269907) (lf 1269907)) (node (lf 8120639529) (lf 954873080621727816) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 765688906225369100) (lf 8120901717) (lf 8120901717)) (lf 3473723)) (node (node (lf 10671579287) (lf 7896017206044386557996) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 1117010363788755030) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 8191246163922941165590) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 31338833174537) (lf 9150593965840568942644) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495239061920104460) (lf 1103489672657010736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076833839) (lf 8781532974780047196196) (lf 61030076833839) (lf 61030076833839)) (lf 126453166161978)))) (node (node (node (node (lf 1138821) (lf 1026930675532202056) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 100063074795574) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1103512765085892696) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1071947978161717286) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 810733702350274588) (lf 112711552868493) (lf 112711552868493)) (node (lf 819754100241744018) (lf 116556688949306) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 7305703361494888349704) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 7969930297422576746566) (lf 3326221) (lf 3326221))) (node (node (lf 3691175955) (lf 109958679560232) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 8486511192379956658252) (lf 1581121) (lf 1581121)) (node (lf 14967005339) (lf 882787994900365334) (lf 14967005339) (lf 14967005339)) (lf 3178833)) (node (node (lf 11476983971) (lf 7896107278036934131756) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1117018060370149476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 104457765847072) (lf 15906676901) (lf 15906676901)) (lf 123154362794024))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 900819989488533558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 675614714654539784) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 7969930282029413957674) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 918828887084204072) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 8412670166292385923136) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (lf 3309861)) (node (node (lf 3825475593) (lf 1117009263874179112) (lf 3825475593) (lf 3825475593)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 7305658333195195957270) (lf 14832738461) (lf 14832738461)) (lf 3342687)) (node (node (lf 125906229436579) (lf 1035922480751755308) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125765) (lf 1103492968507588616) (lf 119310502125765) (lf 119310502125765)) (node (lf 127008828350631) (lf 972886377069330464) (lf 127008828350631) (lf 127008828350631)) (lf 1026915279751708683))) (node (node (node (lf 73735) (lf 125351439925259) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 936823494652723208) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130777) (lf 999903577189630008) (lf 16712130777) (lf 16712130777))) (node (node (lf 5435957257) (lf 1026919677798285352) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023607) (lf 105561572851776) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973401685) (lf 6493929530858903093260) (lf 5973401685) (lf 5973401685)) (lf 3375413)) (node (node (lf 10537361549) (lf 125352782102568) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 9150593984532266614870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 1071939182068695062) (lf 53332690018337) (lf 53332690018337)) (lf 3539307)) (node (node (lf 88859811120682653817520134) (lf 8412616116499787612212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1103500666968145956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1630361895557480490) (lf 7305703376888051138596) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008906381149601846))) (node (node (node (lf 109960827576454) (lf 9329164394) (lf 109960827576454) (lf 109960827576454)) (node (lf 106114751766673) (lf 900825483422728250) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 747672308692598792) (lf 14430134467) (lf 14430134467)) (node (lf 794689) (lf 999913472794427448) (lf 794689) (lf 794689))) (node (node (lf 12013723795) (lf 900825483422728232) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 963880279876485192) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622509781) (lf 882782497342423052) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 14966579351) (lf 810742499382820908) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 1035951066711900256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 8191327228716233981974) (lf 15369789635) (lf 15369789635)) (lf 85765799510027)) (node (node (lf 31339370061833) (lf 1026919679543509044) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713566560397) (lf 1103512762401538096) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902830) (lf 7969930278730879074340) (lf 16040902830) (lf 16040902830)) (lf 9329164346)))) (node (node (node (node (lf 1204359) (lf 109958679560203) (lf 1204359) (lf 1204359)) (node (lf 1351106279510409228) (lf 7822284278442500816950) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 6124949611188743929864) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7305793449980110340134) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 864776898818342940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869924) (lf 125351842578490) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 891787497708126216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 8781623070961850581072) (lf 3260687) (lf 3260687))) (node (node (lf 118209782210711) (lf 963882476215304232) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953509409) (lf 1026932872340865100) (lf 35737953509409) (lf 35737953509409)) (node (lf 122060556288154) (lf 6125057705276382412822) (lf 122060556288154) (lf 122060556288154)) (lf 3375445)) (node (node (lf 15235113123) (lf 8412670155297269645356) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 126452293828710) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 114354578456608) (lf 56631493189671) (lf 56631493189671)) (lf 125351036780555))) (node (node (node (lf 4630814725) (lf 117657073172566) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 918834386655871030) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 7674521149379438624776) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800631) (lf 909823886718599216) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 1026915279751708712) (lf 1433735) (lf 1433735)) (node (lf 855784546461073558) (lf 963875881829974080) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118211661586583) (lf 7969885227341442498568) (lf 118211661586583) (lf 118211661586583)) (lf 3326247)) (node (node (lf 1261056277933637640) (lf 1117010363385823272) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 14161600707) (lf 9150611997831264501844) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393488019486) (lf 765694403783507990) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424613)) (node (node (lf 125906229436549) (lf 7379517383576880857140) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399367) (lf 1103478675124649996) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 999917870841004064) (lf 15504023753) (lf 15504023753)) (lf 819754097288069172))) (node (node (node (lf 1122439) (lf 125352782102539) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 1008906380545622070) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 6125057697579801018376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941725) (lf 936856480001851448) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 100059450884136) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 918844282260521032) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426882121) (lf 7453160222693544607756) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 2214846491) (lf 7517061160) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 1035945569153761366) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212113) (lf 8781505945485701529622) (lf 123710025212113) (lf 123710025212113)) (lf 3359091)) (node (node (lf 1035927981061849222) (lf 918833287546896436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 1103489671985922086) (lf 13758980291) (lf 13758980291)) (node (lf 130307430383788) (lf 855774093315080228) (lf 130307430383788) (lf 130307430383788)) (lf 100064887177270))) (node (node (node (lf 352267) (lf 9060728944) (lf 352267) (lf 352267)) (node (lf 105564995960976) (lf 1008911876090232890) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1071978764487606328) (lf 3318163) (lf 3318163))) (node (node (lf 14295474323) (lf 1026926274868150312) (lf 14295474323) (lf 14295474323)) (node (lf 69823350956091) (lf 1026930673317609544) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930391) (lf 972854491232010252) (lf 136904298930391) (lf 136904298930391)) (lf 3342661)) (node (node (lf 6509830173) (lf 819749697698054188) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 1117015860944126048) (lf 56630687899719) (lf 56630687899719)) (node (lf 1035953273856082082) (lf 747687700647411744) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 98965106622504)) (node (node (lf 58826892337187) (lf 98964503085108) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510062301325) (lf 134704133701688) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407076245678) (lf 765703199876530214) (lf 131407076245678) (lf 131407076245678)) (lf 1116998270033264704))))))
set_option maxRecDepth 524288 in
private def p24915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a386c7690e7d1a663b686988cf31db433c46f78eda1c32370c6f70dc11b4637b86d08d4b1bdc352472d8e721cb2393c7390e4d1c5639c87148d5b1ce4356474d8eba1d4a3a0c75d0e8119f63b9867c8e8f1dcc3a647378ee61d1a37ac6f50e6d1c7637a871c8dff1bd437f47358e6a1d6a35bc7350d6d1cce3ac87328dd31d6437446b18eb21ac2009c76f00251bee3b786fa8d671dbc35946138ec6184a33ec75f0c25004e33e80128cf319e40094f4780c63d1a32cc6490cb1119e04384669da7013c76940a78106029a051c0830145076e03181da87c702241f141e380c6078a0efc06303bd077603181dc83c3018c0f0420d810e0832103c087040d082604382088417021c105439580ca0e52090c0610241049e030812682530184094407780be01da050c0830141027e041809e814b020c052412580c20492091c0610245166e316859a892b18bc24a407380be01ca153c631054d0536042814c872f01941cb439980ca0e621c9c06507253d4e0438f529d8f0cf47634eb5808a3ad275dc0e71d750bae03182ea9f3b08747cdc6dd0d9b1d74366439b80ca0e6a388c6f50e213e6603d80cf042e00ec0474f2780be3c9a7bfc18f04c2018c7bf4f97831e07127cac38b09913a9e0438ea69f2709742ff4f9180be01140394f8f950a2b6c1818a289f1b285c17f8a728d3f10d42dd40ab8d3e02aa78bc04100be3c5a7c5c0e9085203227c4c0e9085603227c3c68101253e160728f8380c23c9a03cc04700f13e06302844a9eff16c40ee4f7d8e021a0a7bdc057010219fc7b44f798ec21d227bbc39d08c93dd6381870f8ede1c3a548c95b12be17b44b24a8f95222a542f68a8e9ee70eb42244f71816a031c13e4f6f887217ea7b6c0b504fd3da6209805706623da27b5c0571ed30e9c1c14f67886617ea351c6a301553c3605880c304f93abe2ac8eae8d331a6405547719e1a07523b0c7710ec2184a46fc2ff11bd3d9606280c30bf53d8e2ac844e9ec302c4061827e9ebf095479a469b802602ac34d867c8d8f1cd43634f5d81da1d927abc1911ead3d6e06384648ecb01840bb84b502451bf63b286fc9eb3064411a4f1b87920dd2384c6f50e111a0634080aa82870bcc0558f1b02853abe055844f1d5e1a627a4c0871e913d5e043822104153d563328b949e0703b40308f0284070bcc10146eb80c61baa7a9c25104193cf602f8f3c9ea30384114827c9e9f1c7437a86969e9b1b1c39a86949e970384114827895af199c56b4f23810603841148f229e93065c12c820c9e8f094c0ed4f4583f23d0e36e86c38eba1b0a037c05f008601bc07283249e0b02c405e8f268dd7094c78242f7850e0bdc37587730dae0a724fec66713f93ce679c8ba68d431a8405547218ee21c827a0c28705393cfe14382f69e7b03947934f3b8cea2e9279cc66d17493cde143829a9e6b05c418a4f33885a17ea798c42d01911b1613186c506293cbe13185fa8d8b03142fd4205840a02ac34d86c49daf011476b4f2d80be039c1e980768d0f1d943434f1580c23c5276ac05f00863b52795c7730dd53ca606283148d1f1dbc3474f118c263c4439d4f238096027a35ec05b1e511aee0af815101560244340c6990eda1a3233fc70901561a04351467b8d761af433d867f0d061c1c791469d8d3a02aa791cf2300d91c163b287049e5306240ea4aa384022a8a75dc0451d751b4e04782710d1e1dbc3694f27808601ba792c089084e032236ac67f0da93c8e00383828d531d643544f139e261aea790c25f05893c7e3b686ba9e3b013c76c46a78ede1a9a380c76d0e013c6e353869b8ede1a6a78cc31504aa0ca278bc0df00dd3c5607681209e271db43414f118ee61d7a0e5c08703953c3e33f86bc8e9f1dc43a74f0d8d7a02ac33f86a08397096c10441c38386006c0e543cb879601d2785c0b11e1302cc18a4f0780c6097c782c18f03b53c0e0ba812080eb017c03a4f0180c6097c0c781dc9dff007401781c09dfb0c3c77e4071808e01c277ec9bd0cce26e277dc0e504f90c3e332866d13750c3618780c306193be606283109def18bc1b3853309293ba677486ea8cb318bc27d8658833306640cd86289deb1d9c36cc7710db11296320837f09493bce3258ef18c561962777c19300613bb613789ae9dd7012c0e246e38ee61b8a774c7730dad3b9e08d82b28e471da43914ee58a62056a771c71f0e571dcc39546db8ed21b6a770c537012a056a76fc64509ba046c253446784b2081a22fc45f016a119a76ec4d308d6120276dc019005a0dd276cc05f01ca01ba76bc05f1dab0f5403a4ed3854a03c40854ed181da042a767c10b0056071a766c3951d9716a42d986289d9302ec06080308327064c0ca8628898b19342628065085e0e52763c065085e0e4a762c43901913b0e30e8623098d3b0602f806e8e5f1db43974ebf81da043275ec52f081d3aee02f83d300e53ae62ee86609d6f173c2e486470cb13ad602f80e500e53ace02f83cd00e53ac622487011d5f1db438b4ead84ae17f2265c4cb0c3e13121dac42900ca0ed419a839480e3017c07383c700e13aae23b84790c4e186415381bf837e06dc0184ea98a6e1982753c25d04113a963b3873d8ee21cf2751c52f0cc13a8622a845d019111ce238847300610bae0cb825903c50b5e16b82eb11d92c6e22184471635) (q (ReplayFast.packedGroup 6 0x18a423487c90bc615cc7bc47c98f92206c16687df98ee382c1d18e0c8f9b074c3f080b9004e076c7e587cd0fb742bc05d80b90bf21f4c3f08737004e076c7e580b70052021c324839b062a195c3f687db0fbe178c70047ed9a66387470c8e1b0bc6128441f47df810a0c0c1799037108a342c2508d7c8f9b02ec05c85f903a602240438ef10b9214041ea82d90fda37fc6988e170ba2424a39bc7df0f52219c0e987f310b6219c3d48083010e21c42b987370e7640d42c181a3035208dc3e685dd054e20cc3108351069a3bc441d850710411cde43388710ae6190c3d481d30e6e16942f688828fe7020c04385db0fd608d411b87cd04ca068c1668f451e6d1f8605c802703b642bc05d8089010e171c3f585f90fc21f7c3d4886710fa21c416d81d31bfe383c2e88e168fc302e401381db0cda21a43f087ab10e61f3c0e985e3059a385a3f8c5710b0a1fbe81287448fdb353c650812b1b391fae04180870bb606ec11b47d38fe619b43fa87d30ce61fb23e9c025002e425c3e9850502191f4e85387eb21561f4c7e580bb017202dc77886470fde17fc18a87f70fe217b408d8d5f1aae0aac69d50b1a15a1722857c0b9016e02b418a827d064142b6280907099c30224042852b0a3d33768568ce107ce3372856c3e907d63592855c0b9004e076a854c27d0651429e27f9070a14b115c2b650a38e4e1202309c7270c25102e29b840aa0f341e436f50a18cda1994441509f8a06125284ec58521371d0436e5099850a0a7284bc083010a3b927cac64d1f2942562778654a127046c41f50918402174a841c089010a149c8414ee78c8a3b9a847c46b09ae120a846c6450236135c2538ee30905422e041808502b542262419087853a421637087288ee7020c0128017010a1dca841c46f0a413f360418087010a41cc11b4fcb816e3f3243bd001046d1bbe3a686ee90a73f2c42947db8fb60c0c43b50818ae2161283fc0b9015a09f283ec027038941ee3188660a0f31c9c241507788ca102a83ac089010a11d429042b39d9e0aca839c65f02b541c63248ef08cff19fc1c0506f84a641aa48ec931123a0d34485506d833a067c314506b831e07727e9c3351fa541a6040841d0d31419e2ab855b199106b60f481850359419615c8120a0c705c40a650619cc20eb473a505f886e0e6282ec02d208e11cc086505b8cda19945885059a0ae4164333866b15b141665d4867515b9415e33686650ce22b6a829c06120a516262b88588a0ab014c7da505380ca132a801c415074e400c1c3505187620eb46b3504f809e0442826c401204d412e0098684a093014c01850478af641163278628a08705bc07a8128a08312c481fc43507310df6217837ca07b08b4140c0e1014509ee14080b304f540ee12a8314a0730ca47c4856ca06f384c1568d38a06b15bc2c2503388d6134424150318a5a1982817c52d092940b623a851c822b03bc0a6410f822a0064087502b88de3bda814c46f09290df619e839486e70dcc00e837ca04f038c05150258dc20a6a435c6250b352196435866710c9408e390873d0b06183424050218ca20b0a80fc36f0b353ba67748f40a03b17942ea501b8df61c6280cc5790aee00c280bc46f0a35405614382f8a02706441034f0f810201fc2b885d68013016c38387051e1e1a7400481d4a02300640e0500f8a6e3b84064808302b540362948520876f0cd41db83929ef33de42d2500b809a0282182c2f30609402602781c6a00f1a3c38150058706400e7be806ca00318c431681c69fff033c1f5803d0ed13ff61d183a91c9915362a684750a353fee0b780f502993fe62ee840c9fef02d405985fa9d6703940238eb29feb05bc0904ff388ea14942a2851a9fe30cd42608fb29fdf034401e83ed01253fb602283d500e53fae13e8fe9818e118a1e8c3d100ed3f9e074827c9fcb00dc036457f8afe18a27f1c5330c5e19827f0c5350cc13f7e1a0833f0c513f761fd8660828701fc12381429fb710a41ca4fd9851a0a9a7ebc0e904fd3f5621a839a9fa70ee41ca4fd1882e1a627e7c25504f93f3601281209f9719cc43e4fc980c205d40644fc781c209fa7e2c02b02153f0e0bb81209f83095c13c4fbf81d2118a7c4c25502f23e22762c1791d893ef6086811501e20a9a7ddc4f908da3bda7dcc55b08913ede19683809f6b3dac1bc42bd857a0ae43144ec584c63b127d9c43507253ec61f680909f5f039c7604fad88520e4a1ffc0e302b20ffc0504fab832607127d4c62b0cc13e9e35781829f4b0cd41cd4fa38d0e01b27d0c33507293e7e19683829f170cd41dc83789f0f1c5c224472d8e5a184a7bdc0e307fa028a7b9c33506f13dae19d83390c513d8e0b586989d9f1b8c36b4ecd845e19823b9c1110ee314d40ad46d3819e00ec10b86d28edf0b1c091476d808a3b02163c65105810afe15f8621058d1b4e03d86d28ed301ec7c3476380b61dc235dc0cd0d751d7e0328ecc8ebb106c7bd467b80ba19ea262c4c5098d080e03f82028eb7035c7b94759882e3d8a3a9c04f1d9d1d2e0328f8a8e7f10547b5406d80ae01b2049c07b0125051603e8144870b01741c2438380ba0e0a047c07b011d0f6e04083da870301741c0438980ba0e221c3c05d070d051e03e814683af016c0eb41d580b607521ecc08107b1024603d80908e731da43a546e78ed2) (ReplayFast.packedGroup 6 0x1efa0c6c7830026063442747c1815e3dda0c6c66d1095062e0c6818b0cf91e0e2a987830f820e7406080af00be119465148438a661efa41bc6230c3a13223dfc01f002a1efc08848198c623aa240ac5cf0b9a15d42cd46bb80fa1aea409cd73025636f2402c6d905451f5e0b08d788f831e0c1ce84f10f82353c73a47c1873a004c03285130922353c3d347b39a9604ac6cc47a79cd21e761d18e5e8f2f04ac6d547958bba02742074783888e004c3c1479186620f623c4c1a91e6d1e0e33788788eff072464f477983a634c2002c011000a40121a9c56f0b0507261d383ad1cb502f6294907a8027007c00a80131b3a02f408841178ce621fa05ece7b1086030405e84fb0a0e15447d190b300be0e9c1cf84911971004e73d884300ca0184009811703920e9c1d68353026212446b0435380ca124472d41c9822e39ec009850709f6210c31588130faa203c08d83531032205470e85270cc21de40e48805088a20720e4c7c100c207242ee8d2503561eca3bcc107102601843bc817f1a250d4e03180612171045e73d80130a0e13ec08b88130faa0d4c40741179cf6004c27d8843022e111c42087dd06a7046c73d85071086018402f8c3705b2381208bc7d7107a218c3cb40139086018402f8023002a1e5440c877f0f4e0de400987d7102620dc08b8846802739ec3d3850b092e008c00a884310320de4009878900c2017c3c187910f3a045e1a78c9d055e30ea009c8190b92167400987d5088e1f72009c023002a0de4032806100be015416c81cf186e327464f8117082a0cb41cf83870eea202440a870306a6004a431c06100be046c16c8c368eff1e5473d877f0a161e9e2e090890ce6218c3d3477f90861e5440c8e7b0046005428083791f4601941d383ad0efe396a40cc8191fda1e5a3bfce011a6a1dfa700c13100ca01846b083a71c3934d6011801506f238041ba47959cf6210c315806300c2008c00f80150f2a125c28090bd216a42fc0988d35021a0dd485b8ea8a17f018c011801f002a382c1bc83751c02044285ac06300c20eb43ea90bf216a34c285fc039075a035c032806300c204c416c8d3700da105419686830e020e0285ec06300be018463b8c33025a313285dd007012142de01180150b2a0de270ec7d505b21e223cac06300c2017c85b8c7718661e5416c8e1ca16f018c03090b7217334c409b8d10a16f018c09890b58256362a859c06500c2017c7368cc1026235ba855c5db0cc1424e3938486a04b019403083a71b6f35b40958db69fdb170c702c789088e1e9a6cec64b1b39371e63181331a4521260978c4a903316f440c8849088e218e3ee81d310c536fe2508d1e9aef371c0f98e04999b192466648198b7a170c40c47ef8fde40d2321c285035215bc81a86431e21346668c883d09e2203a68cc4dd09c2204a666c06500c211b426448498fae074c4244843908634647f648439a3240940308d77108633340958dbea04b34644219025199a018409c8d1ca1131f5c42481d30f2d409668c884302663336032806100be333462184a11981210e0308d1900ca132c42147ad8f5a199c3d34fed818202f48124e7b818202f40308fed211239ec09990251aa939ee84480c1017a409473d50899fda030405e8061026204f46bb9025a0e215427f6c0c1017a018402f90710aa233346538135188535d66ba806100be3164617cc2f026a313a6bac06100be35d4652812f186d35d6030805f027604b46204d199aea346273bc12b1b45346606080af08ca34626bac0c1017a14042a8806100be0f3c73b8d7502623322421c8430cd220f27d1c8230cd2204a0e4c015004217642ee81c89ef31b6414e4f458a561982771cf410dbe1c9c84747958f2a046c3c14edf83da07a46ea48198faa074c40c4e1d8fae19cc3ee4e198bb606ec435c86b054d380600f80150bb21efe83d853702191dfe3df82cf05b21dfa3dfc78305c61efa6cec06300c20a341624d1980c2017c68c8d7d9aa2328c0958d9e9a33018402f8d19187e04b462b4d19826e04c468c472d83da38f2252c6410e5a12926a7c0c1015e119269dc46b20663b8c76f4d3387aa01da441c01b03b519ee33d81d490e305bc436c4b9024521a619683a10701219e088810b10b714d424a40a9870602a40ea47f388923e8c38d404180821fca1e5c047079521167648394907f10dc1ca483b8332076a419c3450c512086078801b051e042a3fbc15702291fce06f80728fdb13f42b290531d411f9e219834507c51f8603181dd004e03223edc46d0fa7194431447c9808601d23d8c5071ded0a7e307829e8f470d3c305c5710b051826304860b21111e2e29885688c1b06a414f86dd0dbe1d0439385850c1a120a3c2c15b0092028a39bc5dd013a08d22ffc7d3215e3f2c05d80b9016e1f8439b87c90f0a1e8c3c583150bfe1ec43ed83030bce39641578d5e8f171f8477887c90f0a1e8c3e990af0e6e02ec05c80ad010600a400b80870fce1e842ed87eb0b8617e43d282370f0201cc1ca878b0bc6166416787cc8fcf16042e485090ce61e6a3e4d0af0fa61f8439b87c90cce1f9a3e6ce6519520e8c73747c9a15e1f4c3f087370f92199c43647c98fa60a2485787e10e6e18ac05c802703b602ec056808300520094043864303a61f342ed87eb0fb608dc14b8ef10b323fb42e18591072a))) (q (ReplayFast.packedGroup 6 0x7bc76f478d8c5e1f6a0d6c03703591df60688fb08eb311ac8464203848e080a3aac0db0eb11c56296909e8e27104c62b470d8a6e1e52367c0f510e11b2607a8ff48baf13ec66643ff80920ffa2eac07d00f6054a21dc84d0cd222021f7c07d00fe405210ec5d510de1f2c2ea821d0d920f9432f85df010201fc367887b07de1c4c3a385d70ae616f443243f1886a12c41db43ef8d9e21ec040807b07e20fbc21d870d0e2a15b4426471588821c52386c70d10720d2c38ac5c3103d1c362838505103e110442646cf8cca2202364c65f010201ec2ed88591e1e1d5438a83f106920d441a68839103e11bc24a85030a0e2134337887a8bab1f2c2ea866710e9180e33386751005180617382a28bab08742ea808100fe1804787901d0c05181e0c781da8c071ef42ed885e8c0308742ea87510e1a199c3de85db10be15c436587ae8bab020403d807f0c0217543ab87550da21c54303821a8c0301ec03f86010c06086a300c08100f61b3c38a860107dd0876040807f043a176c2ec882d10621ed4364901d10691b2603d807f0eae1b4410d826b0f19087610e807b00fe20a42ee87b710b2215c364821b04d61e7a364c08100fe1b243a3901d10bd1b2e0d48584843b087436585dd105a3c3c2b887510e1a16140d4878c8d971ee478785710ea21c342c281a90ef9087603d807f0356087436586db0e1a161430782a09c6b141477847d18c3e3bc23e5c7d10f95181e30383ee9c3b13e424a47d18cce1f42702c25303c136f60158019038d36de0c781de800b03540024daf8c4e0b121c2c32d070919ee2198f92800b001433d458986a216226d5c6510c9e0e5a6c6cb03160e178c5864b038bce17945814d7981ca09fa6bbc351069e24226b4c0431d7d353e2cc8d3783220712699c46f0a39346606884190ed133b62be803098af0cbc1f383d8907f16bc41f4467832e119a011cd7703da008a2fbc175062517d62fa80c70bed1bee1d583ed007a034420a832d18ae21a438187050df61c6c1aa84e90891315e1d583ed007a034426b84dd06aa406c2244c5589ae13742718b3a907b039469947a7873e33222b1c5630cc1129603d808119d90306347808e815f11ac252402383d2375a010c0c1004602bc1ce8465004220f4032805f193e32741cf8ca2831b314c62b839f18a9008e011802100be313a011c7a7004220f40c68023073a019402f81651762327c64e8421073e0cb465185631a6e353c68c8c249a9f1a5c06080af00be015400f807b019a00f4351824b08c6326c1f28091029e05448318c469a6f017c0328c9f00c230dc2518421018202fc38483890b3a16842fe8ca89a33198406080af0802118a3e0c39f187d1e9e010806300be31da010c06500c6018468c80211a6e04ac6c64021831a00843d387c10ac636f23e0c0c10f821e9e6a783ad1a3235a2010cd4f00720eb468c883d00460e7406080bf015e0194030805500421e9c6a68d7902da118c7338d9b07ca1774200841d01a6081c67c8e2f048a1da4109827d1c7935d610b80929a9f20f468c80651b55346641e806107461eca680c49106e930361ce85ce90c71ca4421c6e1054520f61ce886309220632409c813193e0ebc72d481387520e8464e4797874639820c6c18d003e0054409818d0cbe0e743cb80c1015e210c23048138a6214b4086479780ca38746db8e6b0f070ec4734418d804614e42b3839d1a9e14e4829818d0f06346429c905300c2017c62c8cc718821564251883c8f0701841d383a9102506361ce8d4f0a72414c032818d1a32409474b418d8a72414c032806100be315465f9067187a127c41e4023873a06343c18d75181a0e9c1d183a900461e5c2b6839d074e0e8c1d480231a02030405f80af1c02118a011c0231d2a157c74947979aea30343c18796831306243b14d6f83560a8c6b3d09b0b151e5e1ce83a3075234043cb8db69a033814602479787520e8c1ce80c1017e02bc031806100aa008433087971ace388c7fe8d7901aa08fc6d784631d2205841f285dd0802106c1038d011ade38d26dbc3a91b630e9c73a4c0d831a1e0c6ba806500c230346d883b1026635aa6d8c065073a3a5c1d68e7b1d191af612286bc981b35d43c1806100ca30346db4797818202bc3cb4c0d9aea0ebc0328c0d1b5736c46d54e019d7209f26d8c06500c204ac6b04d6f806a35ba606c0af073a0304231818d0f0635d4606855f1c0a3f72606c39d018202bc0328e9b181a0ebc1d88e8f1d3238046d84e7b8ada008e0118015092614bc1ba4e1d80ca017c64f8ca5074a328a6bac7831ae92126618884918d9381601180150c5e18b41bc4e01804600541fc849306e936c6330879787f6118a3c1c18d00be1e5c3c18561194d35be10987688f071e5c6b7839d1b620e7c02f8023002a1e0c64e4db98c6236e26ded07b003e00543308db98c5e04426d8c79700be328a6d6ccc507d630b26b7c79700be019464f4797831a35bc3cb4d79818202bc1fa84629adf0e8c1d6806500c235a42b08d6f025636e26b4c06500c235ac0958db48f2f1e5c0c64d359b560e9c6d6478389221e0a431c023002a1e0a3cbc39d0046007c00a879709220de41ba810d109f18b4423c5d91d511e5e0328061108e0e9c3cb8d60908f211c6b2812b1b59211e2b08d69025636c23dfc1e91bc91e0e1bc83750bb2) (q (ReplayFast.packedGroup 6 0x1dbe3b782be9457052428e4a198c9e44dc3144a09943228aa479c2ff141123be19a913a91bf23cc46f88e08f2b23bc63287951b8907e60d281f8a28f069479b5145858a450e07c8628a28302cc0588310a27f2e9c1008aaa95ab194456a513d81fa00c289dc28f052200c289bc293226d3dee0268f7aa27312ec2578628a26b11d466648efa26a23ba89bc295006123ce180830311e539de27784f315cd2a1e6538e771aa928ae543830314554396729855b1b2d435e7098de703d2329259dd0d721ca2cea89ac1f303ca31da899c65108f20a54314440b813a102a898c6270581283e17f8301141d44be72a8e43063a3682896c31906363652875c2e111b929ee27490ea91df380c3ca8c9286eb01441ba8111051a3daa16aca7b05aa0ba44774a7b94560b644824a1f94f60c0c50f4a1986020bfc50c512b8a56052429051298a623ea27fcc0f101e618a231fc6330c7d3f0e29b8ff8999b14ac28d4af791ba33344834af588fa1472576c665155127fe2988660933727fc276899a93ff2cd42708aee9337135c57b49999336199c4cc499d95da13b426b8af4932f00944ff4995932a13ac26a8996932b267426f8994931f3f0c3358667131d3f0e4dd86751325359e5798b338cce2bda576cb3309c22bb26b2cd67053535866b28c3b074e3582261c4c91f86130a893c6330c6e2db2892c6330c7229ca891c6530b9d44861fd856ca23f02cc0588312a23b06ac0d488c6a23714c42b35119866a0e5a88bc65310713a960d38ea50ca9445608d8d52937f0a144df51138ece1952852c4fd214927fe00b811093fb27f44ff5111962219ac55745a38bc6168a226cf4f0899443e4dc81ab14012c4e5898667161d294e298856c8c7f18f431f8a52965b1c3c38c49c18c622cb2229c45b08a60322168c2d105ba2702775c1911dd54436326862919db15ec676510ba18a00c2884c02f038916261a8908d0b11441e23b9046a20b3d3c22451038dee1a32752cea52101207e40f86690ce62e52880ca5f0cce297287fcb590cce2d52844c1ab211143f614282cf2039437e74785888c27184c242473381561ccc29f4481869e13b42404c5798ae437c5c250fb850a0b3c14e5089a11225da87cc535219143de2b885d2937f06ac3f8445985b226fa228c45108b143d62428e8f0c152cb62ef8660948b291408d8b2ca1e73a3c2c550f1803600ac08850ef82b643b60248110a1d713c426e8ae4a1d313b426b8af0a1cf02d42a850e589e22bb2871c477037d438623b8628a1670a140d290b2a1bf178c5bd50dd88620f8a86cc01b005e0dd2822c62d0aea411286bc4e909da2bea83bc26b04313156218855096af020c04480ad017641da272cb5709ca13cc62a8b3296af436486b8b56a1b714ec69d50d996562cec26f8ae6a1af13542758af096af2bec2698b56a1ab18cc31c863514d5434e222844713a543462b985e30ba5433e1288206a19b0cdc1f150cb834a0a6a422c5790aea2112864c46d09f6125274ac46d1d2922f60d588bc9d2b13ec74a50c7805a007408550c58c9e15f431450c381c2027a475c6230c3e430a168c2d105ca23aa861c1d90b7543060288376a17f193431450bda13a0a8a85cc1ab034a24c2851c34f0f46428c3a150b5835606a44594b758cde2dd256fc351069e2b7a859c2cd0535408e1a89022a00b0d44240d0050e4a120284fc6490c51424e09084cca10f421c243508da1261d0a844c1a9119141e61a88582a0cf11ac83c50638dba1d0481a480980422022830c2850535414e32782c4a04b41e484c501da10e423a80dc64d0716130a802c7410c1520ce1a188328fe70b343f948bd835222f2801c0e904f11ef633787bc9ffb2e5c3348b729feb012c0504ecf9d9e42627f6c0e301413f760a0902c9f63109c1f143f38a660fcc8144f778c8e16ea79dc64d0b753ce607f80309e1f0314189484190fe212c29d884096732ce4339866d16752ce659c866f16952e1e5a786670cca2d2a5a7cb4d0cda2d3a59ecb3d0cce19a459c4b3d969a19cc59e4b8197022e1c333866517052e1e5c08b850cda2e1a5c0c6690ce619bc5d449f18cce2e024f6cac713da199c4f84ac78cd219cc5014671958e19bc338866515912b1e563866b0cee2e1a563cadd0cd22b1a76fc02d003a044276ec01d038d116622c80c89d3711dc0184e998a5e3ea274ac64909853a462428e8f8e4e1d0a73dc7670db21c8414e8d758c22120a666c2df059623c2582c5e50bda2c1262bc5e50bda2de2581c5e50bda2d0a56bc5e50bda27e256ac4790c512ae68308ca4910b221455d8667157122163358675169921e62f18b448b470dfc2d1480390f219d433b880290f321e43348667158921e656d8673159121de1a78edc90eb21d433a867713d921d64e58673139d21c62dd85c10725217e42f866b1e7521be5818b0890bf2b5c56a40bf817e00c242cc4570a12159242bc2d1213121360de859a90733ce43338665174520d641a86670cda221241ac87f0cca21e2418c8310cce19d44e84831940619ac4e7482d8cca19b450148298fb6199c3368a04903f2dd43338b7090072e143358ac48fe7218c24347db9406199450044e589ca139c2688af48f7b19944f847b981ae1fca0a1c16902851ede32d88768f6b035c8014305848e0c123aec0d70eb91e7e01d8d748f2b) (ReplayFast.packedGroup 6 0x3cc2901c39f1f6d4806836820ca3ff16d40ee51fd89460e1a824c17502513c4e209832f07b53abe07b91429d273c4c0364e77882e3aba6d0c05f01ca032268dc16304821a62663c07f048e1a7265bcf6b209130be0bb812296770f348ae4b3781ae01b20c4c07f03112a961dc883e95432a8465b83a71d252a861cf83a3198d2a0659d84f51ced289e1538a15809e0432279c4ef09e62cda509ca27154a0bf4535498594ca2b3c17e8aa09307260c51283031501260e18082ff14252606513830105fe28524bdc4b7095a18a24bcc97912f6260c181899292f325e44c082fd13092b7656e8c591b4204c468d4add985e04cc09e8d129413282456e4a7f94460c0c53f4cd781623b02668ccd1042a084466b4cd199a2084c691512fa26e4082515c52b1455345e896912e8f671ecc09b81311a2d47ee32e862b0c5e15a42894bb7976628445db51e18c5a18c40c781c69a330fb468c41138092044a508c04d0c5a18bc19b91e0911b0bfc1808a10911722340c0817f1115223647e817d111903ee07d814ca3f307741644abb81ce01da479c30111e52a5e5268a9705fa2aea54cca9914aa0bf455f48cd919a42d447f407981ca01e28fbc0e500ed47d600d802f06f147ce23690bea3e317648f84771810602143b851f18a660dbc8bb51ef86d638723cdc66f0f3547b600b8027038d47ae2ee8ea89f37365c0958d488567191408d82b29847451c7cd9168984330848f58c1d0422308a8f5c213042a318a8dbcc730ba23212643c49106f1318638491b6984330846308217190d47a6017802d052d4036016847b201a46868d0851a87bb0f742a3851a909b176c1b8884ca3cf08dc85cc0e101413c76337866d14b92fde316863117ed3c4678e832893d718b431585ce9353199450147b7804e021c00b80830f6e42ba4b8c0d701aa2fca0ebc18503d2075a4a1c8d513d6069c4b848bd917a26a40d2894297ef08a40e1499f97ee18b4317899f11712fde316862f2171267e0d4899e92db069c4b645839e22160a3f6c65d0fda032259ac667166908fe126823f17ed47960c2823f03a9478e38086f8a3c30fdc1bd51df87fa402a3f6c54b0fd9477632782c885f30a1c10082f8a3b73cec1c585ce9fc318bc7f051d983520b3414287f0856f16ec8ea82b70c51475e2588ec6a3ab097c41d51d38c5e0b041628175228a1e3409151d18366177a6f8cc6b075237c28e7c049014d473614782a6a39714cc1b7849495ab2b5401851c980ae016402e8c3ca38f471c6fa84191be1471e20a84231bf147162ac81828da70c7412086d2a38718bc2938660a383197c11a518d8a6a46328dfc52d09ee46f60288494a3770c0c14482f4a26310e47974af581de2bd270ec46d1c392a0e30f9130944f2b4c5418303144d46e612f81daa36f058c06d86a2a36b097410651b388520e628d8c01d00e5236e4aa88db0356231a8d6c1a5034e27d28d5d1ab235a04bc0968ca4a35b46ac61b813b188134a68d681391a5146be3588182a35b31b40978c30a35704e409b812b1aa546a61e2856ca34f3fe40854ef5a0da081a172c4df0c6e0b9432a8ef521950dde1bb802d02154696198841b0705468e05880c508c5467600c919ca34305cc0a6519f82ee049a8cec02d06ed226e017802d052e3daa1e8c0e707a1096645281811135065e0cb825903b5466e0768f050241462e303804501663b0207cd18b03c203e40618120a2b30784061812681eb03d48ac5199808604428cbc42f067a0e6a454c04f1f2d004600580110ec5227e4548ac902fe227a454c18102fa22a28cac2571eda3ab27dcc3a51f71464e19b90dca32303b4092518f84c207828b5c175024d3506318916a99c7350410a8ce2a31b11cc24a453d8a7a02aa8abc47909912bde0299156800b08fc00242d395ee0b4c16682df14590b4e4e882d313893e0606e8f80a31706640ef4869884221a28c4c415094221a28c3c41b06620e02699c5271a651c2e390870a9a5304ac69442b1856239528c2c0d500d9045e42581170cd2212a8c1ce590b4239428c0c6250c3a0b12825cc770b42327a42ad04b00d9212e425866710a945861b5902890b314bc42c430582d20c127e1c09d1f85407e2ec901e8f3f033c3cf505d8a564582814c52720511026017905c880f102432f8406a2ff09dc13a80c8a2fb014476d810ca2f7140c2b35179847208dc13a820ca2ef020c044840c880b0df47ed8404a2eb0474264914d098d45ce08e82c495ab44dc56a512da25a392418f8da88a9b14ac2a640bf817202fa666c6250c3a0b0a2a6cccd0a4215340b980c8a2e3056c077904ea29701440884adda2962b728b7ce0903d2326a8b6c477068d438632890e0a12317b42b990909ba3056c07e8dd0a2d70a348235169840208628b3c04f03813746042803099df38a46e8821719dd455e044915692f30c0417f8978a2cb10ac2a84279815a02e413c516385fa27128b0c14b15e9457e12882088fa711d43e9515d808e01d28adcde719fe085c721515982de048a3bec03d0ef945563329154a02300ac8085157866e00c28aac2e705de23728a9c25b041938b616282c102ea048a644ce2d19120e8c71750e38c5a45243168ad521c545466528e4303da384a8a7c25f03b9315662a8520a29b10d41ca513fa27e26f28a5caab05fa29d28a4c28d0fa5)))) (q (q (ReplayFast.packedGroup 6 0x31c18a4a8995262a242228a8a952711042238a9296eb19945ba4943917a250a842c0ad00e53ffe368916899cf08446734f4fa10a121a66eccdd20d13c163328b0e9ae30fb401e839f065a3e7c8f18356871315641c44d11816e0c4266fc9bb04d22b6a66ed18b008a3b04059906b0c9e02b48f0818f00be16fc2d581c7054a11f25cbc2431ffd2e4e0b08ffe906f108c1c345f38832090c30285f28de7194426488370c4e1bca56ac26904de26e2319c6370c65024e20983e908923d3c0494a8586062a12379d0e115a90c7e5cb866717250c162f1896082d305a418282f30de61a9c0a3431b863e0c6c18e8d42863f352418f8d44964f19943368b2688fb18a423dc47d08f50d0e1a18d40924733744918d1119bd11ee23d80309a230fb46b84c438bba310a273c4d509ce24ea482ce3d0942350a463c963118e09b448240c181821c0a685c4190c0a113a3ebc0ed1e0a048a0b3cfd7018e2e9a0afc7d702be059c68847d78fae342a219c43307c5401e8a490071fdd3d8e03e8f628713104c06d83891f0d4a7e0b880faa53b0e9c002529b8162031423245878ade06a42c3528ba5163b0a94cd08911ba4a5e0d381a912ed01fe03f823d0d392e9e07484648fdf06ac3f74b9997322e9a7bac7911eea461a7a1cf4303f5418e1a8908d20f10b7e0d4906305bd4a5692385ba8f13472c311901e85bf0b7c3c452938ce63fca948c8f315194a3e6f38e4303ca384a946c02502154a2e8a68836996348b412f8cb09e4302e489b8f20a25f014c2cc8f8a9e431944790912ea51311b481751638b523f4a4e4d16313914a1e3129260a50b394c71c86051cb11fc614387f0930b26144e682e311fd3fce7f9890305c6273a7f9c2e905c22362125cff30a8a159422b9284848f092c1238dfea50b11d48168ffb0989421684282a0930b0ba417088d69307260c4c252038c42186c3139200a09303dc82451fda3421482319c6390c6629528f9c63f0c8a29d28efc42123f946fe31791f2a01b0f7c8064f8188323e023c8c41b0f213c4e1f38f129d7314bc75c5149882a480a8a2c5dd01793bae1138eea87bb14941ee4869893a21a280bc527202d431623691be9db7038c8ef4409805210221bacedb06e9153623a854ca14b0a548a248718c8e21c2844c29921112b963189148933b2b944ce4eef8a5e4292422c57710893aa614990c49d2f070c0e3819123813a360278eee9d1708a4754441d883a0f9c2ac8713165a1d6a6d7c52f0ad9097612e90129963187c6d74aa199622a841d483a5074232d2658ce8d19620ebc1d58cbc99633a2c1d88cb09d1b3a5c746477f8efe39a2941c25f03c14a061e0883e9c3b14d470e502b8a0e40aa93fc1d9034149f641e8328a4f70a24773527981da048a81cc53120720c8a93bc50322c149d62ba901e840b05941025273a2e208e2938c4e32229489e31790309d2f489c74b526f88de013c7d54b9997322e742f68ba2973317942f38b98974f2e845d485e3174d3e6e7cd8c9aa1d336946ab812b1951103629485d907be0d8c2064d218c9a1322595c54f14552b9e0d281a713e52b9627a84e309de2b9253dca7b21d22b9c2708b2a99ab124469e420580fe0812643c051190d33466908cd119a943968728e54a4db15d485f526ba3d23f7a934c4c901da130a933c11b0569499602884911db60442931d0630545498616182c504be483292fcd8b1a6204ac63b525d8b2a172292dc11b1a91496615386211de1438e14690e28ec30a243b0460d85c6183292bc66512c9495633692538cce259a928c6531701493e1e7845e9aef12d48cf4d638b62463a477c06511dd32ce65a83e91965248e66e8d62923b35dc48e89229a7b014476f83789a43022c6688d21042e34f2926c08b042633ba925c2e905b2286a924c035007600f463352479fbe0e4a922c01b00560432772c0ef1dc9247648e8d7706962442921c10301fa33b2920c0511f6935de6bb891ca47f0bf41818ab0a1eb10741ec50d18402434274dc35121e91bbe0798e9a85eb174c37782f4a2170a346a0910aa47b40640dd921e9fdb01247f640a18092028285ec1a9217948ee2968b80a47318c489d86289443283c51045498a9228aa75cc6151d7148c60d49231054548de6498e41075a38ea91ac02b00320712919c04f1fb148c684d85868fe306a43f8522f8bba08e268ec52d0ad9310e22b8ebc950f2a1c6218d1d0262316a621c137025a310a916c61f0c4e0b0a915c62d215548a606181dca44f2a841d68cbea44b1774231521380c6484a911c4b1086a48720c4c24503112b768d58adca44311b48e5521f8bb6166a8ddc201237548760bc8550813f038c04f440b8bba102a90dc6250c3a0b0290cc2a701e201240ac80a10a660432754c0e10096028c7548f22a42f34340a88cd89fa3036c7e852158bba14a42075213831e32da2a1c5590a85484619a8392966f00e41d68b36a41f16bc82f4f3188c63cc475c46b7874e2cda0d7c1e9030a00dc59b81af0d6e1a220ebc1d71d2700dc749520d83320772834c04500e93e7e20a839f1f3d2a9619a8aa49c03118c79880e91c013cc6231852f08c90e260b29068802303a47984009801200441c4520b8cce1502904c3e30a5214722dcc5b70b7218a273bc1651ced481e1df8fac91d70a4c47590c4a40b07b48c24f3184ae) (q (ReplayFast.packedGroup 6 0x364e0f68d92a16b07b471c4969a16a23340d38968914f407c8f892b0913b22740c088a6962b04040848b14a21b0cfc24a4ffd8aea4a2a685c61d2219037606e8d0a8c6f18dc8f94543882e150a7dcc0db1f713ce606d8f3896eb2dd47fe500d8a524032824c2b920913d4e11c8f53046d3abe3188eae944f0a3451351c58c5e49ba68dc2652499036606c8d1a9fa305947e8454382ca150a0ebc1e903ad3ee620a8fb89e7305948e2400583da001258ac7eb1e71168e32085a2947301447de434d869e0d3451c811b16293d9e31286210c4e0d1c7b385ba85af19b416b52cfa1261c52966c34f14714b2e318846d218a04047924d118172344283ad07508ea3c92964c465080d2cbe08d8b2ea1270d7487b4ab58716193455a4f6f9eca3dbc8494da389fa368a140c229050149c616e9270a03745ac19142db89de292a16bc2d712060b6c5144da388ea151480d4d138bca2e32672cf7d2349284e1428a168fc735240998c9a881f368c6cf8ce51b32366c3f18d1286cf0d9c20749819302284a447c88f1186023449352c782e20452962c64d071613e455ac46d24d1232e17382dd11952a5655a82fd15294176595847520ba424a961c6270522130a960c2a70206330a95fc04f0061285615392351429409e2a29026a57b17747f152bb86ca0a3c87b4fff8c5e3ffa05ec5d901794ae63358acaa56f03b461752b59ff20432957c365255d0be60a082f8a567194c5c348d78646159c46b856ca4af19b492b52b18aee15e487b52ad818e0e6a810c61d0c4a188c316926101da048c06181752559139e25c902089b7139c26d52af8aea0dc449752ad8af2077490d51758ca245d2955c17d04b14a860df85771b694a2e2bb928aa52b048c161529186ba3672944c5250cc1490e33b8900a47f0bbc17688fea47b00740e24b2b88ea2caa91cc28d1fb222a416051fd851a0b0a8e9c46f0a4e47f40778520a31b22a48bfd2790589439e05890e6a113422446e47d58ca60bbc3ea513d8c5e11bc314492f8c5e11cc50c44db925a136c4974409803a102287bc10921ed44ee2a881730a4144de6a8812b1945444e11981c70469443631185b70999442e21492468027289c922811d002543de08080309fab11c47ea4f558cda3d521eec5470a360f743c583e11f61438e07682c4a17f429471650b78612032266cc08d19b1416e37790bea04f14b4813503989ee4a22813c4f70acd132e0d387fa898b132c262838f06f93d3604e853702b52c4e297885494ef416c5894a1ba12e3d3488d48f391e6286c479923f14ed23ce94882fd11e628da811cd5d195e04ac6d441c78096071a80cd06d0415403e7ef875e8e8f0b7417788e28e771cec3a390f69fff11b47924fe98c4e40ba6c4c65f047134a60598fe88b4f16c42d391d2909334a44248d890266343a738c12b03d2360a72ec3291f9e0c8a6d6c9170ce6243a491c9230ef204c467dce71185730ac1f483e719ed30ae72e83ed19f51de63bc8dad07ce0fb46154e7199fa39c41f58e5e9a87350c69281f3186d22d645a88ce9f47409c2b648b5835622d27c4c17509991bce3118627252910060b8884b0f16100483940a581c20292009c0130de511f6009847c88f7004c23d4e8d80263a32790c0131e413d3600990389e73004c91e46ef80261bba676c01319d93c96009910c9d8b004c9214ebd802648e2757c01322153aae0098f24996f004c65b4af780262bda008c01300211fb600987ec9433004c50c4ea180264062747c01323193746009917e8a9b004c2a64dcd802637426dac01321c536760098f389987004c89d44538026114a659c013226d114600984508813004c2044c458026403a578c0131d89235e0098f88837f004c0df487f80263aaa064c01301911d3e0098ea08063004c0184473802611ca3a4c74f0e91218e84782e110c521562ee907a9097468c3c548418ce62bc241ad0232225208e2ee8fa8903b3a3c847480f85060a9a3fdc7fb210120262ee809d046d1fee7ff8744830f176475e403b807608540c3808f1e9a080a3f1c4a3200d1f76009810322791f564aa82e711ad1eb675781228ef332cc6134775874638822d1c5730b451a6e0988d1e8baf04b46224355865a0d52145c5d9043f14bc83d418b9cd6384c2d08e7c82ab07d40f78dcc822f07945d64065989e329c2ac8ca280c3142477940138026045a00fc3a31b6900563a1808d0d5a0552009c01f002a004c41a80611de63674031c505022101863ee87e280bf0dfc2f18cc28027004c16c87ac8043023410f4013906a008400990a7215a3e8a02ac11b0ef1004e009887f00c2017c56e401380262024010880f08d61dd43fd806500c6018402f805509ae175c6ce87d5023619146a98d311a9a30dc28592a1211e0c8c85b871f1a260bec6a586e30e56062c069832d00723b9c253828b0842059442a81d10d35175e00a801f0221004e2eb881d1096004c3398840903b2074283852d1de2187c8d4902e903b008440e8667104534be0f48d2ea55310541c052a78bb63f8214fc73d0db20a7c365522f813a48ba952c5db22514a8e3d98c9c90ff142408b47fb8ff619ac3fd867510fd1f7633387dca543007c00a91290219462e0f58c62a2d3191c7784c538f6630ee61d8801825a314a3fdc8010cce1fea870c66f15f1096e12d92029527) (ReplayFast.packedGroup 6 0x1e0e1d487828d4b0dbc22f45a38bb23f8a034c069099e3bcc92c8ef12322187c32387970bea1f2435288a31b1a168a352c7c90b9206ec2cc91cb08be2a841cc8189818e1a92034c18900d2203c77886470bea39f46c688a2901f0624420897d0b4f191c2de8f6506460ca440785a7207525f60c483231082191c2de8631101e4b1c2d3885f10de0ca478c8821016e1bcc2bd8a48908317d44518d8d10820c8c3a4897c91472be458888a302fe2c146d2497da322355c191885f10de39fc1cc8947894639ba499c93315f11a9605a90a8831314143cb40698c6201a492c8ef10c3e296c75b406983120c8c03486a50c8e1f242de880f0b4e46444378f2f21d217943398b5880d301a419148218dd63d1c41082a680d31a9432387c90b7a203c03485a78c623f64919828d0612102493c82c50366122408085a71d920e4c472c5ab056d01a696386470c62464442f886f06522a4c797903b016e15ec4a3924704b643a403485e5023621e63398a5e8d4b0c8c3a4875912a1062619186a50312191c2de880f0c6221e47ec828d081206cc84190f690f34b1c42f8d32901f25447ec828d061246320c4c1890eb32bfc2e4418983121d267ec828d0c960c1c184906b22fd1a965aa866916d906260e5919110de0e640c4457b8af615f487b41898d4a046c69f8d4d06fe0622352ca1714d225fc1bf82011c5d062655189b482d705ac267899d1de646447788647133617d43e48189160a168e6ab8133195106260c48ae9195106262f28b030bda134c5b0416b8d4a05ac53b81890d4a05ac28785cf248a27c41058e310cce44fa21eca270c9e3fe21a6cb0b1cc10626352816b0a1e258c3e4928a82d705ac3ac8b330eb205ac0c485bd069a11ac21e8b130cce2b8c8028b00887b47f44a8434d8cce2bba0c4c16b0eb247f48c885f51b1a355c0c4811b166506263338a3682d747f43ac834d0b4616f48c8816b0cce1e8c5ae416b8f9211ac4a88b130e92046c240887880d3167461b8d3f1a1a35446aa806900d610f41d3816b031235342da8d308b4747f45a085c8869b47f48c885a30b7a1f241a68b1312a10d361b98749148a0d3464e806b11ca046c49645a38b92203c4f885a3166921e63338a648b47046c2d1480f8bea2c7c43c8d568e930dcc6a58c3700d624722d1ca47141a25f42d1874921a11d668fe8a7b14662bcc575908f0eb21c7c29c86e30a4a2bd4191810d05f6013c4078ee694f747f45988a7b168e1e8c5ad4b47a3fa2d023d1c34f211a1e8a53dd1fd1662423c38f86e30f920c8c17d91fd08d646448518a7b00d630dc08d8a63168327c44a84b3196624644525811b126a01ac597c7c9186d2c7e2fa8b031aad29ee47a927b11d91a9658f8b8114f6142c77892590c8e17d43528d8d1cf92c7e5c08a7b0a163bc492c86470bea1a9473e8b0d960a2c42584c44116492ba61d783a91cca44647374a93974e0ca2533c0531f15292615b8ec70a45251e31885bb056e1bac31382a6839307241cf8c9c926719a4588486f818e3ca242fc1791526487202ac05510bd2186153804f1d7d16de2db82c480ab20e42e090ad10de133c77992591de2170c8c88db70c3e21844998a6d00aa2d92499c5c1215a21bc26792591de2187c7798db7232224cc57484dd128e40bc1e68adc9267464449984d715d121862678b5f10c2135c26e8b4116ee3bdc38a852d2126474483d486fa15a17044378b091de646442fa8d531cfa29242f38a6f02362da2524ca6702362d7a437d0ad0a0e14248fe886f16fa29b45b28b4721b62e92437c50910dd015602a895e926729244998b2f1a6124ce524893303a62d02585cca5074639aa43bc34f21e621da42fc85f161a2c2c27684e109e22d245b38b7f10e640e42e7859925a52c362678ef324b241c48c8906915b9217e42f813f10712b7e2cb85951fd20a9a09fcadf027d2c267799071232229b488a8b64827f04fc5be86691749296e2cc91cb20d2117c55c494794b62ddc4a3805516a52bfe2488e1895bf04fc43749f19c3206ec51c486f8ce627c209fd0a7027e496477886470bea39f43cb86a510ab21bc58647979de2191c30f852d205e497483d46a5809e043401683971cd61f242e48ca50b321e5a09fd0a70a0a47f442a8a6d168e2d94584846b0236120c39486a5027e01ac4af495186523f3c191485590aa17d4853850523fa4644194883d15be2544574c66716d12b7e4b089590bce43a24a8d0e91b1a01ac61b811b0cce29ba42ad0a70a0a47f48c8885514922ba4597893300d649f461b48558b7a215456f8b1f15fe25441d9c44300d60eca56fc5bd0a0a21541b990a723fa464456f8329107a4a8a42ac52f0a0a47f4194832310aa3f3e7e780b1207547f6318828d0c96289c92280f301da47f416286290e1716ac8a743b386960ecc3858486a08f3a84659878c9433411c6768a1884a348bc40482512401052e0a58030846b020c05680b904fe08d296fc087010608da1b6c5db0c5a3d121afc1bb0fd63864153835f06da330a96ec5d910294b6e29691eea5b32abc3338ab0a4df0d2493750618352418296bccc3054d26260bf8988a37f15d48df52d582fa2272969d2bb054d269613489a4a5a306dc153498784d6261a958c51325854a2e0358ca49f4f03647d3526f88d21c52926c01b00e947ce08280ff1d41))) (q (q (ReplayFast.packedGroup 6 0x101a3bfc3230652095484b8fd9258200bc8a988091ebe1d1e770827c8dff015437486310dfe14c43bf87470b2e19823a3c1031fb21d1a3bfc0550dd21bfc194909707ea18c407e81030f063f6414682810efe33b42e4478380aa040c37487470dfd1dfe32b83290a62056c330862904562c7c28b85688e8f0c8c1949129207a3d7c83946ff80aa0fd4083850a8dd301541fa81070a1d0fd61fa86b99de621aa35acd7320a2310234dc3fb103117e631889ff1701169e2ba90208a23329473a8de71c6233fc7098215035d0fd602a83f514a62e021fac0551436015422f85370b9e176483d43e19152247a1adcb0f15c2111457d4347886a15a202ac7c900a90c863c18b4885e31114518406987c2032202ac06900aa3f644a841b1966a31da02fc74705e2246202ac06900be01540d890af1336017c02a84910c623ada0d8c0550b32017c02a849103133bcc2e7405580be01540d8902f0c3e3bc40c442f18e8e0b6451a425b9e0241bc19041b180be015428281898a5a173c2cb907a80ab017c12d82a7051e01a47ec90af21ee015495d849306c2270202ac25b054e189c02f805524b2125432f8814814f06341fa880080ab096c15386270c4a017c147810900d23f6485790f70a2218c42478661068e0154329832b0416464423f8317053206242d385df014e16042de839903be06c44cc82f119a204c461042f183120c8c12a85f91b5a0abc5868b0a855f07d40f7869a836304fc4518b05148a079c0c2924903621ad435c86e90dfe0bc41578d61187e0fb41ad45a784b60a9c313862500be0a3c08480691fb242bc87b8631091e19841a388a70b4e3b1c3bf83288b4f096c02f8511114e1724153828f1fb2189c31286310c42169c15b43f5825a1f0461e434788be2a4c1fa8429068d096e12d805f0b2e470a12dc25b0b911d665818a3684b70ca412d916900d2017c83f87590b9e266e0db836521ed1d6612d902900bd096e02f80690a2216f432391c480d3017c4cd80690eb249642e6406980be266c12d85db16ce01a41944b67a4b2173a034c99b054e0a3c7ec805f1e8e09d42488b6701123b1c7b390f680ab194c02f806900a92d9e8e9805e84b70a9c147917916ce08cc12d832696cf0a9c084862504ee42e490c901f1046173a4cdcb670376172242ac99b10a92d9e194805f045606ec2e786471de22d962478fa882672d9470981331a612d9609e81311a712d7e68f8d2d042a334a5adcb5b18fe0ebc7104b5b87620eac63c4b53803a0e5a15bcf77056e3d1c1904b499cd636c46524b47a4ae2d069298962966b38341d38e109667079c64147a799721e9c6604a3da59a28f2598c05125692c066368df7074e37ca551c05106f1299e4a2866912b928fe51f8c80908346cc420920694b7013c0c986291d1a15dc0e24a3f9c460eb4713497d8b322cc2493c245049a3242438cdc519d608546ff4775a2a21b1636281eb03de3262362cc8103ee381a158c6c50eea0ac46a94775855e0aac6ae46c5a06e386a19dce3d1c760e8c649405f8f92017a09fc77514b5017e02f813f0676496441c433b80be20e409f86311de63adc0dd8950827f04fc7ec895113e21724191813f0a1e3ef400e82a70c4218943138fd90c622c04438413f827e143c19d85bd06461d24287433b8a1e25f409f8657067628542e4828f038a007419186250c4e143c31886c510e10cee919828d058a0b0c92281c50b7a453a09fc1b90a1e27c432b85c915461bac191813f06f2299c19d86c50b7504fe28789f10cae172455181b906523c8c115850f258e25f4267805f027e142c086802d01e618c481d886f02f248245898563147e0b644918926947f248c51f4aa392fa0a3448f8aa305852cc688483788dd71bac783832080bf1f2402f4ae98cda1994539927116d92b8e2d99246887b21bc94d8f0908c9017e02f8653087929262b184530bbd25f68c8828d10c124962148ba6923f0a3432782c106120a34327917e80bf017c484c04300e60394194405f80be10f62e685cf0aea143c21e886ba3222b7221ec631087921062d98fde80bf1f245248ae90b9217d402f416b83ee07d40f78dc280bf0c8c2c0816b054e0a3c7ec81df24b2412412d89f10a163ef4145801d00a20124435865f163e0e5c2b490dd10822c2c4be877903ce2494484892900be247a420cae312461ecc098884112112c7e3cb8328961b079c6398215183d2c2e6348c71183a317c6358c670b4235c2582cc6918d60e7c6334ae994922ba458083229607199c5194a5b94b631fa580cfd90d892ba67de801d1fb20a9c31286210c4e18c41918871a3aa21c2571c1f503de373c6e085d11b912926524832890e321bc4384a498646292457185b10c8e0a9443082c50d892b8e19185bd0c8e09545518ae30372191c152810d10c200b407980ef058a40ec43781792412148a571c27d142a02d4312828f247a21c2551c6311e0e16ac7fc8a2694f7199c3398afc94b731e41cf8c7a949317240dd83230e931d244a84a4783de1dd63ba83ad074e387a3bac7751c4929166138c2d073e30a24cec9170cce246a4cdcd8d161925f68db8c7c914704c44208d60900320046b04841875a0e8c6b5480f983204b460d479d999633142e88c8a8f2f03a47f5477f8bbe430c20341c98efe07243ce8ca28f071e0c65183a5193d) (ReplayFast.packedGroup 6 0x1c2e670847b0a3912ae62784ab1b31175e874870b026e175a385cdb31b760e8c62e46ff818e3c3a23bc477213d0bf654e8ac905fa297a375c0b3016a17f22e8c5d11531007600e802f011211f22e8ca210606283c53e45b7a3ce08ca2c4c6672571153e54b854d943e0bfc1808a0c8a2b1eec10087f486b72c6c1ad413da04604f43f144e988e64b3a266c6750cd62c42259ca2d0cce28a209ec135027a30e2255c3a31b3512067298d5b025a369a234cf9b08d204dc0968c3888d334540988c5087eb2dcc2748b3e856f178c689418998aa1472034c66914b9017e59580690a99004e3e4801280ab4804118401380aa004c02f818906460c241948fd90c6227fc11582b685e312bc162418980be3f640d180550ca2004c083828d246618c40c481bb1f6a0bc404480ad01763f0c79885cf20e2133c2e483f508d2201c40b880b0b12206a234c631051a1f040448083095616ac572913908d2248c4178825090220aa255c1c9017602e40448083010e19441628a47096a1de43d3818d0bf6209c41785590f390fd63c787a10f4a16243c942f180be0a3402a80130c623f640c481bb0926441c2e441898026017c07e80551fb20624950907f0651062602f92331fb241f402f9233051a015432880130c6203f47ec8a5b1f2e188c162913903110ade318909706520c8c12a8a1b04fa03a4070878b1dca12ac25983f5054a296a02fc01300aa254415b81bb1c321fac43f82a725820cd4310805e856f0adc05b82f0856f004c02a85cf12a218c43248493005e00b400e84770b9233b41c782b70c920ca419182f104ee2bc47c44493a58205760d987dc80bf0c8c78184cd02f20bc2009c3290926004c02a863106460c2402f8651051a48cc7ec8631144e4ad44308025058a41bc2ba8d0b02ba152c6e8405f89ee14b481c805f22421982249c9510a2a48ac4f884931629145600980550a23429c2e7405f89ee14b4404401380aa18c402f86490cb2004c919828d248a4ad44308ccd0e160b12178c8010651004e009914512a1017e02f8fd91232015402f92331fb2004c328828d0c6214440ae886105e24ad2288c63108da04040c98a5b23e2071212bc083011202b405d92c882bb0a3450a405f8b9a004c02f8257010e020c85791c102b9095e02a82570026145402782a50b9e18c43bf405f8026017c12b89250ba214441be854f1e46013c2db84068ba3005c0418089215e101c3f58f728b6f0cd47b9839503763dc22a7c055054e189c31085d08a23095c02f801300aa18c43268391174e1454791804f054a14440dd8fb524291446152864d0a22285228ac2a710d64b742e74511854a18c443f8a5b0c5203b4178c5131ff9096e7b88ba684af096c12b85cc84b742bc3f585ce84af015402f825b054e013c922825684b7015432692b084af1934377851324d105760ae90ae80bf004c2e6805512f6017a0aec5dd16ad017e45385ce80270154318805f1fb248cc14686510026196495a8861058a16ac12d401380aa017c328828d246618c40098fdf02ba095c8a68513256a2184761425780aa017c919801302ba19441468631256a21842db415d851a1e3408088450b9d004e2e6805500be48cc009828d123d004e08680250025017e02a863100be19248388257095a12c40ae82f10b920df42c886290a464a7c19142f180aa41c431887c1071e0ca41918951207606e405b8cc282bb015483884b1097219647de801d107e23bc1ca85bd0b6a057419442af8a2207d40f78dca82bb015447786591f7a005c4a88dd102ba083c02480331472117c19181710a2a267415782f1188e01946128c4f02a22282178d25f03d239c469242af88be0abc28882d914660bc4517451588be1454375854f00d6497c8748c9d184a328c02d81d11a31153e0358c9d184a153c65146eb80d6144416c880f1876153e1f68a3c8a2b117c48e85150f6632d212bc05f04ae0ca437580550c9219644a889f104ea06e41b985c908ea1bfc266854f100340ec19146ff9f9621847b38cc284af017c02a825700aa196451c85c91c322542053c1c91146029a12bc2a70c4a189c32c92450c9218c415b8329054e0a44313864904ae3dba2e8c5131f7a00748a683950dfe131a02fc5cd0652015431885cf0aea017c02782a5036e06ec83f905a80bf18c402a864d06520a9c31388010b9e208402f451198d6079c63f405f851e160422f8513150245f47de89f1258600740248f71219e20fc1f185d100be14422e8c819157217440f381ef18d9174628a8e9f1a0e38dc74e85d1111d20862e6832900aa20844bdc2a5123f46fc2e748218b9e0a9c147805510420e3c87b87eb215d2086153862502020154326882108da130c2dd8aff04ae3dc42fd49198376173a477c86f0645004e14686310a26004a435c05111dd20665ad8a3e901315b42b3842b81d210ac231480184a620ea3e0c5a912f51e0e3578f388eff06dc2ba905a8e93108420b8cbc8dff031478a46e9805a0de228ac5150882111c49445159292110c49043f59fb20c5202ac7c900aa1ba41fa86ff020e142c191877f0a2a06ec2de87488a2b01541fa86ff020e142c3bf8323065209547a88514880305e4200451580aa0fd437486ff020e142c081877f065214dc1918255054a03f484b863102b605c42298b130ad2195c7da8a5b0a2a)) (q (ReplayFast.packedGroup 6 0x28d6333894c94632aac3338aa694432d0c3338b4494170a548b941898a4e0624379436189f2041450541898c46460407a8188829711bc1768105144206241b0814a945f141477942ed86120c8a0bbc0f502ee0bb2510c46f0a4e041407f803107be405c290912b02ae459420347d3a1be266a04fc46b09a6428a025c04b013d0bb629382ec86b70d6c5c18b09161d16de83685b685db11bc0c4419585da16048aa8fd9246607140ca88a9051a18c432987d3217e193c2e3490d85de2352275d05301da38b226fc4df09aa13ac48649698b0225a250fcad713f91e6e177879a943b478c1aa49bf906a2592176d1551fb249444df82ec91cb0a3401280b71a224a52079c64f051a18c4513886101e6414c16185b10b6a2392509cd110b56486a507c01700520de48bb4a0d862248b2505d2911d1d27c636c8f409097027429b884b02b5277e0958bc6937f18c4944822b065126ee1e085ba912f0e4c7d684350f15212e077914a8ff715644a147e3805e3b72187cecd22e105ce0b9884a85b711bc1ee40a58cca0b74052424b9626285210fd00d0a52092a052d0570ca62e04052830f0bba087c16d430fa4a20b6c00980a5222e1ef444b830e8f7b115c29785030ad90c3e3298b87061e495c2778ea485b7199488b82db0f7a19bc78e91d912991ef63de82db814a0b6c31787e30bba40c23f1c82d222e19943368a73137e26ea16dd117105a0b6c8ec89df0ff50b6e3f184e30cda0b6a4efc4ef09c5275637b8f86906b19a44a440a5a4a2415c33282dd106a26a40098503204e02924d4c665135220b24e0c287142526a6336865324ae29cc8ec8838814302847a942ed8cca0bb24cdc351090920fe332866d107d0dde8de837709292646296917a80bf00a402f44778c5611da385c52b0e1524fe166906091e707b4479420b8afa082a31bc4970c6d24b606d8e76924b0c5c95548f3882a4a722a4cbf71d150f7684b853107ba152241ac6530cda449441a48eb835225ca44bc66d224922561c584fd1a411dae630838088cf13ac5c3442b823a4982068cc2f0acd024e06880928143012405042e5818e3be2043c08720ad02361b5808d170108de84b874f118d02663119286810f494404c84cf010e458444a8099810e49dc44b408d8a0640a2043c237099e0234329832908ce10ac17285db102a2a041b88365010e020c1118d9d00560262215ca530856446a233c32905ca09dc32985db102a402c046808708cd0b9611b82e50ed5229e1b88365208d0b9617284668de711bc29388f32279119e453823681330264018820b0b99021e04385cc846f194c5c082370de614d431690ab08cd1bce32982370de62e04451c5db0c5a27fa379c65317020ca432982370f2e14c42b6878b0a8a143a11bc329011a228c2ba86f304ee487c8058897010f176c11b80870aea487c327884d06ca32cc89e46f38ca62e04233c89705cb023445185750652457c105835f20fe0b94957903885cb194c332866d10520c3c53b925716da2aa414382e484170a4c93f42098c9e072c233820b04123a9c80c819d018e23ac8ee84bf0de5242e23691bd218e45d4085417782ee34ca465c5bf1501225e44b835f22a9225e1af888d8ca620a42718b8690d70f248d4476b8cda2492390d1f3243d0236046888d0bb618b44ff92508133176c2bc8ea1013245e2046c08d06be232c177808c89bf242c26f892c8c73074c5a244e38c1239ec32a408d811a0d7c33684e31386449416d86550ece1b64390893e89c70234959835f0cda26a431c90990dc21dac84a408d811a4942106d0d313a90236296808d0a0647bc052d19115d10236296922b011a0d7c17788ca811b19b41af862d132202948fb88a30aea449492b808d0dc21dac32a84e3218a19348d3408d841a02340d282a2811b225c4ef89d9011a21aa4c8c32920ad25ee6f38ca503e6390a49fd099053a35d4525492589ea4382479c0fb0311138e27a84e315e522862e888f306fe260242bcddf1c12079471c420d92e6215c4bf40a18b6e0284059820c912b199444a435f9142415c1af8012912b13bc44a491f8026415a48cd11b079e1e2a477c4f509de2baa3eec5770af21f72463c4fd14a5229e33284f509de2bba451c6530b990bb617682ef120d22867ec888c912b19b45a648358cca2e1c277883490ff22344a8887e911f45bc6ef48358cda2d3441a8b2685bb0bbc16e88f0911b254482b487f861a09ec4078a0905aa38e2435c06b184920fe2718b6c846b021c845865f0469203e40788c6905f31ac6378559189515fe7b5857e88f711ec757482b8b564ad2413c6311f55209606283e2904319d4459481b9e5a15b240cc02318f6079464b480f95aa2b6456a880e8e771cec840457f832615fa40bc28f25a10a060258280901f09ac4c8480ba106424c81448018b7e004a3fdc66d12691fd60ef8db723991f8e3368a4a8f830a9c0d990f689b738140f0825f0649134626d894b127e134449b47b38c62165c94447a784d61fea3d2c1091ffd1e763ce86750cee2dc23cecac10ce62b2a35bcfed0ad90bf601b86b682fb06040be8894831b0bf44468a7e803f063469a83ad003d1e4e1a88e9120f115262a480c883c7031c0f1478f96de046c53a4135827604d23bfc10909d104d609a8d148ef31de4181830114f11de650582ff1439) (ReplayFast.packedGroup 6 0x7721d9c5db037a0dc440a42ed8bb615e40da859a841b188c426847280c7083403142af8cd219bc23e428392ae0b8c4fb41898faa0622131ccb11419072e3288a0a838b0dbc39040afa2aa23ac057817788fa2d04333809e827f0dac38a40af82ee0ecc31680090c96429c7798a2f0b7a018426788470a620ca419182ed1ee23ab441e83071e8a13a40648fe70b1a16542cb80e10f16072c3d6815b0a72145c9068629050602bc157847b027e21544cc8a47190902be0e282630ae6175c49e8917015e24d22ebc6670bc6175c48d43b38012207c1d985c103110ece3d38009031205dc0048ef3145e133c43b86f310560b8c4f989d70766277243bc177145e3bcc315884706520c8c1768f71060e292413e8c450f16025428c8d3d080d211e4df81769057254c3338956903f05dc2e4800900c206223d3c00913091bce49882e313c11bbe27b922089d340fc8cb8397067e146a0cac009063d05de0ca820d02ed0656337817782ee018c0bb8673032a258a23ec96705c628120c4c18912a90836173890c80c7018c4a5419582ee027a0c4c2e313e905de0c481770b7a06520bbc1771de6070c808859716ca413a0bbc1771de6192c3158009041a06542e1850b0bea0c8c19483071ee220f412d827d01c2211c23e84751e8a48342c68edf057a0e541f1874908f604fc171892313a511f6325862b06e911ee0f381ef16150abe52281e703ea3132106c17705da3bcc325862b09f6141c29a85c906523dc441e825b07320c8c18392790cc2124424485d9241a1d2415780a705c608344ec4263814e244a0e2c0a7122905de087832306123bcc325862b09f605dc04c86f282ab28f40aa8b328373179c5c84195903e00260dc819500122224333887c837311f40e2828d0c621e9c23d81b90a6203f40819074846f3b140818fd90c9e0a347cb90530582047c11b831104c6476a11bc013060e08da0dcc47b0f4e11f40e2828d001216044158fd9037206cc37784e910c222542e744e99fb206cc0dc84e8905711ec3d3847d038a0a342c08a15051a4b2a23dc7a70c9e07142c0882b1fb203f40818245036611ea415c7a710ee23540e2828d0c9e3f640dc882b09d523560e288771fb206e414687a709d60764004847d0b0213a627485ce90ef0714146858110ee2852415c631105521de3d381c5051a16047ec84eb02123e5a3d3c0090f4b16042e347a382021e92275c64f09d511f60048b80846b0b8c3e741c5801220a41718009032a2d0204fc2e31401018e17189ee801300242c08063013e009400b80271fb2071408688b90469027e32c80271172192c47240638012009400b87630c96018c77840098c9618ac2c08009214e3bc42848505013e1e8c146814b0f4e11f400982e910ee272c46a4877931e272c0d3887715791e9e004864b1de214143d1850912e51e8e004864b1de2142404f85250a0a133c3d3882312da0b8c4fe85710f46418c4e947a78012192c7788509013e141485387a69207101c2ef47a792da0b8c3d381ab13b221dc4f447a7899e27f43d189e312d61e9c4e3447d921e040c7ec8ec5036611f2461c9650cd6240a04fc0090c963bc42848505214e230c4ce895f0cce250404f896092bf24f404f895e9187230c49a49e38352069c4b5414b851a052c00f81b31fb125ce009888492db25b44b949cb8cce19d44c78abf1562069c43b49bf8c963bc4282810e92e70b8c4f1496d8cce0b8c4f24927835225b2487c64b1de2141407948eb9fe6199c41748c38cce24e2004c0090ec63f640d988c291ab0ba455748c3900622e6146864b002642b42e0801e916b28d44a4482f905e0b8c17489d0905f43ac483476394721d2651b89be8bf709bc1348972841727f40d4820a835706ac47588c48357069c0d588d882970a34122814a85c338b4780906b0586030c0914245851a3f6408180fd1f2e38b20c4d29302f705ec17482e3139505ee46a82e111f9052e922801f803e453c8718e2c803f0b0c160922924f10026401864b0b0200241468fd9002648d445490ad1c5900260c4858103863bcc18b814b06520c8c41e8f71060e17ec13e80e90012007c53c8131092e053c25a84b90576471c51e82af148a3ce40b285590d5e1cbc29f401f80120ca47b88ef3107a0bb42c081c30aa249e4098858112864a5c0d381a9150e14ec4b7400986520c8c183827d01d2032c7b885fb1de620f42c081c31186125c28085c90b3a0024098811d096a12e40888cd50066007c09b882f160a243a00fcd8718961ed46c240099de61404194883d0b0222d40048cd518a60d3c46881ab117100267798501116a16044a1859d092e0ca441e915f064618ac15484b509720aec66a8f450012007c09f813702ca06144938749043a1d8a004ca3f026e05ec6478cc9199e330464182450832002251fc01f18b6075c6c848c386523bcc41e82ed0b02070c93c8a5b026328fc62581311a1d082e4fe81ab1185052e0c4858103863bcc31586590a0e1724194915f041614d47a2814b0bbd296e2c08a5a83130ca40878f0d0b023bcc32586590a0e17240c485ab0de529e62c089430cd24a5a52dc9430cd2422251ec15518dd05ae51e816a948f04ac0f78b5e948b35fc0f78c4a947f04b409b8c3082d705ac8c58c5e947b07c40f381f518e928e617189ec857b12bc15e4a378ce6))))) (q (q (q (ReplayFast.packedGroup 6 0xeb47e98e0a86cf3c5492f4363962602742ee852f06ce212c62142d1801226a4168435f8b82004a163c2ed0b864362157c1bf06bd052e32590b10295071665982c6836b07141b4809d1e9a03bc20681b4838b0d8c1b481c5055d0d8e1b48362855f027442582ed055d0da604480ad0176425c2058fc306d211921b1c5db037603f43ee859b02060d8c40b80308dcf0a248dd83030dda1b9c7734813973a199c5d0447d8c96004c3ff85c108fa052a3ffd0ad00251fe600488dd059e23c23f5ce7f128e355a187c30f03851f8672b8e51093a39523eac59906e50cbe19783eb21ea440c04846b58922452a173c39d05ce44641cb91b3005a049435a45ef80363f121edc5ef07b50e1e7db83871cca168470547c78c5a171a266c8db099a46b488e8974899b25548d689b088b3133400980090f8e116446747c780120b8c16788e28f4f14c48b844cd899a002492588f68f4b06ec92c47a396223c143d0c7a10f4627623d0ca8b16220a1c49987a1214e28cc6b382cf06063b3c77347a3802644423d0cb11001229dc2668669155e2be40098a2f214e27645758ee31acd0bd618182f48f3709ac2fc46918c1e1b2a2fcc1a518450c6e2fc831a89032c046f883b1074a31a218dcacb11fe09ac4c541bd802e42120dac1bd036a00c216bc3ed073e1a4437e8705065a3e7c1ab859d0f4904ee7b58e8c80df04ec18d806f05ab002416b82d486373b5478b8e55025e35243e48f8301ce0c6a1a6cfd9229504ee78b813b1e4e039c76a87c906372cec1e1879a82773c9c09680090f423c5c05880e501ce04ec19383cb069a12046938cdb063635146ac87c9042e07c41f68509111622cc91788f88f43011476080e7016241a478b8ed7078604ec59d879a82770024096813b1e2a35723cdce5519ea394c72786fb1ca11e560ad80ef233106064a1818104b325a446689cd034a262a0bfc259124a05fc561434d869a140403b80750162006409046f38de61e1e44e817f25aa2b123c0c4b9024905ae0b587948ee305d493c44bd872a16cc3af84bd248d0e2e316838a86cf115c1b347638e2a2cb4389475b87da3ac47cf474b818a02c406183cf1c011c86067807e8e2b104c1f3875a869b0494093801919ad008e1a680230e2a079440c84a118651c5663484a11861008e01181f303da36fa1a6c34d0942348c6978c34868f491c88583468de7199c44f42ef85de22ec47d826d12790bbe177898715791ba603b80750166220a34fc8df0cdf241c33a89648c47467c2b344f384f63f5c07484f28b57031c7b6458d8026162626692d88a2b40fc8d9856a89e7031c9124425832e381411843f580321ba21c5c5d91d450d3640c8dd685df09bc4d242e787320e5c05a91b08507204c1a6427999f230941d18cf684c7015c02e8c9e846f10942118e6c846b10b42fe40b98e9616ea057c4390d3d018e70684211c29007e28a88728013007c014806305ce020c00b8027016e002405787eb04f202e411a8d11051a193c47291bf0aea18b48228263227208dc14185311b990b9e00f8009015e018c05c828d0c9e23948df8025144d0a0e465912c846f1ffc1778786846b02e42de800881730a3400f80bb017202dc05680250fc234443b740af8012007c0128063002602bc84b8a270a0614b456f907a815f018c00f802711721e6c4294063803e018c05782ef0469018e031801f002e009432c811080c7007c0318025002e425c08540af8f020b9c3d5406380c6007c05780090b863bcc3b8850a815f005c9464009803e002411b80af0ff108de17487a0815f002400f8027015e1e8445c82ef10b902be004801f0f8e0b8c3d0401f8de6007c05782370aea36d47ec4237803e02bc14686310de6441c337804f0716002405782370de6007c14687a30b1219bc02782830c6248d413d8f9719da414c89c85c10f921c541fa84ed0ee90fd647f867512a508de11b80af0de6007c14692331fb218c4883838b8366416c01885ab039508de05786f3003e0a343d18013071617049198fd90c6219440048827115248e450a862320a63cec11b91391e5e3fdc7b88ec10b1a1dd427983f48de702bc379801f0cde11ee02781b708f636d2379c6f3003e002485882828e2b2ab417489108de7007c057801305c342b42e341958b323f6200fc195003e0b842de90588bf317e41348eec8bf322fc136895285c300240ca82e08b1324c41748ab685c316244ab82e9159d065600f80af002616fc057801f00261704004819505de16320cac0af0012007c00985c1063d007e0c480af003e3f640ca85971fb20a3407e82e10c9617e20cacfd9051a03f4170864b032906261779256803f007c05781890cde165c3189289170119be7ec80ae8baf06ec7ec401f831202bc325828d003e06dc7ec458d92ae19944aa4189815e0624004820d050748fc4aa82e915990836146864b029604041708fd8831302bc0c4801300c2171a0c4c0af1fb206240d9800911722dd20c4c013051a002450a847d16e905de176820d0e2902be3b180af00c245540bb40af8b1a0a0c057876300120624274c62d0bb64a22141c0090b7a13a433382828b1b173405785c90ec64a944df8762813f027c4b144e992a60b8c4f9447d8a0e3bca157c5db1ea5018e157806288f718b4311857708571944659842b006111ce08e81cb1e42) (q (ReplayFast.packedGroup 6 0x57c0a24227902e00020b6c0cb01221e441f840938002037c40b404d896a04ac698400b800202d45ee84b107822b8c81f40018016000200ec3c1096e12b4807400b81b2384470a85591b15000670a80011c1a002c6758d8b00f6017406c8e11082e0c9c06580b5003a3f4438b844907ca0fa41f6825d1c1d007602680d91c22105c0408c7701ca380c11e8dff003a1c64387868f0126383c19883e907b1024e06c8e1101261e7c6e281912369024e1f283ed08660cdc705401d864e036470880cb17ba11241f283e9003a383a040c16501b2384420b83270196020438d87312416113a040c067064e036470880b1015a2f74382813924be0d9c70980ed24f2125c32884af22924aa4705832b09223a341a6404d80ba03647088417064e032c70b8d8b009a383c19883e908920e2438d871901261c3c1ed404d9c2e013470180e51b16017419380d91c2202c4040816d0eaa1c6c38b80930e5e17c42a1925f092e49e20b6cd8b02ca036470884170bd217ac04987310a81024e19380b10e0a20dc8ef849701cd020663b8d8b02ca01ec06c8e11082e0c9c06580b11fa21a7438b87050272112470983e5070e014424883371e35013603d805d01b2384419382430c0a24b46c5400b8002383402e8e15064e036470880e11c06362c0058e0f0102013470b82430c0a24b2026ce0f0662362c0708e0301be31dc02e80d91c22385419385e1012601347054093882e00e438a83e70f721c6c38c838903e61bf4387823d06ae1cec789404d9c1e362c0b280e11c06037c63b80d91c2201346ff823d01261d72026c04d1c1e038406f8c7701b238440b682fd044e353a17ecc7702d60bf46e2416d81b23844341870101263da2005c0e11c0603647088417064e032c00586830d161c0438e816d0892037419583e50866385a005cd8b02ca0384701805d01b2384420b832701962f74005844901ba0f9470b801d1bfe01fc1b4870502d900763f384330cf616b400e4369816a0cb412ed0cd1c1505b619380d91c22038470180dd1c2e037c63b873f01271674375400b9b16037c02e80d91c22105c19380cb0e361c5c38280931fa23d8c005925f1af60e0404bc49701e9024e0708e03016a090c11e8e171bfe024c1f1802f2369024e0708e03047a37fc1218e1701be31dc06c80971c21000606c8e111c2a00040498e0f067a0da467580df01c231dc7018243047a05b470b8dff0e3610cc3438097812e0fdc12e8e0b02d62cda1b4c3750d2e1c740b68e0301ca0da463b43759c2a00040498e0f067a02b41b48c7701ca380c121823d1c2e37fc21983e50f3e14a46e28af503224afa1b4cd8b00ce02c41ba409381b2384420b80b106d21c6438780931c0603946c58c7706eb04e492f8e13097249e2049c0d91c22090c70b871301250da619380d91c22032c22483e907ce33ac70580e11c06090c1b440019c2a000467580df01c2380c0b68c7700ae362c06c8e11082e032c38b8f630272497c6bd86cf1c2505b619380d91c22037470b85af0dd5000606c8e111c2a105c19380cb016a01ec0008d3100b205b434c86a30e2e1bd422483ed1c1614fc24b849f076e384a000c0011b150da65528e1681272a94705400180f603647088e15082e0c9c0598369092e0dd47e88057000231dc0728e03094a383c049820f042e084c6e290131bfd129602b8c7707863b1a1bac32701b2384406580b50e2e11241f683e91c16383c1db8ec71c260eec3ee43699c2a059403d80d91c22105c0658733064e036402b8c770786203440884b90ad50c9e06c8e11016a2f741ce83691c260ec41d583a518ee382c70680e501be0cd45528e0319d6362c1c98e170ab6125c12184a51c2a0c9c0b2875f06ea12fc34dc0591a61129606c8e1106d2384c1d28e0d0756382c1ce8d8b1fe211360978d3087e3067c707432781b238441b48e130756382c1d88c77008e0e947068335015a32cc6c5855b01ca15ac3908327031a38221bac0d91c22105c03d80cb0e650da634d839d01b2384405a8375154a483c2d784b909620da41be8d311c2a039406f8c2b094a01647018ceb1b160af43468fd1047a3e4c6ff43758d360e7405a8e1707e238542268e0b076e12e4698805902da0dd492f4721816202cc0568cb306290dd606c8e110832032c07280df1c0633ac121807b0d020dd2226c3f11c2a0364708841901960eb463b80e501be380c6758d8b0c0a0fb415e855908990fc606c8e1108321a6c1ce80cb016a02c41f891d70962382c7078393075a02041f3802d18ee039406f886d1b16380c6758d31057a090c02c81610d011a6e1ce80d91c2206c4706839f22ba382a1bac047057a0f941f48e0f066e340215ec79f1dae3712133caa51c19067e0a885191af5039e93c8d3081b3039c63b805701c633ac01a807b1b1603a470180b1015a2f7409c925f06ce384c93c80ed092e12e425a84af097638340318e1502ca0dd413386830d0e1c0406c87211f6e0e047048dff1c160cac15e819f0cff0144018437581ce31dc6c581391c26497c0589279097212ec076836717ba0e743ef805109220dd4086869b2295099e02b80e701d2032c056806d02d60f3c74687a30656099c33f48179eba497a1c3d25f24f2125c25c83871c19205609c8d8a8fbb04e463b46ed877e1d7a206c1391c250da663b8e110362) (ReplayFast.packedGroup 6 0x3eac1148cb71bfe380c70587df008e01fa003cbdd01da048c89c84af0ca235ec0318e0d1c2a0594069803502a2001c01d808b054e040c083805f02b600a404485371c1e0cbc2c8837b1c15001e01a80ed0246125c03e805700021ad40268e0b1f6e0cbc3818705000e383a02fcbdd03263a3465b83451c160cbc707403b9a662184087400b80ce04e4709881700c6000c70a816524be03b4069816f0fee33ac005814f0299002e07a84af092e1b2470680ed00ce00d40058e0f00761ad40268e0b230e0fac85d403b892e19440428e0d17ba0a9c0c9804f254232dc7d58e0b0fbe083c0608fb6801703d425786c90ca202140768bdd10663a34153807b01ea125c0b780ed00ae000435a804d1c163edc3818705000f1a3c34e877d04763aac708400380ce04e470988171c2a059492f80ed01a6015c0008bdd0c4e1884312800319d601ec01a800b05520ae4149828d1c121ad4705804d00763834031808f000e35ec0428ffb02de03d489a814f00be3aac24b80811d1a38444389006800f38540b280d302a2001a047c0c304761eb434e8497008f1c147db40078282382401a8e1500ae011c0408dff048e001a040c07b040e46d41078e17011e093c340403b81da2f7425c812301ea02dc6bd8151065e383c19e91971d8e3a344dd8dc5236a00ec6ff404d81da1ad4705803500ce0e743ef83ad09723b1c7088fad1c1e431c0a7832e8017000c675862100ce04e4709881724be03b41b386c923221e046bd849700c6054482e800a808f35ec704800f1c1601442488111054a371401d92031bfd003e704803500f6015c0008fb70e061c14347869d011e0904107827d1c05002e706806717ba3b4c6e2800b1c161f7c19683810e061a3c7cc877d1c061d2c708400b8c4a18842488b308007189431080670272384c40b8e1502ca497c07680d300ae2f74024800302ea05bc6bd800b23221e0400792b5092213e474a87df14ed003e0318e0d092e01f47048049010600040a7800d033a00c4195800f07021c1434e8241049e380c70b822306463f02007c39d03621f7c1fe91a2801b383403e8dff048e050c66386a1001e003438286c704060e0410781b11ef61f7a005c16f009203b4149828d0e16042a003c2f300fa051c0b486a90a79000e02480830c4a188440b925f01da2f741b387ad05720a4c14681c5092e12e470487f702220cac70680631af6124403e87df07021c14663869d1bfe093c8da8e168003001c0058d7b000233ac0a88d8a8003000c000862700161474294865f1a66001c0a780f1239e044c152828f0141002e003814f000202c407d40079b16001c67580d91c22000c70a841700020c9c06580b10ab2011c704800b1a620134705925f025e024a026c3ed220a1df2023c0031c2a03647088559000202c40238f39063a380c0728c7724be04e407b81231c2612e40408e0c808f000c70a816501b238442ac84170d5e1cbc2a086631fee385a003c0d91c22000c70a84170002032c05880df01c231dc7018d8b00ae15640b280070016382418e82411e721abc3978f630a7e025c6bd400b81ee4192003c0df24bd000e02380071b16000405880df19d6000c0a880fb1af5001e023814f0007001c70580010006362c04886250c420c9c06c8e11019602c45ee80e501be380c675803d07da1df400586930d2a1a5c35886d50e3a3e0470b91311c120c74120818304e610fc3d6869b0ed1001e02680068123058c0b08e09209234c2026cd8b00060004312862101622f7409787ad1a61011e00180010c4a18840588bdd0f5a497a005c0010c42189c0598bdd041e084c02340038016362c0018e0d096213042268e128007000c70580df19d600f406c8e1107da125c8a487030e1e1a3c048400b8006382c06c8e1118ee0134706925f096a384c37d800b19d5013625884c10265000e06c8e110006106420a82671c2d011e77a8dfe8007000c003ce130796205a001c0070006133c00086210c4e02b4023804d09920cd46598f0a809b00043108627057203dc26084c2800f362c704800718ee011c02680938796384a026c00718ee03947018241001633ac03d849700020c9c06c8e11016202b40978d3109823c547068cb300ba0cac3b5400b81be31dc6c58007809a1032001c81518ed00066c5800118ee000c20640018006384c000832701b2384406580df19d6362c2ad800b1c160fb4003819f1c1e104c4ea8712800f037c67580d91c22002c70583ed000e38340018e131b1603947018001064e1df434b871d1f02385c09783c3241e1304698400b800e383400080b517ba0cd41dd84bc800f037c67580031c26000406c8e110016382c00383e507d2464c707400781b2384420a8d8b0006384c000832701623ee438d87190e0a1c3c3478091000e0e0424b84a101cd024606f8ceb02da362a005cd8b01be33ac19380d91c22032c1f6803d1f721c6c38c87050dfa1a3c8c48355012234c423f814f1ad1000e000800b1c1a024c6758227028a382c06c8e1107da039470183270006385c7c087190d1e0af2001c0d91c220fb420a805d064e057c6bd85191c1e3dd424b800282bf00f406c8e1107da362c0728e030d7609048988e08828b0f2c11340039b1603647088415064e032c873855308921c64353870f0d1e05b43c880031c1e14640cf92b71af6))) (q (q (ReplayFast.packedGroup 6 0xe5c1cc802f03c50cae779916900420cc4010916920e224244ce82832366417c55c81ef1cca0eac73c402180420caa193c66914d5091622f83f9104505560aa80011bd207a4653402180420a64778861f14360c9c817852d00a2042c0128244864f45a41938b43064e00848b490711de62d8487e8a68859b2d8c5358b45160e257423584d3059a4092193c02122d241c4779866716c629ac87e8b44804345a41938a21069a49640d180130b863bc477991690bfe0cac50d83550c3e40bc1b381130f620d248e7837500422984455894f135a0da458e40218b161d14368866712ba2c8c45789b704d600821bac06114d22c8445689b506d3046c16c8cd8869b45a41a64367a0e23bcc8c8432ba2d20cac5bd866716f10cae1aa916920e23bcc1958a6b12ba46441b3432ba2d23bcc19583551de641c48c8866700c20d9e08d82d909ba354a1aad16920e20d12193d16920e20c9c1a2cb630cce2d82193c47f22d211ac193801324b2170c0d1834506aa2de45c5824b06ae2c821aad1690026170c92c81a30cce0d521abc35121e6266a125c0130b863bc43108a1b04950d565c6881d21022e6a1a2c66906890c9e193847f021d0d364fd866713f10d163398b9e866f3acc194432f83a60cba198c1d3059a0cbe26d80008657199c5344327943627b218ed0c707250bfe17f8a16863306944d14305817633b405742fd94d20dfc52842e985b20ba451442f58f7e328a179c1bb054d0bc60be888a85bb0a3431884090f810b560e98a3a85a722dc13688f882fb1e1c135817d1312224a15ec373123a0ae662992a2856308b472e42ad804e005c0e042ab8ade24fc0d4909c853f1e2404342738cce0182133c0130b8611f212ec47b0aea36d2030c96500c220d2005c39f0015093e6db842482ef0dac0bb40998c3a0262123c0092495053631a814c848b235c19440d181da034204cc61701310906029897c80c3230c4b280610cca258a030c061143614142848935002623641228009059e23b2030c8910f5208f412388d90ffe0d7c009895b0a12018492c8ef111da46442e181a31e22187c12091ab12a624d42b781130f6223144948015802a1612123c23d0532043c51788ed059e426436b86e3050a091c49e8ee712ca0c0c47a42478532409c0874245847a23d48538ee31279090615487ff00260d7c49e919112b61fd426b811b0c8a2594120846b0e4a1c7c3a0872b094e12a429c853b1292142442c8d390b8624a42cf907912a509063ff908f127908f692b8962820718c4325828d1de63f64122810304773e5c1788faa844f11b427b90c522363b44263414b81e6052a111c5f51c8d081e0f68000840719cc0c141f799be25920f8c26b04da241a0f7ca9101ce0c120f5c5ab1f7d079e7a18f36838b06947a190ca836306a46b2419f8fea01fe0e9807e833b06a413781fb053e1b020c1ca9d0cce2a6a0b6c863167905a628185071701058e80f808682bf226c86041518a5a13dc2b6414d8c7619045b741479c8e37ac0f98ca8828b42d464d41438c5a49b209dd29912ae26cc0d289f6826f490c4a241338c7a11ac3094035806a04cc16c8966806b002401a413380120b7453a412d8012271417187f8824b002451682e911e1044e084877f005e06cc96b40358cce00d207dc0410f29036602480ef02ae042a021c0430d3e0c3406c8caf026e36a206cc0431e7a0c34049919b225a0ac447040438086024c0968093061a010c08982e901b203f416a8add20e2049206cc6c501b204dc64040d983ce0aac0f78a0718da3d5c64682f318923fec56e404380863b64049919b01b207ac07d412d9b1e07bc62c41139c3607bc65740fb9b2a04b46a340d99b1e04b469c40b78cea29ca04bca7314d6178c537409385aa025c88f92832372097c18985c1003601cc049409785aa025c92c82d5016e0b4c06c8ef10c8e358c74480e780522a4206cc0b70d3d025e04b82d4816f0b5406c80b703ee07d404b8dda81b345a470240b7816e45a494180d91a2e12ca06cc0d903e24a0c72481e101660ab47c18d4681b333746ed8d631bf645a40ef9283003637b47d783191bee18147c740c1950a2b6a05bcc9903e231b404bd1691b6d024e0ba8adc812332a40f68e46811f412c65440818fea000203fc2d90001011e2b985ed008d018e20a875a80bf0ee488c405791a6069c4b7404d9a4a31940958d82808f080414482f4807706ec13d403594e20b644b140298bce17944ac400f927218e4526400d88521bb2005d149007a0fb450e40018002362a003cfa90a25000e07686b4800300040018f2718ed000e033813924be384c07688171c2a000c00384b90f02048c27580c51f4a465c1cc8e0b1c1e0ef420e8e10800f000c03381391c26205c92f800b000e00ec0ba80c3016e018c70a816501da034c02b8bdd029e003c1538107005200d425784bb0276003201ac1250a1a192c1604029829e38246bd807d0aa614c4191815b1e96380c18e8fa6801f05d40a780c31c2a059407680d30d6a00340928a831455003603387df1c1638246bd80631c1a015c5ee8497095e12ec0078ceb24020032003c00b00ce04e4709881700c6000c70a816524be03b4069805717ba0d9c0918651092e12bc89c800719d6020c0248f251d4200a487684f91d2a172a014c0831c1a2f7415381931dd6) (ReplayFast.packedGroup 6 0x7120dac0091e821b7c39386d71e560cc416d81b504790b6e17d8f3f028234ca0dac32504ca0b6c0da8ba3202a17e40a08f4d13710b6e3c5832501d226443cb827505b506d65d18201036a26e2198cb6b211e2d2a0dac1b506c6173a197c1a520ed0cae201907301de1ad203dc07b0cca19b4440421d821e18bc8d342038c9e18c47fc8343006105760d28f9c82a70694030407b82a601ec301888082a719ac03d87fd00f6180a03ec15d209d01ee03d807d002a1424009850502a61f0c09683310fd1054e00a850900261f2c00a84cf09fe14240098153025a0cc43bb821d2251054e2ea86ab0db61c8c0a984830c2204b414e4153a11e1f1203ec8870cce21ea03dc32b00f60d7c13384db10ca01f403f832e80fb1f9433487d880f710ec101843b0c5608747a289ed00fa01ec1f786f10d5a054c333877a86633ba41f7432f8f5e19a43cc432b910e19a44284025804a00b43e0923484e70c1c85b412d825a09cc3fc425189fe27b2096c2d905c600244e186670259057e28489ec813711b4195885b0136041c32c80170c5e057c44d83650c9a17120afc0170656420c29a846d10b6041c07f809b0c5e0cbc74682512456057a197c64d01360c82195c4f705c319645c0429596f2074c52e409b802e4b1404d41bd9eb208e204dc29506d60b82044cdd10651005e0de862f0136005c04482950ca211b40c984f90afe3e5408e9083196d0a5627c9028837b06f400b86590b8d06f604484f908da3e5408e8fbb013619443178ea921060d8450c91bd0cbe0a5405040898662005e04d878d0af2176c00b8fbb06d638742c880a0802f026c3c685770af211b40a186590ca200243179261023a48ac2968533002e0ecc21540178bb6005c05680bb037a4b7c42284610b260222190c6590b990406080810a852b006c2db409b8c4a0a3414a832b0136213419090f902150c86195829ba0722e02149c29b0fb5026e04d832b052a0a4c146832f0b9e13e470e832102150cbe04d832b052a0a4c146846d09f60c84433409b86560a54149828d065e14cc2ee9177013600c4085833d1f850cbe19582950526189429985dd22ee026c01883df22d90cae14a829300a20cac0418031114e0d74198432b80a20a4c14a832f00620d7419583318cb2173a197c28d052a01443b9810a86570a4c2ed85991ea5026e2ee809b009e3d4a190c46d237a197c29a8ed30141072e0d589ae82030474328810103960ee48ab41cb87920406016832115464674643862f023a19448ab81010a66242c23c82950b72072a190c01908f2047414a802d0ca218b479081cb02864832044c089010633ec0e4880685af18fc31b8b6e838f0b5c7f7418f831e071a18cc3b91f650bf6296856685cf025c087424b821e413c8f5901083eb02cc7ad41b1a4f627c4372419f8b324152089c3570c2206c204bcf170f29015e04b805713cd025e0d48318804319cc8804015804245a48388ef3012e004c2ff87f524b2170c0d1824b05ce005408981f5206a1d0c39382fd033e0d3452a42fd9282423c49c4015812e496417381b30496068c00985c3004241c400a8957206a1d0c393880b05f90056125809722d23bcc3fa8021002a01fc52f40158ce60052173c2e706510bf64a0894d206624e2173d071012e49647798f0d024e3c4456e41f594ca01fc4ab4097802a025c77981f50cce2712125c667002907d6010809722d23bcc190827311b9005604b802122d241c477982fd002a07d44e189f30236170c17387a283eb004c3fa80610b8601fc531401585fa0084778861f22d241c4779856f03ea0cac00985ff0fea4964030919103463c4403f91ab14ba286c00a8a4b049611ac3c98a40802b22640898ef712fe0054520432b812e00848b48ef313860184190c4db00fd0b9e1bf84e105ce46446b641f59de645a401080970cd2280c0fa8a7285fb025c010916920e23bcc52889e903eb1fd403f8060812f07d404b802120e23bcc03082fd03a62944171902914963b8c50b42fd9de645a404b806109b60b8c00042459b7a413a0fac32b012e0a64779832f14c60bf42e185950b321e8419b806103ea286c913810e83eb41c48b4911900423bcc528837f14ba091426c8481064207d465f432f812e00848b48ef30662018217ec32b012e45a48388ef314c625fc2e185990f42446403082fd034a0b8c6f1432b812e0d2401080610b0e06a43a286e1059f0b8c15140978cce008416785c31de645a404b833106560d244ab90fb21360d4a167c097065600848b490711de64464197836706d22d641bf82cf09c239aa1b4cef320e2025c195832f06ce111c16784f11cea117c1aa83f91f510d9e6b3845915fa046c26e91911aa50d561fd845e865f286c197829915763474087432fa0e21ae204bd0711de6295419785c30eb2138401090711de629542e1875906fe0a648b48096865f3bcc53280211de60a6447881a9025a498a195c0211de2187c8388ef30656199c52a832f14ca15bc47886cb0e861c9c43c902f069b423c526432f865641c4779866714aa0a640108ef10c3e45a42e1875906fe0cbc04bc12d012d0cbe26c84d314be40bc52640979cd6417c04b8e7c86570084778916920e23bcc19585c3059e0cbc3a4861f205e0a1433389411272255c235856f0f261fbc4958eb911910cae167832a83c7)) (q (ReplayFast.packedGroup 6 0x167432d839d07920f3c0eb8bf917fe2f3c2ac854900c62f020ecc1bf00d2185430d82c4837f06d430c85b5037e348441e819f833e2f1a0dfc06905760c8c0dc406980d21974317863105ce27ac0dc827704ea1edc31581bf018a1fb45c041bf837209dc13a87b717620c8c5e48fc913bd01a6316862b0c62070c03484cd179d01a63168068837318ac82c40b98cba18b4317865b01d202e405d8a0f08c502e630b8615002202e20dac62b0f8d067e5d8812b179106560ca85ed0bc62e520cdcb89056e2e2a0cac1b9171d05f63d18a7b14ee162400a858d0f46199c22c84ff0a0a359c54689db1dc62bba071c0e30b99033e067821704e105d6677829319ce33c20a5c6550ece1b6433686530295058e1238dd0829706d4416411d9b26313a081c5a11cd903f6332813a81c7038c05f87670db2002407e808703460a8a07ec0fd0b7e038c3298103023a139426f81a502a2265208ec0e301fa040c08e814b0cda24d40d289a102a314bc915414b8ca6047407e8b38823b038c00484e28207038c00480bf100a1d9a07ec0e30aea058c00480bf0ece1b640d18f37015503ce834915d0b35038e41685bf000d02fe82b8653170219b400480bf01c6194485080f301fa3f649198013051a231c12e882708da285207ec0f30cca19b407e84cf09de294c5a690c5020240e207ec66d105a03cc00486650caa18240a88b4c81e7199433690a10ca2038c32980fd099e13bc27a8a1b169a29dc862903925b6115422e80f3020103f600486650cda428432880e30caa18d45cf80fd105a18245a684f7218a40e450d810081fb004c2df845508ba03ce139923881c719b4004832306120c1c85080bf01c6005c3a7800711de2232071c32321420ca413b82730cda002432980bf002e152c5c3856b09de13f4003888c817f449c41f8654815719b4576407b80f63f42051c07b0cf1021603d86a2810701ec055404b80f61a62012ca89030500360fb81f1132609bc46440078b1a00940068009055e12ac7ec804f004a002400682af05060724318808504f2020c1ff80bf000e012c083850b04ba05d2003cfd900120abc012800d03920a0c0428279000e18c402783ff017e0a34179809d03ea03ca003c631009e0ffc05f80e31fea028c083822f000d02fe2b18ecd209902160a5811d004a0abc004800d0026072431882831fb2052c2b184f3067602fc045853102b602142b080fd020e013c131828d0a2203d4287864b02060834716820f03662c4c76282031efe0af43e68243046e01ac64e8c37172632820a5c0bf020e3f64027802500120034157828303920a342858651029605d4318845f04ae3f0c419849282eb194414686310475052e12e825708bd02fe05f80250012003415781c90026052c07985d720060bc419d40f38026052c0128009001a0abc14181c91fae0cec009888b249e05f42e4825705ba03ca0a5c11d0b9e192c71a814a823b18c400482af004a00340e482831fb2165c2b140bf804a002400682af0506072431880b3018e02fc0fa8563244a118c146838b142a28bc2e740bf818e02cc0128009001a0abc0e48465018e02cc0128009001a0abc14181c90c62158c9128463109e040c2e74025832a02fc3278025051a004c318805101da490424586291426286205fc1950b91026605f81dc804b0a3400980990c9e414c1618d11054e0764327828d0c62484c0cf828d255e009204cc28d01320b0c32585cc8133004c68885cd01320a34318864b058a3dac8a78f012582006c77984912569003608e819b001a0cd400981bf02ea344433f4175801a0cd4009828d1b56066c08e82e505b205d2172c3351b560a3400982e4837f0cd46d5828d002606fc172d211018e0b948ff82c8837f0cd46d5828d002606fc16cc0c705ca0e448fc41bf8c62458c899411d801a0cd46d5828d0c6204748a182d9097e2b9208ec00d023a16a488c411d801a066c08e9163066a0144764419b801a0cd41468013005606fc2be819b072a0314172876e837f00ac8ae83351b560a3431881bf05b212fc31442d9a422031409141bf8056009c00d833515ba12441bc81bf1fb10036006828d0c620b647ef4175872a0a343188ecb097e16d48ee400d82ea00342da8fda801b3f6c7d68631051a414c25f800c82eb05d4157d0691fb105d61468013055e05d41cb8395018e0314779831109cd05d66d5828d0c623b2c2d485b5214a2a0c8298175097e048a157c0091b560a3400986310b9a173c2ba90450b6a0bcc8528a8304f6344491b82af101d0b6632585b30b99044e1a881a90226008616c8020848f47b47e641258dfe4872034c0a51ea900860108035831200d2010c0090042049453982e9002a14240344125825a049400982468043002419b8009024a116400a850900410cde33a866714590496092812c86630d3c15c4125873a004c09280090cce0ba2120c24116261f52092c39d025a004c0924325909e172216dc5050029057e0af801481030d7c040429399de346c10a8dd4838b43bc08741b593820a4a00ec429003a21020d8c323154e06c43ed8919002506c617d81c516d60a640da8a71025a06c20e2d11b0a6213f4009812d0fb60c8c17d8aa71fba0bda0dad11b0f1614c4143887d001206d427e87a3226a2cac816842702820bdc17d832504ca37444b189b900d6) (ReplayFast.packedGroup 6 0x445c84081a31fb1033e15487791529029e00a817d0cbe0b6c84b80cf06460ca420080fb014e095422940cd869605f2008c36d065214c40a5822d002209dc13a815b212e05241ee874f0a2e1e2a041c5090029004600885310652014e116814a8023004416d85ce8023425c05c80130a62056c0b98ee5025a1f240be8553029e0c5c1b981111dbe006c2e78015014e13fc2b0889702464724194832322a6058c0088c8904f212ac02987cd082209240668165235e020a0fbc4d302f907c627e8a1a83db140400a41d98bba0726297814a8373122c551406b80d605f2053c0a70a4a15a2053c4ff014e0e746bb8765001200b47d981c8814f195c2ae84ff0a0a0e7405390411f6616f42da81d9037207b40038ede83db14141ce91e9054a004c0f6830d111e02a20f6c9830662153a0ecc009004204b4009830d0151075e20f84231975075655083d702f9007655e8667157d0016002801c838f001412541c5800a49aa0dfc005061d06e60028346836b00141044055800a01520d7c0051d9506b60029018833f00147d540f9800a03e20ccc0051ff1065e0028ea8832700142b14191800a06620c7c0051075061600281928297001433040d5a056035208fc0151005045e322926681ab1ef45c040d381aa034c48f912324a2068c2cc9039107e18cc0a540fd8286173206ec0051e890356891808701a6247c32980d5053e49d426790d50caa1d9c36c86650cda20a484c8a7281ab034c48f817d0ca6119c44640d3923e4552067c005065627fa05cc00523d501be0378d9681531a7c2344097872e017c886406d89e205f2034c44302f9018e1a7817c80a7398c65383a31cd900e60468006800b001432e862f0c620b9a01bc3ab02f900ce2b79230800b00e400280630c5a18ac0da859d006e014c0348baf17d62f6c4b886bd1e3e1a0c60680630c5a18bc3188fe500da2f340198dbd022101a601b80630c5a196c31880970386444c00d8dbd1b71014e01c802100a62ec4010820680a7018c0108bec806f00dc0c8804f200100de0318097179a00e45ed8185175e00dc002897117e618ac034823d036a1674316862f0b9e014c1ce820f1fca075c0d786830d0a1c0478f86b303aa06b411f866d050a16bc49b8bf10f6a3e7c39f864508d60ccc2c140978c5600e4034823d036a167400280630c5a196c04b80a917722eb430291e5177a1afc2e780530b5e1c241ce8239176a46947cf8bb6815306d4315803900d208f404b859d000a018c316865b12e202a45f2860517d2173c02985af073a08e45f08fe50d061c047b48f9f17c628445ef40a9836a18ac01c8069047a025c01b859d23ca3c7c34180a92409025e2ce8039000a2eac5e58bd511e618145e985af17b101a60348097175607b45e5409783e6045a034c063175e2f340f48bda80a706d42ce862d0c56173c1ce80530072018c318823d00d22f3433684cc80d31674302806917562f2c5ec88f30b5e2f4a034c62d0c5618c405c4053807200140318bb917ca2fcc5ea897103da3a4c8f240398c5a18ac2e38069000a18b431586310b6a00e40e1805317722eac2d88bbd0c0a1f6c03081ab034a26ba029c5b5015200e40348005012e014a054c62d0c56303204bc5b102fa18ac316863120b20c5c0e1859d0792025c054860517b2305c0f98037099a033c60784d50f69033e3178631133e2342054c061004202a204bcc1518122f5412181f3006e03f434186890e021b548d280cf182228445e140538c5a18c42da8039038601a400285b101aa034c2ce862d0c56173c1ce8053181e301c5ec8f9f1efa03f2029c60500c207cc5e98bd11f3e1c1c38287350e3617cc33480dc807301a40028039177216c45de860500c200845d8403980d2001401c8c090b62303c302806100422fea01cc5b1041e01a42ce80050c5a18ac31885cf073a014c06a8097180e00e47cf87030e121a3c3458fef01fa2f140c78bd8812f01a43028061004207cc04b8bce81ab18c40968bfe80a7018c32d8053047208cc50880d517aa304401b8ce501f9035606a8bd9182600dc07e8f7d1ed103560cb80090c0a0184054c1f3179d01a600280630cb62fcc2da8bf100d202a4119819700122fb2054c063000a16d45f88bf300d22f34316862b0c6213341688bec80d3018c316862b0c62014c8f0818f03862fbc0198bbf041e071a029c05323c100164f583cf13d60014316862b00d22f5c1df80a90b8d01a606a813900d22f2207ec1f3230903560348bb081530e742ce806317762fd460583c5006e07cc06a8c0500da0cb434187011e3e0e0c2118c170b622f9c0c280a881a7034c5d9803f17550016034800517f2014c031862d0c5e196c31881c30fc640041bd83fd03790016031862d0c2e1854315862f0c621f8c0348bed176200e42e785c7077e0f3c1ce859d17f6300404b80010b7607b490280050d06106c3808bfd070a125c26884570865034e01c803717a102e607e84cc812f013c8f040638cba18bc318811f012e01a403180d30171047e3178631021d034e32e862f0c62067c0b780ed038902e693c819e80c7018c034c6310259018e034861b037e185416081d900c63e145d8406380c62f2409c8c0080c706e4034830703b2047c0df81b5096a018c05c91fa80c7076425a8c0309722fec5e480d3037e000403482a9036a)))) (q (q (ReplayFast.packedGroup 6 0x20a204fc02d0cce032404f8b81169e066c82c8051105220040438013021a3a6c41c410d88d6368c0c440c982124162050c6670059027e0ec8b8080a3014414c810e80a341640a4802d24aa199c77e8021034a0a8c36e86cd04920cba023c669045900b6028802d013e011c3ed8b87006a058c0a8822f0a5e3d0436b8f2b1dc608f423a854510720be428e409f805a011c5c380a102c608f43ed809f1dc5028682c80a10a8a06c2050c0470fb62e1c2978163050e171c0438da30a8a076403180c904e6133c7a74047a0b2004c777828b1072076411e90590b8e011c07183e11fb1011e11780610042080c3738162805b2e1c0be802d211e08f2016d0591702044c09980a102c6054c13c822f040600b40718047107100b682c8013246607c4016810c82fb1c943a6815304f241645c081130266080c050822f02c6424441c4153a0b204cc00985bf0225028640080a08267044c5c084e90fb62e045c3823b0266183c01a901d053a08f436f872702fa0d2a099c22f0fb6054c3ed8133050e058a099c23b170e04cc06687db1702080c15086d7030a05f411e418588d618f433e417d89fa151488d810e82671f6c82c8b8104062e1c0be8133047a15140d8810e82fb1844142848501c61ca40048842822741645c0808704762e1c5a381130fb6021c2e3801302fa266c38f82031b4608f431e88390fa615c40d1867d1fb2038c144816282fb11ac6d1823c82bb20e416c8828819311d428e851b1ff61312057c15d05a102b604d80fc8113170400a82db0112493c299882304b60ca2044c015092202242e0835f12120054096864702de16d42d48e5d257a0ca41918255091e12240cc80e1035e02b4863929f01f902b63b9810502b605c406480af071a3b241a6886e811317042de835f121200540968017015a02c405a848f092205bc763831d1fc20224070890282df067c08ac115193a0c7c72d411582fa0c3c64f410981422e0207ec52121ba147201cc3311ca1005e32c80170072173a078cf1508d101461818208802f014432c90590072004c00b865908da0b84862810b01e203f204dc0ef2342209408a40178cb20424338809b002e2542084c4f71436196401c810909ee005c186824b0f9204f2084c52702120dbc1b8816f054e005c07686c91e2a042c058818482df04241b78371002e3f2c07683650a4e3a8478a862108da02c40b78343030b026c3c24109802e03b4293846d092a1b243b28d3280a3164402880390641014600b846d0c9a46fc0cc8185054a0a5a01cc65905c24b6c2e384f9002e2ad200fcdd905d2318a00bc6590212005c236820b0536007c084829b0072014407f9097114d007e1b7836506d600e419d82710b9a15d40cb81b5125e0704123820d003e08cc0d28dd2841743145c0419f9cbe328c1988e688213194400b846d041604240cf8fd88417082c113852d09f6047a113d23b0417089c1a7820b09f600543ce420b844e43241a4801700120b2c307857113fa0a7436e87410416162a165c34f044e13ec00a8875044e43241a8834905950d46864834909f6005400b800900c235bc410434fa14e089a1a6c51b032e0df2113c6511702151411343038cd2080a111c5bf044505de2378d330a4240bc2a390cc8143171c2ed85cd06064b7c0bb85c702a200442ed924501410c0e2e685c7002206ec046810e856720a4181866705123bf45a3809f056642ca1a5c307019a121a121c66704850d1e0d28b46856301ac63240e18652052c07082b086873af410e433d8cd6007219dc36b0d49040e0818e7e86730e742254337873a0d6219ac39d070105f61cf817c86670e940be4331874605f218fc3a702f90c661d4817c861f0eb40be4309875e05f2183c4ed02f90bce223817c85e30e840be42e9876205f2098c4e102f904061bf817c809b04c4026405180a204020f3c02103cd0b9e0108d4285cb008485e41f9804207e2171c0210fe100161de8004833b00840ce40938012024a16ec0210bf10b66010879a83f700840fd41b9867206e216bc33506310b460109146811b170c04642cb85c648c20f7c59d03dd05160108144828f00840a342c58042435a161c02110ad0b06010897a857b008444742bb80424a3a15bc1e9186d0abe47382cb11a50aa63358258853f19dc00e4293830a4022146c44102f9088e12b8222810f021c18f41b1810e06c204fc087013d0a0e04382d684f3021c409401f810e007a13ac087146109ce043910e84e3021c1ad425d810e1e3a12bc0871731092e0438a088493021c89f4247810e1f3a121c08710f908fe0438888847b021c5b5423b810e2c9211bc08712cd08ce04387aa845f021c4dc422d810e26aa10fc0871379083604387ba8413021c5c14203810e2ea20cdc087165106560438aaa8313021c5b74173810e29d20b1c087154d038e0438a7081a7021c45840bf832a066a05ec0bd136a09bc4c640bd84d209ac56840ab84d228a2052ca9f0606298a043c08724a100b60158019005a11ca043c087014a213c04380a50ca602ac06a86ef01c6034a055c087014a062405e888d099e087c41f4087814a021c3d98653105202ac05f87670db2029404381a30c0102ae29280a520ae48ac4a840a59eaa02ac00480a4829300445c040ab8292029405f87670db23d040554149814a20b405f87670e7a) (q (ReplayFast.packedGroup 6 0x4c01d806f000e078400080851c9e0c3c7298fd7028a04da042c04302121f2464d80ad1ca2021400b806f03c2004c1da8e5305d2395425c912f011902b603781e10002042402187c91936004c01d8007063e394c7eb8145128a004c9214085a23246cc0758e4e8077021408487c9002601bc2ce81e10002010c06b8e590b9202b415e803b0289035e2ce80d7086e17f206bc0430f92326c2ce8e51063e08d47294085801642b4005859d00de010c0818085002a035c2fe86ff087210dc3f040d78016021400a81030086001c06b80e3024a39546cb81390786326a071c00b0b3a040c04280d7232e038c82187d10a45038e081808501ae167402180e31caa352424f8e5681c7002c0379197002a1bfc189839b02e20cfc29140d780160054037859d03c200040218007230617dc09280e2810b040c037859d03c20004003810d2322044c1e083d507920f3c0478117243a104421880851cca39e473980d70ec60f9c38986f70e2e19cc19c408580b609342d08d4d1cd2396c73380d70e261c4408c8084822f01bc2ce81e100021fac2d08d4d0256366a089c00100860f048c14103820604362ce85f482074644037859d03c2000402180070206044c08b8e591aae488c0864117800216841e08d4d021b0f54047812b0219044e005806f0b3a07840008043000e005409290ff23060efc872410382060f041e18adc820701bc2ce81e10002001c08190ff02260f3c08685591cd2168473c41138002062c2ab810d9b3616846d240e38002062c081849f093a3532037c06f04aa0ca4071410980260c32061c31f1ca101be061806e81e342b400540eb861e394a071c0c3061a01be021806f01e1010e17d8323008503561a28a590a7629aa069c267001503262de800a8147199c17f8a28813728b41378a7280ff12841a240439006001e005807f000e026c2e08db70086028c34f8981004200040e984b30cea3e3203fc00b0086028c003809b214e1f242e8869f004204c40358ca50a0a153c03f898300c6090464e407f8016010c00380a30d3e01ac01087c9013606ec2de827b12f236dc4c08c9300fe02ae13580aa8087028c02140af815e032465683091d0903261788331195d02be7418cab06323a02056c0e703de2572051c00b0106004a021c007061a010a050c4f30325010e0038042813f326c72a83190612394488c8e4e800f002c7798509000d010e00590a72322010c28487c908d1010e021813d026a01ba04dc00b0136142492c409b8016004c00387c90136191c2de8ef10a0a027c2a7869f13060084035806318ca32740d38373162625e204fc00b214e001c8c8809b0c8e3bc428285bd00260c343e480a900420af404585b504a63d1c7eb91f502dd026e00587c9000e004c853809b0d3e2284010806b193e078c1cc85ab02d5026e00580130f92001c18690a723221fd4046c2bd0151010e0218e548117008464d8ddf03e638e2043cc93061238ea02ec00b002a1bcc2074049801640bc08f40478a5a047c005403f80c206a454f40358a5a48ac0058505006a3bc4005852d0a0a187c95e8376806b002c77887a50c8e1722016c06b1925002e82c802d08de2e040058035008e012441c805d0c9e065c0d6822f0fb6058c030803f05ba080409f8265015e01ac04591670f92308202ec049006a011c0168017040608f40b182b301c5012601a80471dfa2d1c0ae8274808f00b45c0852d006a20a49158839010e15c41728b46807f021c03082e302c500f66528e61066239aa005c10904ae17d42e6802d00162e0406a852d0a0601247d1400b805a17342e3803d00160efc1e08b81002e14b409f8fd50ac900f601685c70b2e489c5c0400b805a17342e3800b043e11bc09f8046801709e401685c7107215cc2e68017029a00d400585d30ea21d5c39c86d10b4a00f401f8829068e086201fc83904f215cc2e987510db600d410b8829059e2d1a01ec8390ba61d5c3688ce9007a33cc0f28b46807b099410d400b86d6160400b847f03fa07fc0058ce91a06341401f821100ba0cb419b8cf30df23c347b88701014603ac01e8d0908420cd4251812319c500f600b808c80170dac2c0801708fe08541098def1bea377401e805d065a3c347b883370df21c0405180eb001637ec4348dfd011b49dc2a8400b81aa005c23f8503249e15440918df91bfa34ac251800a806b00d40168013011a026c2388d410b8d026e01681070026014606a8050806b00d40168013011a171a01ac03517010146293846f015900d6016801301aa041c2968503006a090c3bf802f08de026c0bb4035805a005c00985030a5a188c0838283011a021c06a823f046e09740b9877f0af60a3c02881b310361adc83d8849107200b400b8189006a0654144809f01421b9408b81cd03d206841128c34814315c439e876124de182a04fc26503ca07cc1188f4918650146016810701a6004c06a819b006a473c66c821e805b00b404f887e805b028411b802d013e087c13580c9021a014482c80130b7e095a064d05900a23f6405082370042004c04f80c91ee2044c2df81b71d5a433c1248e328227027c01680a1046e087c135810d810e06542658838819301447ec9233014208dc010802d013e087c13580c91a6e092471440c9a0b201440508237004200b404f821f04d6088c009405180a2) (ReplayFast.packedGroup 6 0xcc293846f237a04ec0e18ed1092a0154006827b1b8e025202ac011078e15b479e889f001a360200fc0230066149c23791bd0f9200141bb810b01de14841f98011038604ec006827b003e0252019c00500160044282889f0112008409d81c31b05008e005846f0a4e005c0448021020a03fc011803300aa141c24880750cae48ac05c85c9249e05bc76385b5202e0c1489d405588de149c24a8b3b002e3f8405c805506ba03f407a8adc80cb3bc400540558016149c237849522d24972019c00b0a4e041c2378505205e4a947d480b902ee055c2b6886b101234a492e90c10c8e1f8c02a40238022002c083846f0a4e005c04480810a0a0bf4817881b01a20b5c1a4803300ca2744011826b19bd00ce005850508de40bc1a48089004225dc04b85c10b8626dc01989b2812f005c4d38089004204c40358ca480cb002c2828349011209a403280238016004400b8089004235bc0d282a30dba1b0c0fd81f900d607342e181c316ba09ec01180958022070c09d800d04f6376a044c0110cdd021659e8063167a27b4183908681070ba464f4047808e005c04b406d826201b45ac40818022200a03dc06b189d0196008883080b7004419e40438b82002a01fc011110900e60d480630fe5001e3928741000d005683390988023004404040139bc637841988c6480230ca4044803f00220a04009845f00220ca4044828100260054012c0050259004e00280130f4d00561948089002200fc75a802500c200ec6518d9f025635440058013002a142c3ea8082804b0ca4008803f1d6a00940358ca2804b0ca40448011007e068c132803900d6079c0124011801600fc0448005002a49940058065002200fc00980150a160ca4002812d010a022422f832304aa053c18b816f096212e476f8043250247fc02d8061007635f202dc00100b6117c0aa82f521d201ac1268c4f00f61e0a042c03f12110196191832904aa3bec01f8013011202141b983290f2e3dc4002812d02de0194046cedf07250196005801306e60014096816f0072005427f84b1011a247403580a700ca22f2042c00b011200fc002801524ca002c2de8089065200fc3cb8f71000a004c0968edf072a05ba041c4b902dd00fe01f852b01c2056a01fc00b000a0c8c1948255025a07b407a81410b82020c04482fb007200542e183d5012a09f42fa80dd04560bdc0c1804d21d2021401f8445151d025600583290b86022413b85df01b9022600583230652095417d8039000a004c00a85370172022404181ed0b82170c4cb80c3028205c407a84511ee209f409681bf1b423ab404a8fa900860cac17b914f080e060c0008519009a43a403281e901ce04ea061c3230652095405c87468113002c0098089002a142c002853701f602e4191832904aa0bec01c8f711e1a096c0968c45109e050466a82f702de060c25c84b100ca0ae41878d7c814f0dcc6f080a718c902b61b98e63194e029e035891c811b070c6f08d991cbe1fec731408587aa0f3c6be4039801600140af80050026043c0058005025a00e400980150a16021400887c906521e5c3c5808d24ca05ba046c00500263b7c7d94085801600e40098015010202142858089801600140538e98810b002c002815e8103004c037c005021d010e002801321e100e6005800504a20052009c00b002a141c0098089091a49740a540138016005493e800b002a141c009812d002e022401c90c7072e05bc00580150112141c16d85c90b46117a01cc00b002a141c16d808900720c9422f40398016005428387c9002604b40448039002e05bc1cc83291ee24a9c2e44039801614d401c8fa880770bcc03489208073002c04480150a0e4972003c6910c190016003800501a6200a002c007000a00843a440058016001401d8007007217045334039801600e4002803b00de001c021830d062a00543ff835f09b602048c88179068a0f540aa80d502360adc0264043801600142e0800b00de00e4002803b000e010c280834522d602147888f3510be0ca44a8820f045608a41e483cf0782103c04680d5023603746a892170ab22292046cd550256329a042c30d0071010e005806f007200542fb911f0eda2b7201cc08d00de00e40f080850016010c16182bd107a00546bc408d815a023402180c323223522061c039007602341a2811b064d02b601c803b011a0d14042806f03c2000402d8043000e29640e781d1015a406c92d40ad800e2de40218ac304de38e47eb91951ec216ac13f827b0442394c72c85510196365c1078e2b0832315c1028e56811b002c8568004810b001c01c803b14cd00e600585c1000b002c03780430f92042464d80850c8e00140c785bd0372393c2da8038800b023408480430f92326c009806f0002001472780ad028a3f5c2d58e532422030a056c00700c2035c0714005811a042402187c91936004c037800706120cc41878e551ca2394c0028fd725360a4405681290151038e02187c91936004c72982e9063e3954728920f076e16ac942408d8016021408480430f92326c00b808d1c9e038c729831f1ca216f41c78aa281c7010c084808d1c9e001c06bc45f06aa0fe483d40ad82121f240378043028a022c3038000811b021408480430f92326c009806f06120cc41878e551ca2394c25c8fd70b6a38e410380a8810b042402187c91936))) (q (q (ReplayFast.packedGroup 6 0xf600783cd00ca187c0248005008a02346de83d30786083c08980b1016a037c0948e9722e215b42a8805c801f05f400780650b9218742ed80f2801f05f4089802b004646cc007801f001a17242cc80650bea187c01e815102ba40ec8e5809f00a2046409f81f7058900f60be802b0046044c8d9800f010217244518edb0b32497411c402b8226020a00fc17d003e05240158113001a00149418db7020a463c8ac803d00a201b40338e7d024e379c72a8a1f008206a4046813880db014400680051cde38f46f18e51143e07cc0d48c9f02720234020406780a2044c006800500ce287c0368ddf011606a4092804080db04dc09f81730bce17b424c808d014a190c53640678226396405f8d5680a30034073804782a6396201ed159231e0414941802100a2024c07381531abe1284743402b84a6056200fc14902fa093a007c0cd0079003600f800d0086001408f80890292381400080a3001d007e0898005023e00ac006814900ca03fc702815502560e640c589fb003e0b32015c00d0056011c011815d02ae0722023c11302fa0034002811f006e0ccc04180e500f201cc5a98e5a8057044c036400d82fa0032013c33305e20c640118e3b00e2324a006c00d001f029c33a8b9e801b003c0468089000a047c006800103a6009c0338046804f009c0448005023e00342fa808e804f003c0468089000a047c00680010056031c1e183bf02d61dd401187e30736045c04c855b0239003e006802b018e02cc002811f01121724007811102d603042cc8023019a0254232400d8056097c0638149001a001408f8e391c86077c017811307364564482813e801b00ac12f80c70292077c017801b1b6e0984002811f0112003404d824f02260e6c8ac8087011a009c7d78023012239bc72c8d571cfa02fe250813e812302fc3028a0301860b7c5544027a2b236dc015825f04c2022400282c1028e022c17380bf027e009c24d8642810f006c06380b3000a047c04485c9010201cc17688a30582030476d8022805704c40448005023e00040e9802b00ce003c0468047829229cc4e28a65033a0312007c089000a047c00081d3010e0aec089814914aa026c08081f71c7a011c00740878112074c2e48005023e3aec7c88599004602d437580cf0b42044c002811f01120e640a4809b1c7900ae2fa80890eea05ac002811f0002074c0478091192600ac04683bf07721f8c0118e3b010e03c41cd4099970a19d404c4087886a10bc7228e3f0aaa1d8a015c02b010e10a47d040918112052404d408f8002024404785a10e5904c60a481e081fb2c64490826f01f900ee01d845f0045049e3ba8db70581049604680be82231dd47c882ba820b077c0f0802f255903b629c85250acd03a60808e6a819f39f401b8e64810703a4067805f010639aa074c0e9006e0ba464e40e99cc20c3c65240cf86660c7c65240cd819a327c1848e5a819b0bc418c8c9c818300dc1748333193a3e8464f40af851a033a04ac1130a2900ae01182e91925009e4e480e28017493400d80050056044400d802f004e002c659810502fa02c4015801724f20494164846f0129002e0bf80810162002c00b812715b9002e05a802f02fa0e540c080b1016603b405a802f02fa0e54074845b001643640578153026204d406780cd02f609a4055826b0181033e067813d148506066d790d903a905fe2e4817d81fe01920bdcc951c960c64726405180a20072068c66b01a102de2ec85c88147074c05b80c480230044051409b8022026a055c0110155028600880a082f3004414f40bd802202f2067c011019d02a600880a882ef00440c04173802222820b8c01102fd030600880c082cf0044177416380220b4a0afc01102f50036008800c82bb00440f540938022024a005c2c70015056e008831a82b300447e34157802213ca0aac0110b55054e008869e82a300447b0414f945e002a0a6c01102cd0526779800a828300440c6413f8022174209ec0110ef104ee23b800a827300444c141378022260209ac01112f104ce0088258826300442a7412f8022222a095c011232904960089140823f004441741198022153208bd0a70015044e838800a821b1424005410b8a02002a084c4ff0015041e32b800a820b192c00541038c92002a07fc64700150076008801c81fb004455940fb80220c4207ac011159503be008827e81db004418540eb8022273a071c01113a103860088a2481bb004451440d7802209ea06ac01111f9034e008890081a3004445940cb8022288a062c0111459030e0088ada814f0044569409980222b2204bc5050015014e0ac8052812b064404c408d8b86002a03dc011061901460108009055d00d600882a8806701843338088805b1ad466a800b0cae163c0cc4023800a04b46cf802d000a04b40118ca3027244dc73a800301da05bc3b284b901ea49e40628d33011900b60058011000a04b40118ca31b3e04e489b8e750a0e14040768771209e43b403792791ca6379467e814f1ec239040f986d2804700140968d9f1daa39d40978d5101da1f5c00b9198803f008c00f852708de00cc24a802d06ba0142016c01101121f2401a889f005901566cd8c4f06623662019c00b0022141c3e48505113e0224016c02100f5007e008800b003e170c13d800d011200843e4802c803f008c00f80050022) (ReplayFast.packedGroup 6 0xcc40f98e3c800f00040048c9d03e638ea001c00100ee01d405980b1003600640ee812301f60afa000c001001600140068011021612e4096800300160044002812d001a001c00084af0972042c0848103002e4a6c0fa845f029a04840c783f51b7a01540b58013025e02e40bb400780220004005810b0212005494d812101ee12bc0a1814d08be005c03780b900f6001a00ac0010016004425c810b001a00140968003800605ba003c00d000a1724808800680234644000400da3360002003c0c9001600042fa8005020e04b407c816b00c2022401480468003001c021800d0e92001c3e480c9003a0034002801502be001c008800b003e035c0008cd50e19000606b820f0046002c002806b186e313c932805902c2036c0b78c9d0b6a16bc00090e908320934025868d1fde014c612401f803a008c0068005002a27b40af80110042007c0358c37192603f40348a5d16e2046c1428b55002e0212010c00502be070c4a182b0803f177404e840b0e1a48bc0de8dbd15ed00760068005002a001c07f80110016117c0a683d10a6e032400e85dd013a48bc939846f0525007600281c31286013200ac6770056002c002801f007e005c0b4801d025a005408d806b165d0056002800b002205a400380ff001a018401d82f30192008c1e88489052602e400a401f800e010c010847f000e002c267801f00c2032401c80f4803f001c008800d00160bcc01183d108be001406480b9038e0056099804c800f0034005801f004a042c0b48007002a009c00e803f1a7600ae33980dc804f003400f80250cee00560058169000a04b40858014800f0034005802502d20014096810b003e001c00ac9ed167a0054018802b005e0d140138a4e805f00144f68b3d025a00ba018c00513da04b400e802f9dc6060a00ac00b0216005400e80d50062032a00ac00b02d22cf400289ed025a042c0158b59000a002c0b489ed167a042c267816d0352023400a402b91d243f449d4007801a002c012810b00561d24005802502d2042c2678677003a00fc0178031011a423c00380e080630014096802f050a191408d8f790dca0ad40e980a6805f0014071402b8a7605e2013c1d30602009c0004025803e0034017802508be008c0158001250638148c78db7006a018404580af028100be0068031005e22d2018c00d00220094002802f00c20bcc011814d087a00dc0fa81e1046a000405c8153230600c471c40379fb646cc1a091e9027500be0088537001a007c012807b006e0bac70281e11b6e077c39b80b3018e022c0178465072a04d40b781750806052a01bc537004a02e4000807b000a035c0a2816b026e04d42e480b71dfe16640e984050156324c71e83311c7500d601182f302824a12015c02b006a00ec17982d5162d00d60308b2103a62902015c28d00d20a54030401f9daa002a008c06f006e007c002800b00de04b40068169002e004405980b503c20e64248803d02de01540a6812f02d6013c2c881070439004600f800d00de0014005812d02d2005c863849100560e5c0b78055029a11942168011025d007e002800b00de04b40068169002e00d40648037218e12443a9803d057205540b5812f00aa007c627403d806e0014005812d02d2005c86384910ea60e4c0b78055029a05ac0974037801605a43e44035801601bc0b486e9001a01bc015c005001604b40b480170bde12440ed80b3018e0c74232816e804f4a0c7028db70115005652b801516a100860028ac6803f3eb41878022801b00140058097001a043a007c00b021a001466a400d801604343e4800d001600140968097022e043400f8561001e008409f806b150e30dc76f84a31f5a327a010c07b022e002c08680051936393c1988e511f5a041c0e2401f801a008c0058005025a025c08b810d1dbe003c08a8397072603fc06485b50176031c05a80ef0b5205ac0cc807d0385003e0058005021a00b2006c07b0151002e00f8005001e003404681c300160f4c1df8149004e05f4089806100560084093804902d6378c8ac84a105cd00ae57381ca801b00340404027801e035a006c00b001a157c40d81490226467c56e400d801e035c0be802b004e00340808031817a2304069826d00c1009e01280271c850036006811300b500ae012800b02fa044c8d980ed1cd9002e0be8005025a003c0028031007a008c006802b0082002c06b803522b6034201ac023007a00c401a806100d2003c06b802b010201040898333006e011402f8e3d1b5e058a022c061001e035c0c381631c7500d6011803d00560014007800b00a200d400640318102008c01e8021000a003c015805700173e441568eff20220114005803080af00f400780d70042052408980571c860aec0b380bd020a03a202bc023007a00840898333006e015c72d903f0ad5015e01e80230042457401540518226379c19980371bc644646f0403d801e003400280d7029202340e180250066007c01e81ab1baa02f433580dd055603aa024c005001e070c06b811300ae059c6ea403d8cd603d200fc6670019003e0a48005025a044c8c8800f15b900460478170801f05f400f803d02a204ac81d804900220f0c00740118002003400881131a92460c728807f1ca9012608987d6807b020400783d3007a3c5c6c4856c807b011401e8ec0802304dc0a981d30021)) (q (ReplayFast.packedGroup 3 0x5540b54003800a002c0408001029e00cc0078003021e002408687c9017214c476f8cd5041e045c131816f002615840508fb1234634a400380ad00aa147c93c8f33001a059406c90e9192632840eb8b971849003e00180010102053c00288a3021d000e01980010102053c08b800b021a002400280d7001e00440648003005a43c476f85a722ce0e5c2cd816b02de176469481dc801f035c000814f0016043400480050b02070c0358015026606a449385fb00c6003c71d40158016043400080090f923192008c001029e045c005810d0012001406b815b0f9200b476f8c931c760c3c19880231f5a38f2006c0010012) (ReplayFast.packedGroup 1 0xa0204000814f001e09140008081029e00140058033001e3b7c08687c90b92045c00185b50726))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24915 : (runProg 6 (evenMask 217) (s24915,get4 s24915 0) p24915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h92 h93 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4466 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,(R Z5415 u120 120),Z1032,Z1032⟩,⟨Z1966,(R Z6554 u92 92),Z1966,Z1966⟩,⟨(R u64 Z2886 64),Z7577,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4727 u120 120) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5515 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6814,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩,⟨⟨(R u74 Z476 74),(R Z5122 u84 84),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1560,(R Z5697 u127 127),Z1560,Z1560⟩,⟨Z2276,Z7012,Z2276,Z2276⟩,Z3642⟩,⟨⟨(R u12 Z777 12),(R Z5221 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1787,(R (R Z5849 u117 117) u127 127),Z1787,Z1787⟩,⟨Z2560,(R Z7400 u80 80),Z2560,Z2560⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4504 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,Z5434,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7607,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4995,Z295,Z295⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5576 u93 93) u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2198,(R Z6842 u92 92),Z2198,Z2198⟩,Z3388⟩,⟨⟨(R Z540 u76 76),(R Z5141 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5744 u120 120),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7203,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3708⟩,⟨⟨Z859,(R Z5274 u120 120),Z859,Z859⟩,⟨Z1820,(R Z5868 u127 127),Z1820,Z1820⟩,⟨Z2632,(R (R Z7449 u80 80) u92 92),Z2632,Z2632⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4610 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5461 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z6760,Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R Z7692 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5068 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1389 u92 92),Z5632,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2233,Z6866,Z2233,Z2233⟩,Z3509⟩,⟨⟨Z599,(R (R Z5164 u84 84) u127 127),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5779 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2425 u45 45),Z7237,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3780⟩,⟨⟨(R Z911 u84 84),Z5321,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 Z1852 116),(R Z6062 u92 92),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2700 116),Z7489,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z5494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6794,Z2078,Z2078⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7744 u92 92),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5089 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u12 Z1406 12),Z5661,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2251 12),Z6912,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3570⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R Z5808 u120 120),Z1743,Z1743⟩,⟨Z2485,Z7265,Z2485,Z2485⟩,Z3835⟩,⟨⟨(R Z968 u84 84),Z5376,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u109 Z1908 109),Z6422,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2825,(R Z7523 u92 92),Z2825,Z2825⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4474,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5419 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1973,Z6634,Z1973,Z1973⟩,⟨(R u57 Z2940 57),(R Z7588 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5521 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2166 74),(R Z6819 u92 92),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3357,Z7793,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z486 74),(R Z5127 u84 84),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1585,(R (R Z5702 u117 117) u120 120),Z1585,Z1585⟩,⟨Z2285,Z7035,Z2285,Z2285⟩,Z3651⟩,⟨⟨(R u1 Z823 1),Z5240,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5853 u117 117),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7407 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5440 u120 120),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6724,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7633 u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5041 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1341,Z1341⟩,⟨Z2213,(R Z6847 u92 92),Z2213,Z2213⟩,Z3446⟩,⟨⟨Z545,(R (R Z5145 u84 84) u120 120),Z545,Z545⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5752 u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7211,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3715⟩,⟨⟨Z879,Z5292,Z879,Z879⟩,⟨Z1827,(R (R Z5872 u120 120) u127 127),Z1827,Z1827⟩,⟨(R u116 Z2642 116),(R Z7457 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4654,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1145 7),(R Z5469 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6775,Z2052,Z2052⟩,⟨(R u121 Z3047 121),Z7701,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5072 u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,(R Z5637 u127 127),Z1393,Z1393⟩,⟨Z2239,Z6875,Z2239,Z2239⟩,Z3527⟩,⟨⟨(R u109 Z629 109),(R (R Z5175 u84 84) u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1712,(R Z5784 u117 117),Z1712,Z1712⟩,⟨(R u109 Z2431 109),(R Z7248 u92 92),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3786⟩,⟨⟨Z915,(R (R Z5339 u93 93) u127 127),Z915,Z915⟩,⟨(R u116 Z1858 116),(R (R Z6310 u80 80) u92 92),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7495,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4704,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1193,(R Z5500 u120 120),Z1193,Z1193⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7749 u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5095 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1411 12),(R Z5668 u117 117),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2255 12),Z6958,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3585⟩,⟨⟨(R u7 Z719 7),Z5195,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R (R Z5813 u117 117) u127 127),Z1750,Z1750⟩,⟨(R (R Z2504 u80 80) u128 128),Z7269,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3861⟩,⟨⟨Z973,(R Z5387 u120 120),Z973,Z973⟩,⟨Z1928,Z6446,Z1928,Z1928⟩,⟨Z2832,(R Z7528 u92 92),Z2832,Z2832⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4485,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5424 u93 93),Z1077,Z1077⟩,⟨Z1977,Z6654,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7592 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,(R (R Z4918 u84 84) u120 120),Z269,Z269⟩,⟨(R u121 Z1271 121),(R (R Z5538 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u74 Z2177 74),Z6828,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3375,Z7804,Z3375,Z3375⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5132 u84 84),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5706 u120 120) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R Z7189 u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3670⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R (R Z5859 u117 117) u127 127),Z1808,Z1808⟩,⟨(R u116 Z2590 116),(R Z7420 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4543 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),Z5447,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z6750,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7648 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5056 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5597 u127 127),Z1358,Z1358⟩,⟨Z2220,Z6856,Z2220,Z2220⟩,Z3472⟩,⟨⟨(R u12 Z554 12),(R Z5151 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u1 Z1672 1),(R Z5758 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),(R Z7217 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3753⟩,⟨⟨Z888,Z5301,Z888,Z888⟩,⟨Z1836,(R Z5990 u92 92),Z1836,Z1836⟩,⟨(R u116 Z2646 116),(R Z7465 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4667,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1158 71),(R Z5478 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,(R Z6784 u80 80),Z2057,Z2057⟩,⟨(R u121 Z3060 121),(R Z7734 u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5078 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1398,(R Z5644 u120 120),Z1398,Z1398⟩,⟨Z2243,Z6903,Z2243,Z2243⟩,Z3534⟩,⟨⟨Z654,(R (R Z5179 u84 84) u117 117),Z654,Z654⟩,⟨Z1729,Z5796,Z1729,Z1729⟩,⟨(R Z2452 u127 127),(R Z7252 u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3805⟩,⟨⟨Z922,(R Z5351 u127 127),Z922,Z922⟩,⟨Z1862,Z6370,Z1862,Z1862⟩,⟨Z2735,(R Z7502 u92 92),Z2735,Z2735⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4712 u117 117) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1203,(R Z5506 u120 120),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z6805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7754 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5101 u84 84) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1416,Z5673,Z1416,Z1416⟩,⟨(R u12 Z2260 12),(R Z6982 u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3595⟩,⟨⟨(R u71 Z745 71),Z5201,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5840 u120 120),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z7278,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3875⟩,⟨⟨Z981,(R Z5402 u127 127),Z981,Z981⟩,⟨(R (R Z1949 u46 46) u54 54),Z6506,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2843,Z7547,Z2843,Z2843⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4494,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5429 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6714,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z7598,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R Z4963 u120 120),Z290,Z290⟩,⟨Z1288,(R (R Z5558 u93 93) u127 127),Z1288,Z1288⟩,⟨Z2191,Z6835,Z2191,Z2191⟩,⟨Z3382,Z7824,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z500 12),(R Z5136 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1611,(R Z5735 u120 120),Z1611,Z1611⟩,⟨(R u109 Z2336 109),(R Z7197 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R Z5255 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R Z5864 u117 117),Z1816,Z1816⟩,⟨(R u116 Z2602 116),(R (R Z7445 u80 80) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4579 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),Z5454,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z6755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7688 u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5063 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R Z5614 u120 120),Z1379,Z1379⟩,⟨Z2224,Z6860,Z2224,Z2224⟩,Z3496⟩,⟨⟨(R u12 Z564 12),(R (R Z5156 u84 84) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1694 65),(R Z5771 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z7223,Z2401,Z2401⟩,Z3763⟩,⟨⟨Z907,(R Z5310 u120 120),Z907,Z907⟩,⟨(R u116 Z1847 116),Z6010,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2659,(R Z7471 u80 80),Z2659,Z2659⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4683 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z6789 u80 80),Z2069,Z2069⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7740 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5085 u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u12 Z1402 12),(R Z5650 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2247,(R Z6907 u92 92),Z2247,Z2247⟩,Z3564⟩,⟨⟨(R u74 Z696 74),(R (R Z5183 u84 84) u117 117),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1736,(R Z5801 u127 127),Z1736,Z1736⟩,⟨Z2463,Z7257,Z2463,Z2463⟩,Z3823⟩,⟨⟨Z958,(R Z5360 u120 120),Z958,Z958⟩,⟨(R Z1893 u45 45),Z6398,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2815 126),Z7517,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4343⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4722 u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5510 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z6810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R Z7762 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z5116 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5690 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2270,(R Z6994 u92 92),Z2270,Z2270⟩,Z3632⟩,⟨⟨(R u71 Z751 71),(R Z5208 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R Z5844 u120 120),Z1762,Z1762⟩,⟨(R u121 Z2542 121),(R Z7294 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4074⟩,⟨⟨(R Z992 u52 52),(R Z5409 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1961,(R Z6538 u92 92),Z1961,Z1961⟩,⟨(R (R Z2874 u117 117) u120 120),Z7560,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4467 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R Z5416 u120 120) u127 127),Z1044,Z1044⟩,⟨Z1969,(R Z6558 u92 92),Z1969,Z1969⟩,⟨(R u64 Z2887 64),(R Z7578 u92 92),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4728 u120 120) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5516 u93 93),Z1235,Z1235⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6815,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3351,Z7772,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z5124 u84 84) u120 120),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1566,(R Z5698 u117 117),Z1566,Z1566⟩,⟨Z2279,Z7015,Z2279,Z2279⟩,Z3644⟩,⟨⟨Z782,(R Z5222 u93 93),Z782,Z782⟩,⟨Z1788,(R Z5850 u120 120),Z1788,Z1788⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7401 u80 80) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4510 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7608,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z4999 u120 120),Z296,Z296⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5578 u93 93) u120 120),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2207,(R Z6843 u92 92),Z2207,Z2207⟩,Z3390⟩,⟨⟨(R Z541 u76 76),(R Z5142 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5746 u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7204,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3710⟩,⟨⟨Z864,Z5279,Z864,Z864⟩,⟨Z1822,(R (R Z5869 u117 117) u120 120),Z1822,Z1822⟩,⟨(R Z2634 u52 52),(R (R Z7450 u80 80) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4618 u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1139 7),(R Z5463 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z6761,Z2042,Z2042⟩,⟨(R u57 Z3033 57),(R Z7693 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5069 u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1390 u92 92),Z5633,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,Z6868,Z2236,Z2236⟩,Z3512⟩,⟨⟨Z620,(R Z5172 u84 84),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5780 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2426,(R Z7238 u92 92),Z2426,Z2426⟩,Z3782⟩,⟨⟨(R Z912 u84 84),(R Z5324 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 Z1854 116),Z6082,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2706 116),Z7490,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4275⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4698 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5496 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),Z6795,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3231,(R Z7745 u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z364 71),(R Z5090 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u12 Z1408 12),(R Z5662 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u12 Z2252 12),Z6916,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3572⟩,⟨⟨(R u7 Z713 7),(R (R Z5190 u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z5810 u127 127),Z1744,Z1744⟩,⟨Z2491,Z7266,Z2491,Z2491⟩,Z3840⟩,⟨⟨Z969,(R Z5379 u120 120),Z969,Z969⟩,⟨(R Z1920 u117 117),Z6426,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2826,(R Z7524 u92 92),Z2826,Z2826⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4476,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5420 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1974,Z6638,Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R Z7589 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4908 u84 84),Z247,Z247⟩,⟨(R u57 Z1251 57),(R (R Z5529 u93 93) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u74 Z2171 74),Z6824,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3359,Z7798,Z3359,Z3359⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z5128 u84 84),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R Z1600 u93 93),(R Z5703 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2290 u76 76),Z7175,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3653⟩,⟨⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,(R Z5854 u120 120),Z1799,Z1799⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7413 u80 80) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5441,Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6725,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7643 u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z5042,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1346,(R (R Z5586 u93 93) u127 127),Z1346,Z1346⟩,⟨Z2216,Z6848,Z2216,Z2216⟩,Z3454⟩,⟨⟨(R u12 Z551 12),(R (R Z5147 u84 84) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1659,Z5754,Z1659,Z1659⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7214,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3716⟩,⟨⟨Z882,Z5296,Z882,Z882⟩,⟨Z1829,Z5974,Z1829,Z1829⟩,⟨(R u116 Z2643 116),(R Z7461 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4662 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z5470 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z6779 u80 80),Z2053,Z2053⟩,⟨(R u121 Z3048 121),Z7705,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z5073 u84 84),Z334,Z334⟩,⟨Z1395,(R Z5640 u120 120),Z1395,Z1395⟩,⟨Z2240,Z6877,Z2240,Z2240⟩,Z3530⟩,⟨⟨(R u109 Z632 109),(R Z5176 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1723,(R Z5786 u120 120),Z1723,Z1723⟩,⟨Z2432,(R Z7249 u92 92),Z2432,Z2432⟩,Z3787⟩,⟨⟨(R Z916 u84 84),Z5345,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7496,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4707 u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1195,(R Z5502 u127 127),Z1195,Z1195⟩,⟨(R u57 Z2086 57),Z6801,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7750 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z387,(R Z5096 u84 84),Z387,Z387⟩,⟨Z1412,(R Z5669 u120 120),Z1412,Z1412⟩,⟨Z2256,(R Z6961 u92 92),Z2256,Z2256⟩,Z3589⟩,⟨⟨(R u7 Z720 7),Z5196,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5814 u120 120),Z1752,Z1752⟩,⟨(R (R Z2505 u80 80) u128 128),Z7273,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3864⟩,⟨⟨Z975,Z5397,Z975,Z975⟩,⟨Z1931,Z6450,Z1931,Z1931⟩,⟨Z2834,(R Z7530 u92 92),Z2834,Z2834⟩,(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4486,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z5425 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7593 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z270,Z4924,Z270,Z270⟩,⟨(R u121 Z1276 121),(R (R Z5539 u93 93) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u74 Z2180 74),(R Z6829 u92 92),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3376,Z7808,Z3376,Z3376⟩⟩,⟨⟨(R u74 Z491 74),(R Z5133 u84 84),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1604 u127 127),(R Z5707 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2294 u76 76),(R (R Z7192 u80 80) u92 92),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3671⟩,⟨⟨(R u65 Z845 65),(R Z5246 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R Z5860 u120 120),Z1813,Z1813⟩,⟨Z2596,(R (R Z7434 u80 80) u92 92),Z2596,Z2596⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4544 u120 120),Z35,Z35⟩,⟨(R Z1124 u94 94),(R Z5451 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6751,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z7651 u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5060 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1364,Z5601,Z1364,Z1364⟩,⟨Z2221,Z6857,Z2221,Z2221⟩,Z3489⟩,⟨⟨(R u12 Z555 12),(R (R Z5153 u84 84) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1675 1),Z5759,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2391 126),Z7218,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3754⟩,⟨⟨Z895,(R Z5302 u127 127),Z895,Z895⟩,⟨(R Z1844 u52 52),Z5998,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2647 116),(R Z7467 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5479,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R Z6785 u80 80),Z2058,Z2058⟩,⟨Z3071,(R Z7736 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z5079 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1399,(R Z5646 u127 127),Z1399,Z1399⟩,⟨Z2244,Z6904,Z2244,Z2244⟩,Z3546⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5180 u84 84) u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1732,(R Z5798 u117 117),Z1732,Z1732⟩,⟨Z2454,(R Z7253 u92 92),Z2454,Z2454⟩,Z3806⟩,⟨⟨Z926,Z5352,Z926,Z926⟩,⟨(R u116 Z1863 116),Z6374,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7507,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4716 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1206,(R (R Z5507 u120 120) u127 127),Z1206,Z1206⟩,⟨(R u121 Z2119 121),Z6806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7758 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5102 u84 84) u93 93),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1461,(R Z5677 u120 120),Z1461,Z1461⟩,⟨(R u12 Z2261 12),Z6991,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3608⟩,⟨⟨(R u71 Z746 71),(R Z5205 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,Z5841,Z1759,Z1759⟩,⟨(R u57 Z2518 57),Z7283,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z982,(R Z5405 u120 120),Z982,Z982⟩,⟨Z1951,Z6514,Z1951,Z1951⟩,⟨Z2850,Z7548,Z2850,Z2850⟩,(R (R Z4412 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4500 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5431,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6716 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z7601,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,Z4986,Z292,Z292⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5569 u93 93) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2193,(R Z6839 u92 92),Z2193,Z2193⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5137 u84 84) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1612,Z5736,Z1612,Z1612⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7198 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R Z5257 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R (R Z5865 u117 117) u127 127),Z1817,Z1817⟩,⟨Z2611,(R (R Z7446 u80 80) u92 92),Z2611,Z2611⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4580 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5457,Z1129,Z1129⟩,⟨Z2030,Z6756,Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7689 u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5064 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z5616 u127 127),Z1384,Z1384⟩,⟨Z2225,Z6863,Z2225,Z2225⟩,Z3498⟩,⟨⟨(R u12 Z565 12),(R Z5158 u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2407,Z7226,Z2407,Z2407⟩,Z3775⟩,⟨⟨Z908,(R (R Z5311 u120 120) u127 127),Z908,Z908⟩,⟨Z1848,Z6014,Z1848,Z1848⟩,⟨Z2665,(R Z7473 u80 80),Z2665,Z2665⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4684 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5490 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z6790 u80 80),Z2071,Z2071⟩,⟨(R u126 Z3204 126),(R Z7741 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5086 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1403,(R (R Z5651 u120 120) u127 127),Z1403,Z1403⟩,⟨Z2248,Z6908,Z2248,Z2248⟩,Z3566⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5184 u84 84) u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1737,(R Z5804 u120 120),Z1737,Z1737⟩,⟨Z2472,Z7260,Z2472,Z2472⟩,Z3824⟩,⟨⟨(R Z964 u84 84),(R Z5362 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,Z6406,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z7518,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4723 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5511 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6811,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3318,(R Z7763 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z5118 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨Z2271,(R Z6995 u92 92),Z2271,Z2271⟩,Z3633⟩,⟨⟨(R u12 Z765 12),Z5209,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1763,(R Z5846 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R Z7322 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z996 u52 52),(R Z5411 u127 127),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1962,(R Z6542 u92 92),Z1962,Z1962⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7563,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4458 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4470,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R Z5417 u127 127),Z1046,Z1046⟩,⟨Z1971,Z6614,Z1971,Z1971⟩,⟨Z2888,Z7581,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5518 u93 93) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6817,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3352,Z7778,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z484 74),(R Z5125 u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1579,(R Z5699 u120 120),Z1579,Z1579⟩,⟨Z2280,Z7021,Z2280,Z2280⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R (R Z5234 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R Z5851 u120 120) u127 127),Z1789,Z1789⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7404 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4516,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,Z5437,Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z6721 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z5037,Z297,Z297⟩,⟨(R u74 Z1322 74),(R (R Z5580 u93 93) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2210,(R Z6844 u92 92),Z2210,Z2210⟩,Z3439⟩,⟨⟨(R Z543 u76 76),(R Z5143 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5750 u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7205 u92 92),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3712⟩,⟨⟨Z875,(R Z5282 u120 120),Z875,Z875⟩,⟨Z1823,(R (R (R Z5870 u117 117) u120 120) u127 127),Z1823,Z1823⟩,⟨(R Z2635 u52 52),(R (R Z7452 u80 80) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4620 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z5467,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z6763,Z2044,Z2044⟩,⟨(R u57 Z3034 57),(R Z7694 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5070 u84 84) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1391 u92 92),(R Z5635 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2237,Z6869,Z2237,Z2237⟩,Z3519⟩,⟨⟨(R Z621 u45 45),(R Z5173 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1704 65),(R Z5782 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2428 109),Z7239,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3783⟩,⟨⟨(R Z913 u84 84),(R Z5326 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1856 116),Z6098,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7491 u92 92),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z4279⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4699 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5498 u127 127),Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R Z6796 u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7747 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5092 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1409,Z5663,Z1409,Z1409⟩,⟨Z2253,(R (R Z6936 u80 80) u92 92),Z2253,Z2253⟩,Z3574⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R (R Z5811 u117 117) u120 120),Z1746,Z1746⟩,⟨(R Z2501 u128 128),Z7267,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3854⟩,⟨⟨Z971,(R Z5381 u127 127),Z971,Z971⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨Z2827,(R Z7526 u92 92),Z2827,Z2827⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4477,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5421 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,Z6642,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z7590 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z267,(R Z4914 u84 84),Z267,Z267⟩,⟨(R u121 Z1265 121),(R (R Z5531 u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2173,Z6825,Z2173,Z2173⟩,⟨Z3372,Z7799,Z3372,Z3372⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5129 u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5704 u117 117) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2291 u76 76),(R Z7178 u92 92),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3661⟩,⟨⟨(R u1 Z827 1),Z5242,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,(R Z5856 u127 127),Z1803,Z1803⟩,⟨(R u116 Z2587 116),(R Z7416 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4539 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z5442 u127 127),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6726,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7644 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5048 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1347,Z5592,Z1347,Z1347⟩,⟨Z2217,Z6849,Z2217,Z2217⟩,Z3456⟩,⟨⟨(R u12 Z552 12),(R Z5148 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u1 Z1663 1),Z5755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z7215,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3722⟩,⟨⟨Z885,Z5298,Z885,Z885⟩,⟨Z1831,Z5978,Z1831,Z1831⟩,⟨(R u116 Z2644 116),(R Z7463 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4663 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5472 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,(R Z6780 u80 80),Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z7708,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5075 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1396,Z5641,Z1396,Z1396⟩,⟨Z2241,Z6878,Z2241,Z2241⟩,Z3531⟩,⟨⟨(R Z646 u93 93),(R (R Z5177 u84 84) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1724,(R (R Z5787 u120 120) u127 127),Z1724,Z1724⟩,⟨(R u109 Z2438 109),(R Z7250 u92 92),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3801⟩,⟨⟨Z917,Z5346,Z917,Z917⟩,⟨(R u116 Z1860 116),Z6358,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7498,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4708 u127 127),Z164,Z164⟩,⟨Z1197,(R (R Z5503 u117 117) u120 120),Z1197,Z1197⟩,⟨(R u121 Z2112 121),Z6802,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7751 u92 92),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5099 u84 84) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u12 Z1413 12),Z5670,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2257 12),Z6965,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3593⟩,⟨⟨(R u7 Z723 7),Z5198,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R (R Z5815 u120 120) u127 127),Z1754,Z1754⟩,⟨(R (R Z2506 u80 80) u128 128),Z7274,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3866⟩,⟨⟨Z976,(R Z5400 u120 120),Z976,Z976⟩,⟨Z1937,(R Z6494 u92 92),Z1937,Z1937⟩,⟨Z2836,Z7535,Z2836,Z2836⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z5426 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6686,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z7594 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z288,Z4930,Z288,Z288⟩,⟨(R u121 Z1277 121),(R (R Z5541 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z6831,Z2183,Z2183⟩,⟨Z3378,Z7812,Z3378,Z3378⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z5134 u84 84) u117 117),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5708,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 Z2332 109),(R Z7193 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3677⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5861 u120 120) u127 127),Z1814,Z1814⟩,⟨(R u116 Z2598 116),(R Z7440 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4551 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),Z5452,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z6753,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7663,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5061 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1365,(R Z5607 u127 127),Z1365,Z1365⟩,⟨Z2222,Z6858,Z2222,Z2222⟩,Z3493⟩,⟨⟨(R u12 Z556 12),(R (R Z5154 u84 84) u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1689 65),(R Z5760 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z7219,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩,⟨⟨Z897,(R Z5304 u120 120),Z897,Z897⟩,⟨Z1845,Z6002,Z1845,Z1845⟩,⟨(R u116 Z2649 116),(R Z7469 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4211⟩⟩,⟨⟨⟨Z88,(R Z4670 u127 127),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z5480 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R Z6786 u80 80),Z2061,Z2061⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7737 u92 92),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5081 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u12 Z1400 12),(R (R Z5647 u117 117) u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2245,Z6905,Z2245,Z2245⟩,Z3550⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5181 u84 84),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1734,(R Z5799 u120 120),Z1734,Z1734⟩,⟨Z2459,(R Z7254 u92 92),Z2459,Z2459⟩,Z3808⟩,⟨⟨Z940,Z5356,Z940,Z940⟩,⟨(R u116 Z1864 116),Z6382,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7512 u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4322⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4719 u117 117) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1210,(R Z5508 u127 127),Z1210,Z1210⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6807,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7759 u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5678,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),(R Z6992 u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),Z5206,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R Z5842 u127 127),Z1760,Z1760⟩,⟨(R u121 Z2535 121),Z7284,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3927⟩,⟨⟨Z984,Z5406,Z984,Z984⟩,⟨Z1953,Z6518,Z1953,Z1953⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7551,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4502 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5432,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6717,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7604,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z4988 u120 120),Z293,Z293⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R Z5571 u93 93) u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2194,(R Z6840 u92 92),Z2194,Z2194⟩,⟨Z3385,Z7833,Z3385,Z3385⟩⟩,⟨⟨Z535,(R Z5138 u84 84),Z535,Z535⟩,⟨Z1614,Z5738,Z1614,Z1614⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7199 u80 80),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3696⟩,⟨⟨(R u65 Z854 65),Z5268,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5866 u120 120),Z1818,Z1818⟩,⟨Z2613,(R (R Z7447 u80 80) u92 92),Z2613,Z2613⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4594,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5458,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z6757,Z2036,Z2036⟩,⟨(R u57 Z3030 57),(R Z7690 u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5066 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1386,(R Z5622 u120 120),Z1386,Z1386⟩,⟨Z2226,Z6864,Z2226,Z2226⟩,Z3505⟩,⟨⟨(R u12 Z566 12),(R (R Z5162 u84 84) u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1698 65),(R Z5773 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2418,Z7227,Z2418,Z2418⟩,Z3776⟩,⟨⟨Z909,(R Z5312 u127 127),Z909,Z909⟩,⟨Z1849,Z6026,Z1849,Z1849⟩,⟨(R u116 Z2694 116),(R Z7479 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4688,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5491 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R Z6792 u80 80),Z2074,Z2074⟩,⟨(R u126 Z3205 126),(R Z7742 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5087 u84 84) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u12 Z1404 12),(R Z5652 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2249 12),Z6909,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3568⟩,⟨⟨Z705,(R (R Z5186 u84 84) u127 127),Z705,Z705⟩,⟨Z1740,(R Z5806 u127 127),Z1740,Z1740⟩,⟨Z2481,Z7261,Z2481,Z2481⟩,Z3830⟩,⟨⟨(R Z966 u84 84),Z5367,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1899 109),(R Z6410 u92 92),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2818 126),Z7521,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4724 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5512 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6812,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3319,(R Z7765 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z472 74),(R Z5120 u84 84),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1554,(R Z5692 u127 127),Z1554,Z1554⟩,⟨Z2273,(R Z6996 u92 92),Z2273,Z2273⟩,Z3635⟩,⟨⟨(R u12 Z770 12),Z5212,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1764,(R (R Z5847 u117 117) u120 120),Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z7325,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4123 u84 84)⟩,⟨⟨Z1023,(R (R Z5412 u117 117) u120 120),Z1023,Z1023⟩,⟨Z1963,(R Z6546 u92 92),Z1963,Z1963⟩,⟨(R (R Z2876 u120 120) u127 127),Z7565,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4459 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5418 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,Z6626,Z1972,Z1972⟩,⟨(R u64 Z2898 64),Z7584,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5519 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6818,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3353,Z7781,Z3353,Z3353⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z5126 u84 84) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1584,(R Z5701 u127 127),Z1584,Z1584⟩,⟨Z2282,Z7027,Z2282,Z2282⟩,Z3649⟩,⟨⟨(R u1 Z817 1),Z5238,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5852 u127 127),Z1790,Z1790⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7406 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5438,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6723,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7623,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R Z5039 u120 120),Z298,Z298⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5584 u93 93) u120 120),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2212,(R Z6845 u92 92),Z2212,Z2212⟩,Z3443⟩,⟨⟨(R Z544 u76 76),(R (R Z5144 u84 84) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z5751 u120 120) u127 127),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7206,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3713⟩,⟨⟨Z877,(R Z5284 u127 127),Z877,Z877⟩,⟨Z1825,(R (R Z5871 u117 117) u127 127),Z1825,Z1825⟩,⟨(R u116 Z2640 116),(R Z7456 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4650,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5468,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,(R Z6769 u92 92),Z2047,Z2047⟩,⟨(R u121 Z3046 121),(R Z7696 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5071 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1392 u92 92),Z5636,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,Z6874,Z2238,Z2238⟩,Z3524⟩,⟨⟨(R Z623 u45 45),(R (R Z5174 u84 84) u117 117),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1706,(R (R Z5783 u117 117) u120 120),Z1706,Z1706⟩,⟨(R u109 Z2429 109),Z7244,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3784⟩,⟨⟨(R Z914 u84 84),(R Z5328 u93 93),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1857,(R Z6194 u92 92),Z1857,Z1857⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7494,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4292⟩⟩,⟨⟨⟨Z141,(R Z4700 u120 120),Z141,Z141⟩,⟨Z1189,(R Z5499 u117 117),Z1189,Z1189⟩,⟨(R Z2082 u120 120),Z6798,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7748 u92 92),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5093 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u12 Z1410 12),Z5665,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2254,(R Z6949 u92 92),Z2254,Z2254⟩,Z3575⟩,⟨⟨(R u7 Z716 7),(R (R Z5192 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R Z5812 u117 117),Z1749,Z1749⟩,⟨(R (R Z2503 u80 80) u128 128),Z7268,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3859⟩,⟨⟨Z972,Z5384,Z972,Z972⟩,⟨Z1925,Z6434,Z1925,Z1925⟩,⟨Z2830,(R Z7527 u92 92),Z2830,Z2830⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4478,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z5422 u93 93),Z1076,Z1076⟩,⟨Z1976,Z6650,Z1976,Z1976⟩,⟨(R u57 Z2946 57),(R Z7591 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,(R (R Z4917 u84 84) u117 117),Z268,Z268⟩,⟨(R u121 Z1270 121),(R Z5537 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u74 Z2175 74),Z6826,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3373,Z7800,Z3373,Z3373⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5131 u84 84),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5705 u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),(R Z7188 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3663⟩,⟨⟨(R u65 Z840 65),(R Z5244 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R (R Z5857 u117 117) u120 120),Z1805,Z1805⟩,⟨(R u116 Z2589 116),(R Z7419 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4540 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z5443,Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z6749 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7645 u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5050 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1349,(R Z5595 u120 120),Z1349,Z1349⟩,⟨Z2219,Z6852,Z2219,Z2219⟩,Z3469⟩,⟨⟨(R u12 Z553 12),(R Z5150 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1666 1),(R Z5757 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z7216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3750⟩,⟨⟨Z887,(R Z5300 u120 120),Z887,Z887⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,⟨(R u116 Z2645 116),(R Z7464 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4666,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1149 7),Z5474,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R (R Z6783 u80 80) u92 92),Z2055,Z2055⟩,⟨(R u121 Z3059 121),(R Z7733 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5076 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1397 12),(R Z5642 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2242,Z6882,Z2242,Z2242⟩,Z3533⟩,⟨⟨Z652,(R Z5178 u84 84),Z652,Z652⟩,⟨Z1726,(R Z5788 u127 127),Z1726,Z1726⟩,⟨(R u109 Z2440 109),(R Z7251 u92 92),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3803⟩,⟨⟨Z919,(R Z5349 u120 120),Z919,Z919⟩,⟨(R u116 Z1861 116),(R Z6362 u92 92),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7500,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,Z4308⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4711 u117 117) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1200,(R (R Z5505 u117 117) u127 127),Z1200,Z1200⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6803,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7753 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5100 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u12 Z1414 12),(R Z5671 u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2258 12),(R Z6972 u92 92),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3594⟩,⟨⟨(R u71 Z742 71),Z5199,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z5816 u127 127),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7275,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨Z978,Z5401,Z978,Z978⟩,⟨(R (R Z1948 u46 46) u54 54),Z6502,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2838,Z7545,Z2838,Z2838⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z5428 u93 93) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6698,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7596 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,(R Z4949 u120 120),Z289,Z289⟩,⟨(R Z1282 u93 93),(R (R Z5550 u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,Z6832,Z2189,Z2189⟩,⟨Z3380,Z7823,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z5135 u84 84) u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨(R u109 Z2334 109),(R Z7194 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),Z5249,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5862 u127 127),Z1815,Z1815⟩,⟨(R u116 Z2599 116),(R (R Z7444 u80 80) u92 92),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R Z5453 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6754 u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z7678,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5062 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,Z5611,Z1378,Z1378⟩,⟨Z2223,Z6859,Z2223,Z2223⟩,Z3495⟩,⟨⟨(R u12 Z563 12),(R Z5155 u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z7220,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3757⟩,⟨⟨Z899,(R Z5306 u127 127),Z899,Z899⟩,⟨Z1846,Z6006,Z1846,Z1846⟩,⟨Z2655,(R Z7470 u80 80),Z2655,Z2655⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,(R Z6788 u80 80),Z2067,Z2067⟩,⟨(R u116 Z3105 116),(R Z7738 u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5082 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1401,(R (R Z5649 u117 117) u127 127),Z1401,Z1401⟩,⟨(R u12 Z2246 12),Z6906,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3563⟩,⟨⟨(R u74 Z683 74),(R (R Z5182 u84 84) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1735,Z5800,Z1735,Z1735⟩,⟨Z2461,(R Z7256 u92 92),Z2461,Z2461⟩,Z3809⟩,⟨⟨Z941,Z5357,Z941,Z941⟩,⟨Z1866,Z6386,Z1866,Z1866⟩,⟨(R (R Z2744 u54 54) u61 61),Z7515,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4342⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4720 u117 117) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1222,(R Z5509 u93 93),Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R Z6808 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7760 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5115 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5679 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2269,(R Z6993 u92 92),Z2269,Z2269⟩,Z3620⟩,⟨⟨(R u71 Z749 71),(R Z5207 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,(R Z5843 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2541 121),Z7287,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4067 u93 93)⟩,⟨⟨Z987,(R Z5407 u127 127),Z987,Z987⟩,⟨Z1957,Z6530,Z1957,Z1957⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7557,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4503 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5433,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7605,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4990 u127 127),Z294,Z294⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5574 u93 93) u120 120),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2196,(R Z6841 u92 92),Z2196,Z2196⟩,⟨Z3386,Z7845,Z3386,Z3386⟩⟩,⟨⟨Z538,(R Z5139 u84 84),Z538,Z538⟩,⟨Z1623,(R Z5739 u117 117),Z1623,Z1623⟩,⟨(R (R u109 Z2345 109) u125 125),Z7202,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3707⟩,⟨⟨(R u65 Z856 65),Z5271,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z5867 u120 120) u127 127),Z1819,Z1819⟩,⟨Z2629,(R (R Z7448 u80 80) u92 92),Z2629,Z2629⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4608 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5460 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,Z6759,Z2038,Z2038⟩,⟨(R u57 Z3031 57),(R Z7691 u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5067 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1388 u92 92),(R Z5624 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2230,Z6865,Z2230,Z2230⟩,Z3506⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z5163 u84 84),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨(R u65 Z1700 65),Z5777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u45 45),(R Z7228 u92 92),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3778⟩,⟨⟨Z910,Z5315,Z910,Z910⟩,⟨(R u116 Z1850 116),Z6058,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2695 116),(R Z7483 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5493 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),Z6793,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3207 126),(R Z7743 u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5088 u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1405,(R Z5659 u117 117),Z1405,Z1405⟩,⟨Z2250,Z6911,Z2250,Z2250⟩,Z3569⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R Z5807 u117 117),Z1741,Z1741⟩,⟨Z2482,Z7264,Z2482,Z2482⟩,Z3833⟩,⟨⟨(R Z967 u84 84),(R Z5370 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1902 109),Z6418,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7522 u92 92),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4726 u120 120) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5514 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,⟨Z3326,(R Z7767 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z473 74),(R Z5121 u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1557,(R Z5694 u117 117),Z1557,Z1557⟩,⟨Z2274,(R Z6997 u92 92),Z2274,Z2274⟩,Z3641⟩,⟨⟨(R u12 Z771 12),(R Z5219 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1773,(R Z5848 u117 117),Z1773,Z1773⟩,⟨(R Z2556 u117 117),(R Z7398 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4126 u84 84)⟩,⟨⟨Z1030,(R (R Z5414 u117 117) u127 127),Z1030,Z1030⟩,⟨Z1965,(R Z6550 u92 92),Z1965,Z1965⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7568 u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24915 ok24915)
