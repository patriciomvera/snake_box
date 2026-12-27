import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s34918 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277145) (lf 7305658332095684329492) (lf 155653)) (node (lf 127005875364007) (lf 8412580074508629049372) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061188665412) (lf 105565599039546) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030076801067) (lf 1130500272620437512) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 352267) (lf 954848892238331932) (lf 7453250302382673575962) (lf 352267)) (node (lf 8781505959783715651750) (lf 102261695397928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995625029) (lf 7896161332227578953792) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 1130496976098770982) (lf 1007699) (lf 1007699))) (node (node (lf 1220741) (lf 105562444988480) (lf 909828291610361904) (lf 1220741)) (node (lf 1515703) (lf 8265006130714777223212) (lf 1515703) (lf 1515703)) (node (lf 52233044189211) (lf 15033172040) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018097) (lf 1130534361910591562) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 15033171979) (lf 1044957173836922968) (lf 86322065875085)) (node (lf 17248559289) (lf 8264979114614571089974) (lf 17248559289) (lf 17248559289)) (node (lf 1843421) (lf 1117009263874359380) (lf 1843421) (lf 1843421)) (node (lf 3522857) (lf 7453376393276635529224) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138823) (lf 3375461) (lf 127555698065428) (lf 1138823)) (node (lf 102816082665643) (lf 10469572636) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 7896161328929044070458) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 765688910319009804) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 327691) (lf 6494019617145101828134) (lf 112711552835717)) (node (lf 132504104607919) (lf 1080980466318344232) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 119859653066816) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 1130511270018580522) (lf 991349) (lf 991349))) (node (node (lf 7896026205551422750854) (lf 123154631229512) (lf 891817192172601406) (lf 7896026205551422750854)) (node (lf 105015911276715) (lf 8265060173910305767468) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 9150539935839179931724) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 7453151213295266594824) (lf 3482023) (lf 3482023))) (node (node (lf 1564831) (lf 16644104312) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 1008906378532159542) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 136353804124246) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359031) (lf 7010429357724455305228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 1044953870738587668) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 116558702215196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906480269) (lf 981886980462428218) (lf 15906480269) (lf 15906480269)) (node (lf 13503521126143398363182) (lf 1130485979774369812) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 11543830572) (lf 7453340380972290916390) (lf 1302663)) (node (lf 12550824099) (lf 868392) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 136352327729216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1130522265537675312) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 1008922873824018516) (lf 972888582535184458) (lf 14564139145)) (node (lf 35738356211759) (lf 8412679162496524402732) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 9150611993433217990732) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 7305604282303086018568) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507292) (lf 8412490002516081475612) (lf 123158188507292) (lf 123158188507292)) (node (lf 125908377182403) (lf 8855392018564662329398) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 125359358771296) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473729) (lf 8191102043237306908684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3506553) (lf 127555698081814) (lf 581639)) (node (lf 3154468903) (lf 131951865233436) (lf 3154468903) (lf 3154468903)) (node (lf 1966304) (lf 136351925076026) (lf 1966304) (lf 1966304)) (node (lf 16175194289) (lf 1130525562327777302) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 1080963973643681803) (lf 909828291207708714) (lf 14161207443)) (node (lf 101717107957927) (lf 7527109346167288709164) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 1080980466318344264) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 1130522266477199422) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 1117010364392734806) (lf 1044946176975650878) (lf 120409073868947)) (node (lf 864796144299262110) (lf 1026915280154820652) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373598) (lf 8412697198885266473044) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244315) (lf 7969786148149640167432) (lf 3244315) (lf 3244315))) (node (node (lf 1876141) (lf 7084387479601361141788) (lf 1876141) (lf 1876141)) (node (lf 56630687948871) (lf 123157516910646) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 1117024657037197418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244363) (lf 7453376395475658784780) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 7231889370199221420052) (lf 155659)) (node (lf 1035927981531652230) (lf 9150449837458353291292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 102261695512634) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 1130512367248523272) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1400971) (lf 85771235967004) (lf 855785094605422618) (lf 1400971)) (node (lf 26941055115281) (lf 981890277923356712) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 954868681233039424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 138001058676774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295474325) (lf 963875882433953856) (lf 7453340386469849055280) (lf 14295474325)) (node (lf 16711622839) (lf 8855301941074556616748) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 15301640264) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952513) (lf 138004683096174) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832345229) (lf 15301640203) (lf 14832345229) (lf 14832345229)) (node (lf 4765294659) (lf 102266795671606) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8412697199984778100822) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 7969903241739952013320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7969876226739257507860) (lf 1204363)) (node (lf 837765199746654346) (lf 8265060165114212745244) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124504285601153036) (lf 954865382698156090) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177933) (lf 792710508485935116) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891447050372) (lf 94567328710700) (lf 828759099599880230) (lf 918828891447050372)) (node (lf 131954281685166) (lf 14362001448) (lf 131954281685166) (lf 131954281685166)) (node (lf 52232641470487) (lf 123158187999296) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237129) (lf 136348502523976) (lf 127556101013566) (lf 1237129)) (node (lf 1126004372998078618) (lf 8855355984270085161004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869853) (lf 8412679180088710447180) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 8781316786604770230280) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 837755296490520604) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 12214403126) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 123159932829786) (lf 15369789637) (lf 15369789637)) (node (lf 3506491) (lf 7969660049559096819724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122437) (lf 3441009) (lf 828753600967917590) (lf 1122437)) (node (lf 11611234445) (lf 117658213859356) (lf 11611234445) (lf 11611234445)) (node (lf 5302214727) (lf 1008908578226700346) (lf 5302214727) (lf 5302214727)) (node (lf 131957436235950) (lf 1130500273425743892) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 7969876236634862157862) (lf 1140957193)) (node (lf 1515669) (lf 6863008545114027376684) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061472918) (lf 1008918473160097864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307144792) (lf 138001461477438) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738724379) (lf 1080980467862077524) (lf 127557845844056) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 117659287601196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 13691076684) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 828753600028393480) (lf 3326223) (lf 3326223))) (node (node (lf 1368227) (lf 9150359765465805717532) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 8265105215404137693238) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 1117015860944126048) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 7969759128750899150860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3375485) (lf 8191210135125922136086) (lf 1630343)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1008911876090298432) (lf 5704933395) (lf 5704933395)) (node (lf 17248952553) (lf 765696606900404250) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 12214951990) (lf 7453340383171314171946) (lf 1220629)) (node (lf 101717107859607) (lf 8264979109117012951084) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 1026938369496236104) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007709) (lf 1130514570298343492) (lf 1007709) (lf 1007709))) (node (node (lf 8043618171440365453450) (lf 1008926172627337306) (lf 7969885260326791331908) (lf 8043618171440365453450)) (node (lf 35738356260913) (lf 1080958476085968940) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 8412724220483030745172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 909828288926007304) (lf 3391773) (lf 3391773))) (node (node (lf 25841275035683) (lf 8043618171436002656284) (lf 25841275035683) (lf 25841275035683)) (node (lf 98531217821735768226848774) (lf 126456051843126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 137998105485324) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391821) (lf 8191264172823892541452) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7231916391796985692180) (lf 548883)) (node (lf 162730472685576) (lf 963856087936204828) (lf 162730472685576) (lf 162730472685576)) (node (lf 99740291233317385855918090) (lf 7822338323837052616762) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941613) (lf 1130522262853320712) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 100064886702120) (lf 127555698114586) (lf 24740957921293)) (node (lf 35737416572945) (lf 7114129448) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237781) (lf 8412679173491640680512) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023603) (lf 1130514568285077542) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 1080969471201902603) (lf 7453376415266868084784) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 1026915279751938092) (lf 16711688377) (lf 16711688377)) (node (lf 104576584816600607743361050) (lf 868424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 7453115184498247565320) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 15436144742) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 7896071254737473241142) (lf 5570650179) (lf 5570650179)) (node (lf 6913024067) (lf 1008923971389489238) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 8191327221019652587528) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7969885233938512265236) (lf 1597587)) (node (lf 33538393350187) (lf 112160655638556) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832738507) (lf 8043744288718243676218) (lf 14832738507) (lf 14832738507)) (node (lf 15906480301) (lf 1130507969470382092) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 963864887317676076) (lf 855785095410728998) (lf 385041)) (node (lf 3691405331) (lf 123152416636968) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 125357211287616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 138001058758704) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 954875280517398604) (lf 999906881764573252) (lf 1220745)) (node (lf 4094124077) (lf 8043735273822407524396) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 981896876067078220) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7231799291609604079624) (lf 3293449) (lf 3293449))) (node (node (lf 1302685) (lf 6862963500321660567580) (lf 1302685) (lf 1302685)) (node (lf 55531042054213) (lf 8265060179407863906358) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040516) (lf 126458467762266) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211583) (lf 7305586270103599759372) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 7453250300183650320406) (lf 13221601413)) (node (lf 130304007577741) (lf 119857237147676) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1026922976736215098) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 1130494776001740822) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 954863185889493046) (lf 7969903258232626429990) (lf 1543675923)) (node (lf 34638307680279) (lf 7896026213243641315372) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 1117004865827602504) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315186392) (lf 138002266783818) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85232590831888008332066826) (lf 14228217940) (lf 7305793463174249873470) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 8855419034664868462636) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 8043744303011894837332) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 8781397851398063046664) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 819740898920677404) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 117659958689846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 9150621013826612281444) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 855785093665898508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 1044943975268007958) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 94565113888808) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 12885491776) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107210014896) (lf 1130507970409906202) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537312403) (lf 981886982677020730) (lf 7969903260431649685546) (lf 10537312403)) (node (lf 135802505322663) (lf 8855274919476792344620) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 14362001480) (lf 16711885015) (lf 16711885015)) (node (lf 14020074998952721350716) (lf 1130534361507938372) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 33537051025429) (lf 14630469643) (lf 1044953873959813188) (lf 33537051025429)) (node (lf 175926223011888) (lf 131952938975276) (lf 175926223011888) (lf 175926223011888)) (node (lf 193520556802136) (lf 123159530176596) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162407) (lf 1071957875511640072) (lf 3162407) (lf 3162407))) (node (node (lf 56628540137507) (lf 9150422815860589019164) (lf 56628540137507) (lf 56628540137507)) (node (lf 126457193447558) (lf 864793387868880954) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093924) (lf 138002266234954) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457359) (lf 7231799298206673846292) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 882806691967041556) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1035913683047874588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112163810721930) (lf 8412634134196832010298) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742765) (lf 1130484879725854732) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 126450682626059) (lf 7453376403172240179226) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 963886874261880872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990910679573217428) (lf 8265123235300205346880) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 112159246352456) (lf 7969903263730184568880) (lf 12282224791)) (node (lf 34638576050203) (lf 11543314476) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 8043735291414593568844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 6493920521460625080328) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 868363) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 918834384642572342) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 125358687682646) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 6124985642184786214924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3457387) (lf 8191264177221939052564) (lf 872488965)) (node (lf 33538393350157) (lf 8412670146501176623132) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738501) (lf 9150548933142830039098) (lf 14832738501) (lf 14832738501)) (node (lf 62129856897103) (lf 972854493581082636) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647215) (lf 94567328989228) (lf 972878685722574886) (lf 647215)) (node (lf 1466515) (lf 125351439925288) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1116998268758081600) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1130512369932877872) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139157) (lf 1117004867103031372) (lf 972886383511928902) (lf 14564139157)) (node (lf 4094009373) (lf 8855392013067104190508) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 9150593979034708475980) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8191029983444245594120) (lf 3244301) (lf 3244301))) (node (node (lf 1581213) (lf 7822194192156302082076) (lf 1581213) (lf 1581213)) (node (lf 97926681079912863791333380) (lf 7896161326730020814902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 131956025983066) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7010456379322219577356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3408249) (lf 891813891356016662) (lf 1105927)) (node (lf 3288719403) (lf 123155772080156) (lf 3288719403) (lf 3288719403)) (node (lf 16107962572) (lf 126456320278586) (lf 16107962572) (lf 16107962572)) (node (lf 202317723697200) (lf 1130507970141470742) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 10403094675) (lf 1008906378532012043) (lf 1044953871946547238) (lf 10403094675)) (node (lf 65425170161687) (lf 8855256905078282829868) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882121) (lf 1008922871206674504) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058409375531192) (lf 138004682702958) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102814874558611) (lf 1035945571099918422) (lf 7969885257028256448574) (lf 102814874558611)) (node (lf 105015911309471) (lf 8486511174787770613804) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 8855401042256591503444) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 7453250292487068925960) (lf 3293463) (lf 3293463))) (node (node (lf 15235113123) (lf 8043600157037493141532) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 8412724203990356328502) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266394310) (lf 9150666049822886068324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 999900281742016524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9195012228) (lf 774704907143184412) (lf 7305658335394219212826) (lf 9195012228)) (node (lf 16040452267) (lf 1026920777309929512) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8412634137495366893632) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 1130522264061280282) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 1116994971498381370) (lf 1044953872214982698) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 7527136367765052981292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1117012562409111624) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 1130534361642156102) (lf 2105581) (lf 2105581))) (node (node (lf 10478164998020038606868) (lf 123154631311456) (lf 8191327255104513048646) (lf 10478164998020038606868)) (node (lf 141300197744817) (lf 7527109351664846848054) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 125358553464916) (lf 17248821471) (lf 17248821471)) (node (lf 3309863) (lf 1044939576281907208) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8412580091001303466042) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084331) (lf 1130485978969063432) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473749) (lf 7231817312605183361044) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 7453232284685629177876) (lf 286725)) (node (lf 819750800901554310) (lf 8486367050803601473564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 963872580610621498) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 138001058430984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 963856091224653852) (lf 7969759136447480545306) (lf 614411)) (node (lf 1450033) (lf 1116994970222805032) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 8265096213702441074752) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 1130500274633703462) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 918839886428602432) (lf 972878686393663536) (lf 14295408773)) (node (lf 16711622839) (lf 8412580083304722071596) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 125351439925320) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 1130525566756962392) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 15033524320) (lf 1071984269159415896) (lf 121506572230805)) (node (lf 17248559281) (lf 8412553067204515938358) (lf 17248559281) (lf 17248559281)) (node (lf 17248821465) (lf 14227947604) (lf 17248821465) (lf 17248821465)) (node (lf 3162411) (lf 7969885227341442498568) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3391845) (lf 7305766418486741418004) (lf 1204359)) (node (lf 102815948431523) (lf 7822338307344378200092) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710733) (lf 8043735281518988918842) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 765688910721662988) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 837764098019508268) (lf 828755801064947750) (lf 112711552966797)) (node (lf 132504104607917) (lf 1117009263874179112) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 8412724209487914467392) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 1130512369530224682) (lf 958565) (lf 958565))) (node (node (lf 1237141) (lf 126452897726536) (lf 909831590682116158) (lf 1237141)) (node (lf 105015911276699) (lf 8412634126500250615852) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321755) (lf 116561923440716) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 7969660047360073564168) (lf 3514795) (lf 3514795))) (node (node (lf 1826975) (lf 16643981323) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 1026920777310076982) (lf 14161633475) (lf 14161633475)) (node (lf 1603345246266892386) (lf 8412724223781565628506) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 1044957169273520148) (lf 4630683653)) (node (lf 11068532865974057410572) (lf 8043744272225569259548) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793800333) (lf 9150566947541339553850) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 1130488178797658132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 11543085067) (lf 1044939578295173158) (lf 1433735)) (node (lf 12550824083) (lf 1117024657037197352) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 954875276826345544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583256) (lf 1130525564072607792) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878684649324680) (lf 1008922874092453972) (lf 999910180299456586) (lf 972878684649324680)) (node (lf 35738356211743) (lf 963864885371519020) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 125358016593996) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7453178234893030866952) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 8486276978811053899804) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643239) (lf 1035951066711900256) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506497) (lf 828755799320117260) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3539321) (lf 7305766419586253045782) (lf 1122439)) (node (lf 4228243499) (lf 136349911810076) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 918839882200711232) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 138004279771158) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 972878685991010346) (lf 12013756563)) (node (lf 105015777091751) (lf 7822257251347178405932) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565960) (lf 1117009263874179144) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056411) (lf 1130525565012131902) (lf 2056411) (lf 2056411))) (node (node (lf 6862900449933387776138) (lf 14362402902) (lf 8191327250706466537534) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 8855464070661142249516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269340830) (lf 981901274113589332) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277083) (lf 855785093397463048) (lf 3277083) (lf 3277083))) (node (node (lf 1876101) (lf 837755297430192156) (lf 1876101) (lf 1876101)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 16107044970) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293515) (lf 7969885229540465754124) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 7453250299084138692628) (lf 286731)) (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 1080966172667084858) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261412394) (lf 909801899371872264) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1663115) (lf 1080949679992307723) (lf 909828290133966874) (lf 1663115)) (node (lf 62125695672361) (lf 1008911876090232872) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 8855392024062220468288) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 1130507971215212582) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 981890281211904064) (lf 1044939578966261808) (lf 1237015)) (node (lf 1581241) (lf 9150449846254446313516) (lf 1581241) (lf 1581241)) (node (lf 50033349713947) (lf 15435874376) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 5460866824533992112136) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572181645) (lf 15301959780) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 864791188845625398) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 981902373625217110) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 8191264170624869285896) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3539301) (lf 1044942875622146068) (lf 1335435)) (node (lf 837764100167843978) (lf 8412634117704157593628) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939107644646129676) (lf 8855392020763685584954) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 1130500272888872972) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828892453707914) (lf 918828891312324652) (lf 7453277330577507614758) (lf 918828892453707914)) (node (lf 131954281685164) (lf 1008926169741606952) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232641372183) (lf 8486529200181396406336) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 138004279935018) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515671) (lf 1105992) (lf 1071961177267748926) (lf 1515671)) (node (lf 1126004372998013082) (lf 9150503889449974857772) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321749) (lf 117661435084876) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 5682272789415183171592) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 864776894657396764) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181763) (lf 7822338321638029361206) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906709733) (lf 1026940568922259546) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 8191020978444014092300) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 7305658333195195957270) (lf 13221568645)) (node (lf 15906218155) (lf 8265123215508996046876) (lf 15906218155) (lf 15906218155)) (node (lf 6375989323) (lf 8855446063959214129210) (lf 6375989323) (lf 6375989323)) (node (lf 16108085422) (lf 1130507970007253012) (lf 16108085422) (lf 16108085422))) (node (node (lf 3288473613) (lf 864791188308672523) (lf 7969885243834116915238) (lf 3288473613)) (node (lf 12349489300) (lf 7084369473998944649260) (lf 12349489300) (lf 12349489300)) (node (lf 9076798001593970114710) (lf 1026932871938015304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956300009) (lf 138001998348358) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738740763) (lf 1117009264881107028) (lf 1071975470918910040) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 8265123224305089069100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 9150666036628746534988) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7305658325498614562824) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 94568469331996) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 8412679167994082541622) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805324288167) (lf 15033253984) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 8191120057635816423436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3391869) (lf 7305793441184017317910) (lf 1122313)) (node (lf 7449600047) (lf 1008900880973791272) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1026926274868215872) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 1130496975293464602) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243008891726479364) (lf 864793392365174842) (lf 8191210146121038413866) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 8412553061706957799468) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 117654858416200) (lf 14564384981) (lf 14564384981)) (node (lf 893021) (lf 1130522266879852612) (lf 893021) (lf 893021))) (node (node (lf 8043618172539877081226) (lf 1035947770391609434) (lf 8191246189211708604484) (lf 8043618172539877081226)) (node (lf 1441187619047702576) (lf 1116987273641803820) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 1008922871877861460) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 972878683709308936) (lf 3440925) (lf 3440925))) (node (node (lf 30239321546787) (lf 8264979100320919928860) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821735768159698950) (lf 12214681654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 137999045009434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440973) (lf 1044946173620207628) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 7305703368091958116372) (lf 548899)) (node (lf 162730942472200) (lf 981870486714122268) (lf 162730942472200) (lf 162730942472200)) (node (lf 99740291233317385788735498) (lf 7896125300132025040954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194667) (lf 1130525561388253192) (lf 7584194667) (lf 7584194667))) (node (node (lf 42334217805837) (lf 117656804573224) (lf 1071957876719599642) (lf 42334217805837)) (node (lf 62126769446953) (lf 589864) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 963875880487796800) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 1130522264866586662) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044239291965446) (lf 1116998270033264704) (lf 7969885249331675054128) (lf 10256777044239291965446)) (node (lf 1531963) (lf 94565114118188) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1117024657037197384) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 7969624018563054534664) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 15435874315) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 8265006136212335362102) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 8855446079352376918102) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 1044953869933281288) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3359083) (lf 8191246162823429537812) (lf 1597603)) (node (lf 26941055131661) (lf 7896161312436369653788) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480331) (lf 8412679170193105797178) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 1130512367516958732) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 981879282806915083) (lf 882806693175001126) (lf 647185)) (node (lf 1499315) (lf 1080987063388209192) (lf 1499315) (lf 1499315)) (node (lf 119311441748167) (lf 1035933474525855808) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 855780694075883568) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515669) (lf 981896878281670732) (lf 127556503666756) (lf 1515669)) (node (lf 4094124061) (lf 8265096202707324796972) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 119860458373196) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7305586267904576503816) (lf 3326217) (lf 3326217))) (node (node (lf 12953313437) (lf 7084324429206577840156) (lf 12953313437) (lf 12953313437)) (node (lf 55531042086981) (lf 8412634131997808754742) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1080983764853407834) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 7453160222693544607756) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1220741) (lf 3391859) (lf 7453277321781414592534) (lf 1220741)) (node (lf 15906218125) (lf 8412724189696705167388) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946225) (lf 1130496975025029142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812111379) (lf 963870384875814966) (lf 8191264187117543702566) (lf 1812111379)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 13690830920) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315186360) (lf 138003206307928) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897477251082) (lf 981902375571374166) (lf 7453367415764194721854) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 9150566939844758159404) (lf 106115691405487) (lf 106115691405487)) (node (lf 105784551419033653416149022) (lf 8265105231896812109908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 828755799051681800) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 7527091322972686172188) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 8265123229802647207990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 1080989262411546724) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 891813890684928012) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 1044953870872805398) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 1116987273641295912) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 1130511268944838682) (lf 958563) (lf 958563))) (node (node (lf 1220755) (lf 1026922978950807610) (lf 8191264189316566958122) (lf 1220755)) (node (lf 7010591510958326464662) (lf 9150422824656682041388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930389) (lf 1026940568519524424) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105595) (lf 1130514570432561222) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 14630871130) (lf 8781623064364780814404) (lf 51129237069845)) (node (lf 106115691389105) (lf 136350985551916) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 8486529211176512684116) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 7305766411889671651336) (lf 3211559) (lf 3211559))) (node (node (lf 88858040197222780681601030) (lf 102265050841116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 7527136375461634375738) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880550) (lf 138003608412254) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375445) (lf 7305586274501646270484) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 891813891221798932) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 85769021095964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119860459298954) (lf 918836585679126586) (lf 119860459298954) (lf 119860459298954)) (node (lf 7584194661) (lf 1130485979237498892) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017453136398098442) (lf 9329000488) (lf 7969903251635556663322) (lf 81000834017453136398098442)) (node (lf 91882494649641645491159056) (lf 981901273039798312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 972894631594852500) (lf 8412697187890150195264) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 117656804573256) (lf 1044946176036126768) (lf 14429708439)) (node (lf 94905178124558541550665770) (lf 7822338316140471222316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 8265096220299510841420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 828743704423596040) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 1138794) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 954863182198407222) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 126458199326806) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 6272559594774731063308) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 1044946174157078548) (lf 1409359877)) (node (lf 11068316686594672508940) (lf 954848890023739420) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15906480325) (lf 117660227125306) (lf 15906480325) (lf 15906480325)) (node (lf 61030076833871) (lf 1130525561656688652) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 1080958477897957420) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 15301640232) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 12885770304) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1130514568956166192) (lf 16577781975) (lf 16577781975))) (node (node (lf 1515657) (lf 13690830859) (lf 999907981276201030) (lf 1515657)) (node (lf 11658630518499585654812) (lf 9150539918246993887276) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14832853197) (lf 123158993305676) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 1044917586049024008) (lf 3260685) (lf 3260685))) (node (node (lf 1843357) (lf 7895981168451274506268) (lf 1843357) (lf 1843357)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219142) (lf 136354072559706) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375425) (lf 7453178237092054122508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3424633) (lf 909828289865531414) (lf 73735)) (node (lf 3288719399) (lf 1026906484061798428) (lf 3288719399) (lf 3288719399)) (node (lf 1835212) (lf 1116994970223198266) (lf 1835212) (lf 1835212)) (node (lf 16175194345) (lf 1130511268676403222) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 1008906381418037302) (lf 828759099868315690) (lf 12013707411)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 1026937269984591944) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 1130511271360757822) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 1035945568885194763) (lf 8191246185913173721150) (lf 120407060603027)) (node (lf 7084410014100092207262) (lf 1008900881645305900) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099679) (lf 9150548947436481200212) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326231) (lf 828759097586614280) (lf 3326231) (lf 3326231))) (node (node (lf 1417379) (lf 8264961085922410414108) (lf 1417379) (lf 1417379)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 131956697071716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457353) (lf 127555697999884) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 819740903416971292) (lf 7453232287984164061210) (lf 1138699)) (node (lf 12819226791) (lf 12214255656) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 918839884214009920) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1130525562596212762) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 12483354682) (lf 855785096081817648) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 7822284272944942678060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570708) (lf 14630469704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2105565) (lf 1130522267282505802) (lf 2105565) (lf 2105565))) (node (node (lf 10478164998020038606860) (lf 1080987063388209163) (lf 1044953874094030918) (lf 10478164998020038606860)) (node (lf 17248559295) (lf 7822257256844736544822) (lf 17248559295) (lf 17248559295)) (node (lf 1843423) (lf 1035944469642133588) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360931) (lf 7896071240443822080028) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 864793390150582330) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173291) (lf 1130488177992351752) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490133) (lf 7453178241490100633620) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 8191102047635353419796) (lf 548869)) (node (lf 1035923583015338118) (lf 864776897476165660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 981886979388538938) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 1130507969201946632) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 963856091493089308) (lf 828759098794573850) (lf 1155211)) (node (lf 62125695688745) (lf 12482723880) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 8412670166292385923136) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 101166210785318) (lf 811059) (lf 811059))) (node (node (lf 1745045) (lf 954868683179196480) (lf 127555698294832) (lf 1745045)) (node (lf 12953526455) (lf 8486367059599694495788) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905995) (lf 1080989262411497544) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 138004280361054) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 1035953267681312868) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119024) (lf 8486340043499488362550) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843417) (lf 131955623329876) (lf 1843417) (lf 1843417)) (node (lf 3195179) (lf 8191246156226359771144) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3424613) (lf 7453340371076686266388) (lf 1335431)) (node (lf 102816082649251) (lf 7896125283639350624284) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551661581) (lf 8265096210403906191418) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1130496974353940492) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907278172292) (lf 864785695783780396) (lf 7453250308979743342630) (lf 774704907278172292)) (node (lf 105564995961004) (lf 14227767336) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775720983) (lf 1008911876761583680) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 1130514568553513002) (lf 958549) (lf 958549))) (node (node (lf 10134659209) (lf 9060565064) (lf 972881985465417790) (lf 10134659209)) (node (lf 105015911211163) (lf 8486421102795223040044) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 8043744298613848326220) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 8191020976244990836744) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 16644137080) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1080963973643829302) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105732) (lf 1008926170412744794) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 1071984264596013076) (lf 9463472261)) (node (lf 11879686315) (lf 8412679153700431380508) (lf 11879686315) (lf 11879686315)) (node (lf 130305886822541) (lf 119859250413626) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 1130494775867523092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433759) (lf 11543863340) (lf 7305793449980110340134) (lf 1433759)) (node (lf 1515699) (lf 16107044904) (lf 1515699) (lf 1515699)) (node (lf 9076798002144061571222) (lf 963882476215304264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307161204) (lf 138004279984176) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 1035944471588290644) (lf 127556906319946) (lf 1269787)) (node (lf 34638576148527) (lf 8855401020266358947884) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 126457528238156) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 7969687068957837836296) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 774704904928591900) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 116560447045686) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 126458870415456) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 7231889365801174908940) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3187075) (lf 7453340372176197894166) (lf 1237127)) (node (lf 7449468971) (lf 837764092583575592) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 954868679756546112) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 1130534358420930582) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 999900283755282474) (lf 14161240211)) (node (lf 105015777091735) (lf 7896044227642150830124) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495457864) (lf 14227767368) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056379) (lf 138004280098878) (lf 2056379) (lf 2056379))) (node (node (lf 8043492070650799079562) (lf 14362001419) (lf 1044953873557159998) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 9150611975841031946284) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610177982622) (lf 9150566961834990714964) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293467) (lf 882806691161735176) (lf 3293467) (lf 3293467))) (node (node (lf 125355869618308) (lf 7822257242551085383708) (lf 125355869618308) (lf 125355869618308)) (node (lf 98531217785703672605851654) (lf 1026920777712959542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 16643981418) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342667) (lf 1044943974596919308) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 7969759133148945661972) (lf 548875)) (node (lf 26940786663433) (lf 918820090991411228) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 1116994970222919738) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 909801899774525448) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1155085) (lf 10469212171) (lf 972878684917268506) (lf 1155085)) (node (lf 35737416605713) (lf 1116998268757737512) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 116561118134336) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 1130511269750145062) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 1008911878976176192) (lf 7305793455477668479024) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 105564659515436) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961290) (lf 131948912394312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1157561459784024256) (lf 828739306377019400) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 990878240020267148) (lf 126453166194790) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570601027) (lf 7527136373262611120182) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 119861129461846) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 1044946173351772168) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8781532965983954173972) (lf 1597579)) (node (lf 837765199679471754) (lf 918820093004709916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285601103884) (lf 9150539925943575281722) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906676941) (lf 101164466003980) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 954857688062918700) (lf 8191147093527231856678) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 14630469672) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1026926275271098432) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147447) (lf 1130534359763107882) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777815) (lf 589835) (lf 891820490707484740) (lf 1777815)) (node (lf 1126002723126591642) (lf 112161729380396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 8265123241897275113548) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 85769020833820) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7896125297933001785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 125358956118106) (lf 15638241477) (lf 15638241477)) (node (lf 3309885) (lf 1044916486805815308) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7453232285785140805654) (lf 10000375941)) (node (lf 11879686285) (lf 8412697168098940895260) (lf 11879686285) (lf 11879686285)) (node (lf 7449731147) (lf 9150593969139103825978) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235950) (lf 1130514567077117972) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473609) (lf 100064886849590) (lf 8191246172719034187814) (lf 3288473609)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 112157300195400) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 111063023394890) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738707987) (lf 1117009265149542484) (lf 1071978769453793374) (lf 50031738707987)) (node (lf 11732417495893667069982) (lf 8412697176895033917484) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 131955086458956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 7453232278088559411208) (lf 3195157) (lf 3195157))) (node (node (lf 1466531) (lf 6863008536317934354460) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 963870382929657910) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 131956428636256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 828759097855049740) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 7969876227838769135638) (lf 40134926016521)) (node (lf 11879702699) (lf 1026915279751708712) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 105560230395968) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 1130500273828397082) (lf 16175145137) (lf 16175145137))) (node (node (lf 10182981046450943836164) (lf 102263641669690) (lf 1044939578563608618) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 8486340038001930223660) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 1080981565829988424) (lf 136904298930391) (lf 136904298930391)) (node (lf 892989) (lf 1130525565414785092) (lf 892989) (lf 892989))) (node (node (lf 1286173) (lf 119856096428122) (lf 1044943978355015748) (lf 1286173)) (node (lf 1441187619047702576) (lf 11543593004) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556818524) (lf 8855446078252865290324) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490077) (lf 999900281473581064) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 8412553052910864777244) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 131953610063926) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621465828) (lf 138000118751274) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457357) (lf 1044953870201716748) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7453277320681902964756) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1008892084880998428) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8043699252721969889338) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 138004279656456) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 123154362794024) (lf 7305766421785276301338) (lf 80999653353768227677749252)) (node (lf 62125695639569) (lf 112157300195368) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 9150548936441364922432) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 1130525563401519142) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279781031942) (lf 12885426187) (lf 8191246178216592326704) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 1080958476085690412) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 16107044936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 5534689829625983565832) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 131950724382826) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8412580088802280210486) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 9150593984532266614870) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 5534689831825006821388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 1044943975133790228) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 8043735265026314502172) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980237) (lf 963872581952913466) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929895) (lf 909804098797781004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 1008900883859898412) (lf 891813892429758502) (lf 385055)) (node (lf 1532083) (lf 1117015860944044072) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 126456722931776) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777813) (lf 1008918476045942860) (lf 1071964475802632260) (lf 1777813)) (node (lf 4362575917) (lf 8412670155297269645356) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 8412724216084984234060) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7453160220494521352200) (lf 3178765) (lf 3178765))) (node (node (lf 1581215) (lf 774704902646890524) (lf 1581215) (lf 1581215)) (node (lf 55531042021381) (lf 8855355989767643299894) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365607) (lf 1117012562409242714) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 855785094336987158) (lf 13221666949)) (node (lf 1062946280693907596) (lf 1008892085552283676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339946054) (lf 125356808634426) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 202317723713644) (lf 1130500273559961622) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1812127763) (lf 963870385144250422) (lf 1044946175365038118) (lf 1812127763)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 963886874261880904) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315055288) (lf 138003608961118) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590957989897410068490) (lf 1008923973335646294) (lf 7969876249829001691198) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 119858310889516) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 8412679184486756958292) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 7231889363602151653384) (lf 3227927) (lf 3227927))) (node (node (lf 15235080355) (lf 7822239228152575868956) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 8412697182392592056374) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143297191) (lf 1117018059967381604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 909828289194442764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 828753601236353050) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 11543085096) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 8043699256020504772672) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1130512368456482842) (lf 958547) (lf 958547))) (node (node (lf 14295408787) (lf 102263910383674) (lf 1044946175633473578) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 102266124582956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 119853881704520) (lf 15101272277) (lf 15101272277)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 33537051025421) (lf 1026943869671735392) (lf 1044957172494745668) (lf 33537051025421)) (node (lf 12953575609) (lf 7084387493895012302902) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 1026937270387376212) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 7453340364479616499720) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 864776895194464284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126458200121478) (lf 7822284280641524072506) (lf 126458200121478) (lf 126458200121478)) (node (lf 136355549880548) (lf 1130480481410842632) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391829) (lf 7453160227091591118868) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 909828289731313684) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1080949679992668188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119860392116362) (lf 9150503897146556252218) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584194637) (lf 1130488178260787212) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136196747268) (lf 136348502523944) (lf 1044946174559731738) (lf 81000834017453136196747268)) (node (lf 106114751783085) (lf 1008922871206674472) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 981890278997311552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 119855827861576) (lf 8191327243009885143088) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 7896125292435443646508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 8412670172889455689804) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 16107044875) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 963870381587365942) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1117010363385987158) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 8781559987581718446100) (lf 4630585349)) (node (lf 11068532865974057410602) (lf 8855392004271011168284) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13758931085) (lf 8265123232001670463546) (lf 13758931085) (lf 13758931085)) (node (lf 61030076833839) (lf 127552745070604) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 127555698212902) (lf 1302667)) (node (lf 12282388643) (lf 15435874344) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 9150666030031676768320) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 972874284387729456) (lf 16577781943) (lf 16577781943))) (node (node (lf 1777801) (lf 963886877550231636) (lf 127556637884486) (lf 1777801)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1026932872340865100) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 6125012661583527231496) (lf 3293453) (lf 3293453))) (node (node (lf 15101075613) (lf 8043555121041219354652) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289283) (lf 8412670160794827784246) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 8486529217773582450784) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3449251) (lf 972878684648833046) (lf 188423)) (node (lf 4228259887) (lf 125354795368476) (lf 4228259887) (lf 4228259887)) (node (lf 1966284) (lf 12483117114) (lf 1966284) (lf 1966284)) (node (lf 132507192074417) (lf 1130512368188047382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 1026920777309929483) (lf 7453277332776530870314) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 7084387488397454164012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 1035944469373550664) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 1130512370872401982) (lf 1007723) (lf 1007723))) (node (node (lf 120409073885339) (lf 117657073172566) (lf 1044943977952362558) (lf 120409073885339)) (node (lf 864796144299327662) (lf 8855446056262632734764) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123160269373654) (lf 117661971955796) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162395) (lf 7305703361494888349704) (lf 3162395) (lf 3162395))) (node (node (lf 1876131) (lf 8412535038512355262492) (lf 1876131) (lf 1876131)) (node (lf 56630151012419) (lf 8855446061760190873654) (lf 56630151012419) (lf 56630151012419)) (node (lf 8781695141208057757862) (lf 136354743648356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162443) (lf 7305766414088694906892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106507) (lf 864776899690758172) (lf 8191102050933888303130) (lf 106507)) (node (lf 16040452263) (lf 864793387331960872) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8855355995265201438784) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 138004279803930) (lf 974931) (lf 974931))) (node (node (lf 1286293) (lf 12482723851) (lf 882806693846089776) (lf 1286293)) (node (lf 9076653868811560468630) (lf 7896071249239915102252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 123152416637000) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725))) (node (node (lf 10537361557) (lf 1117015861950873696) (lf 1044957172628963398) (lf 10537361557)) (node (lf 12953526449) (lf 7896044233139708969014) (lf 12953526449) (lf 12953526449)) (node (lf 17248821471) (lf 126458065109076) (lf 17248821471) (lf 17248821471)) (node (lf 3424553) (lf 7453367386077380771848) (lf 3424553) (lf 3424553))) (node (node (lf 127005338427555) (lf 8043645193033766928412) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 8855301948771138011194) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564976683) (lf 1130494775062216712) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359063) (lf 828753600833699860) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 1044926382947483668) (lf 286727)) (node (lf 1035927981061849222) (lf 8855301932278463594524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 1026922976333332538) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 1130511267736879112) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 7453277323980437848090) (lf 1269899)) (node (lf 35737416605737) (lf 954868679756480552) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 8486457142587358347328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 101166210834470) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 954868683447631936) (lf 1071957878195994672) (lf 10537312389)) (node (lf 136902151184567) (lf 864785693569187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1117018059967332424) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248952545) (lf 1130534363252768862) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537312397) (lf 125353654567012) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 837769593363054646) (lf 1597507) (lf 1597507)) (node (lf 2105569) (lf 136353669906516) (lf 2105569) (lf 2105569)) (node (lf 3244331) (lf 1044943974328483848) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3457381) (lf 7453367392674450538516) (lf 1597575)) (node (lf 783720904639398026) (lf 8043699236229295472668) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285601153092) (lf 8412670162993851039802) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177957) (lf 792710508083281932) (lf 16175177957) (lf 16175177957))) (node (node (lf 918820095354028164) (lf 94567060275244) (lf 8191120071929467584550) (lf 918820095354028164)) (node (lf 131953275027628) (lf 1008923970718318632) (lf 131953275027628) (lf 131953275027628)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1130522265135022122) (lf 2023543) (lf 2023543))) (node (node (lf 14563860629) (lf 9329000520) (lf 999903583229689918) (lf 14563860629)) (node (lf 1126004372998078634) (lf 918828889097732140) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869901) (lf 8265105227498765598796) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 1044916486537379848) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 774704900767809564) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 1116992771199664182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345246266892356) (lf 9150593986731289870426) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 7453178242589612261398) (lf 10000343173)) (node (lf 97318390292621) (lf 963856089278496796) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 8412724206189379584058) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108085478) (lf 1130496974890811412) (lf 16108085478) (lf 16108085478))) (node (node (lf 95668115947654) (lf 837769590141796359) (lf 7453367402570055188518) (lf 95668115947654)) (node (lf 1466517) (lf 16643981352) (lf 1466517) (lf 1466517)) (node (lf 9076770979996205891734) (lf 981896874993221704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583256) (lf 1130534360165761072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 116557561544788) (lf 999917876880851032) (lf 50029725442067)) (node (lf 34638576148511) (lf 9150548925446248644652) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832803997) (lf 1080976068272013388) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 6272640657369000624136) (lf 3293455) (lf 3293455))) (node (node (lf 6644097059) (lf 8855211860285916020764) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 8043744286519220420662) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 1080987063388291168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 7453250294686092181516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3219847) (lf 7969849206241004863510) (lf 1368199)) (node (lf 4228243495) (lf 864785690750451752) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 963875879145504832) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 1130494776270176282) (lf 16175177905) (lf 16175177905))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 127555698245674) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8043618180232095678508) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 1008923970718318664) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007725) (lf 1130534361105285182) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539944263818) (lf 14362435670) (lf 1071984267414585406) (lf 8043618172539944263818)) (node (lf 1581121) (lf 125355869110316) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 119860995244116) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 891813890416492552) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 7896044218846057807900) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 125356540198966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 136355548954736) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 7969903243938975268876) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 828759098391920660) (lf 286739)) (node (lf 162730942472230) (lf 954848888547246108) (lf 162730942472230) (lf 162730942472230)) (node (lf 99740291179273090748661770) (lf 12482838586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176132714901618730) (lf 1130514566271811592) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 24740152582149) (lf 10470121500) (lf 999900282681540634) (lf 24740152582149)) (node (lf 62126769446957) (lf 12885426216) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 8265105220901695832128) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 1130512369261789222) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 105562445267008) (lf 7969876242132420296752) (lf 10256777031044682629126)) (node (lf 2039993) (lf 918828887084433452) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357961242) (lf 136347495776328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 7305541231908302716936) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 8412724221582542372950) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 8781559980984648679432) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3408231) (lf 7453376399873705295892) (lf 1335443)) (node (lf 1417261) (lf 9150503880653881835548) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 116560715481146) (lf 13758980293) (lf 13758980293)) (node (lf 15906676909) (lf 138001058463756) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 954857688331354156) (lf 8781442903887011250214) (lf 253969)) (node (lf 3691405347) (lf 1026943867054456872) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151174) (lf 8855464081656258527296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 101166881873968) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 1138760) (lf 972885284000301124) (lf 14564139159)) (node (lf 4362575931) (lf 7896161321232462676012) (lf 4362575931) (lf 4362575931)) (node (lf 6510321693) (lf 8412697194487219961932) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 828744803935240200) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 6715389547731715719196) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8043699250522946633782) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 1035947768177016922) (lf 15906676933) (lf 15906676933)) (node (lf 3162431) (lf 8781316788803793485836) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1155205) (lf 3539313) (lf 828755799991205910) (lf 1155205)) (node (lf 15906250925) (lf 981870487788011548) (lf 15906250925) (lf 15906250925)) (node (lf 6375989319) (lf 123157785346106) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 1130488178931875862) (lf 16040902830) (lf 16040902830))) (node (node (lf 1204243) (lf 918834388870463542) (lf 1044943976341749798) (lf 1204243)) (node (lf 34638307680295) (lf 7822239236948668891180) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1080976068271767624) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 111063023444042) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85231410240267290920763402) (lf 14227767307) (lf 130857454469230) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 981879283881033772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 136353133035596) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227925) (lf 7969741112153366380552) (lf 3227925) (lf 3227925))) (node (node (lf 1859747) (lf 7084369465202851627036) (lf 1859747) (lf 1859747)) (node (lf 1026932878448541828) (lf 9150548930943806783542) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 136354475212896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 7453277316283856453644) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 7969885235038023893014) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 1035922479140667432) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1116998268757803072) (lf 14698586323) (lf 14698586323)) (node (lf 17248952497) (lf 138001058578458) (lf 17248952497) (lf 17248952497))) (node (node (lf 1243039678052057092) (lf 102263910105146) (lf 7969885246033140170794) (lf 1243039678052057092)) (node (lf 105015642742935) (lf 837764095804915756) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 1117010363385823304) (lf 15101272279) (lf 15101272279)) (node (lf 761917) (lf 138004280148036) (lf 761917) (lf 761917))) (node (node (lf 15944730714125) (lf 14630838362) (lf 8191327254005001420868) (lf 15944730714125)) (node (lf 175926223028284) (lf 9150666019036560490540) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818520) (lf 9150593983432754987092) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522845) (lf 127555697967112) (lf 3522845) (lf 3522845))) (node (node (lf 56628540153895) (lf 837755299711893532) (lf 56628540153895) (lf 56628540153895)) (node (lf 117661100425350) (lf 136351656640566) (lf 117661100425350) (lf 117661100425350)) (node (lf 131957033582820) (lf 138001460928574) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490125) (lf 828744804740546580) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 855785094202769428) (lf 1106053)) (node (lf 58827831877675) (lf 1026906483658915868) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 8265060181606887161914) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742797) (lf 1130534357481406472) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 125351036780555) (lf 7453340374375221149722) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 13690830888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573217476) (lf 117660629778496) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056371) (lf 138004279902246) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 12886040640) (lf 1044943977012838448) (lf 14429642899)) (node (lf 34638576115739) (lf 1116987273641525292) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 16643981384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 6124985639985762959368) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 136348770959466) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 105565330604086) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 123159664394326) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 5682263784414951669772) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3441003) (lf 7969903248337021779988) (lf 1089541)) (node (lf 59926403964941) (lf 8265096193911231774748) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 8855401027962940342330) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 1130514566540247052) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 1026915282100977708) (lf 909828290939273254) (lf 647199)) (node (lf 1466531) (lf 15033172008) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 1080969471202246720) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 1130511270421233712) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563844233) (lf 112159515033676) (lf 909835988728627270) (lf 14563844233)) (node (lf 4362575901) (lf 954857686116761644) (lf 4362575901) (lf 4362575901)) (node (lf 15101305051) (lf 1008918473831350348) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 7969669054559328321544) (lf 3195149) (lf 3195149))) (node (node (lf 1843359) (lf 7527046286976412385308) (lf 1843359) (lf 1843359)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 14630600794) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 828747003226963980) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1613957) (lf 3375481) (lf 882806692101259286) (lf 1613957)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 16175079629) (lf 1035930175990972474) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792662171696) (lf 138001058545686) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 8781559997477323096102) (lf 10134659219)) (node (lf 65425170161703) (lf 819749697295401004) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 981901273039798344) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 16846225592) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 102815008792731) (lf 1026938372113596502) (lf 7453376422963449479230) (lf 102815008792731)) (node (lf 105015911309487) (lf 8412724198492798189612) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913148743045081579550) (lf 963886875604074580) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277079) (lf 7305676339897124077576) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 7896026204447548293148) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 119858981978166) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 15301689444) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 972878683977744396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 7231871359099246788634) (lf 9740205152083120300038)) (node (lf 12819226795) (lf 837769590141796392) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 8265060184905422045248) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 1130514567479771162) (lf 958515) (lf 958515))) (node (node (lf 10537312403) (lf 1080966172666970123) (lf 8781559999676346351658) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 864785691287486508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1080983764853276744) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 138004280164422) (lf 2056413) (lf 2056413))) (node (node (lf 33537050976269) (lf 1035951068658057312) (lf 1044946177512521798) (lf 33537050976269)) (node (lf 12953575601) (lf 837769591081353270) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 9150611997831264501844) (lf 15101321433) (lf 15101321433)) (node (lf 3260711) (lf 7969849198544423469064) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952419553286) (lf 7527136358968959959068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 8265006138411358617658) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030211084363) (lf 1130484879457419272) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424597) (lf 7969669061156398088212) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 972878684514615316) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1116978477548503068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 112162668904506) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1130494775330652172) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049477) (lf 1105960) (lf 1044953871141240858) (lf 95118293049477)) (node (lf 132503030849709) (lf 116555346772008) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573102740) (lf 9150566950839874437184) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1126035161941164210) (lf 1130507971483648042) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118209782145171) (lf 123154362794056) (lf 882809992917844030) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 8043699245025388494892) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 954875278302806092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 1302679) (lf 16643981319) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 981884780365283382) (lf 14161600707) (lf 14161600707)) (node (lf 59930162520133) (lf 14362165334) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 8191327227616722354196) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 9150539909450900865052) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738445) (lf 8412697184591615311930) (lf 14832738445) (lf 14832738445)) (node (lf 110620845065368920025317422) (lf 1130534357749841932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 11543085063) (lf 1071957877524906022) (lf 1433739)) (node (lf 12282388627) (lf 131948912394280) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 131954281152576) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 972874284790382640) (lf 16577650871) (lf 16577650871))) (node (node (lf 1777849) (lf 981901276328181844) (lf 1071965575314260038) (lf 1777849)) (node (lf 35738356244535) (lf 8265105209906579554348) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 8855464088253328293964) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 828747002958528520) (lf 3162383) (lf 3162383))) (node (node (lf 1843393) (lf 8264916049926136627228) (lf 1843393) (lf 1843393)) (node (lf 125907840311491) (lf 8486457137089800208438) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 1026943867457142880) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 7453232280287582666764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3473785) (lf 999900282413105174) (lf 319495)) (node (lf 7449485359) (lf 10469851164) (lf 7449485359) (lf 7449485359)) (node (lf 16107962572) (lf 131953878499386) (lf 16107962572) (lf 16107962572)) (node (lf 17248952559) (lf 1130514567211335702) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403111059) (lf 100064887128118) (lf 882806693443436586) (lf 10403111059)) (node (lf 105015777091763) (lf 837764093523214380) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 116555346772040) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007707) (lf 1130514569895690302) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 1080981567373705302) (lf 7969903271426765963326) (lf 120409073901723)) (node (lf 864796144299327646) (lf 123156845821996) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708973726) (lf 8265123246295321624660) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195163) (lf 7453277314084833198088) (lf 3195163) (lf 3195163))) (node (node (lf 1417349) (lf 100066027552796) (lf 1417349) (lf 1417349)) (node (lf 56630687883331) (lf 9150593966940080570422) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 136354877866086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195211) (lf 7453340366678639755276) (lf 3195211) (lf 3195211)))) (node (node (node (lf 221195) (lf 954848891969896476) (lf 828755800259641370) (lf 221195)) (node (lf 16040583343) (lf 981886979388424232) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 112163071557696) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 1130534358689366042) (lf 1007715) (lf 1007715))) (node (node (lf 14295474325) (lf 12483387450) (lf 891813893100847152) (lf 14295474325)) (node (lf 12953526455) (lf 8043645201829859950636) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189259) (lf 1117015860944044104) (lf 52233044189259) (lf 52233044189259)) (node (lf 140754267504860) (lf 138004280197194) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10537361549) (lf 15033491552) (lf 1044953874362466378) (lf 10537361549)) (node (lf 141300197695665) (lf 8043618185729653817398) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305049) (lf 1080980466318524500) (lf 15101305049) (lf 15101305049)) (node (lf 3457321) (lf 8781532959386884407304) (lf 3457321) (lf 3457321))) (node (node (lf 127005875298467) (lf 8265006121918684200988) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 9150449853951027707962) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 1130496974085505032) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424599) (lf 7231871355800711905300) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p34918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d541ba835d059a0432938c6e524e14c1e371844d08a24c1674891e71d1d4c0e8dc8e94a60306ec2b052ff80ba02ec94c8114a5fb033409d8dfca5eb033c06a92f4a5f71b8c25084ab0aca3a5297cc8770f494bde06680cb249e37d297ad25f1ccd38ce371808b23ce106c21a8e32a5471e149518298a5e712946c552f1807601ba977c6e50d2e1a2c0d0926105f20d92976ce910b723bca975c8670e6d48d691a8298a5d3493c70f52e7859a48ea972c6e31cce39dc2dc91e71ce946b634486f1235a2142971c73f0f0602ec0a5821ea4a3168c344925110414b8602780a4a5bf04a46ff52dd8102017c0e292c125b7086c3b992d990ce1e1294bd2970ee94b5e02f92c0a3c73a4470792c1019a478a96ac73f10ca1cd2969c085008a0292948c6e518b11c7e22684511de51c463b887790e221c7c39487d725214b4638b92cf8e8602ea966c0bb0e7e1d0c38887170e521f4c948d29100e54b2e05d83e50e864b2642a87d2a58f1dc496052c5838608b2961d2451da94b060e281f4a49f0214371924ea57f0e3c25583eaa56f1b8c95b52bd8f4609dc95dc02f04594ae613b822ca56f12fc2b252b58dc6113422892b39d76479c75c52b18c060e3c2848412a473021c91c4007810208cc0658006a543479c77a5295a52a49cc924929d25423a72957c6e308a646e475452ad819e035492f8e6aa54b39d48f38e76a5434a8492a9295253a49cc13d81a1254a38ba955c06f00020432954c04923754a960338233254a031a953c4ab1d954a9604588b90c063b42951c8670f354a8694e8eb0a53f022c063529d84f6019c1719226a52b068494a471b8e3602ea94dc8550ea94a663aa929790aa1d0a38dc71b0e894a5613d808500ce031a3cfc71f0f3d4a4e0c881951cc14a4600283e4800f097c3718297246e1e64003805d00c21c447298e5d0f06479c10d86031cbd4a3e03f80811cd548c6042818724614a364328750a46701bc05d92330e514a2e2558114a51320fc3b152878dca085c54252858b660faa941c6e506e60b8c1ae5279859a0d9c93c471b8e361d5c086528184b6017c37280bb246e1d0c1b3871706ba1dd416681f2a4ff1b8c91b922f248d49f60c8810ca4f705fc9325279852e47840f9527790ca1dc293ac8670ebd49ce37a86e504aa49c6044827724df072c116526d90ca1f3a935c8670e8149a60d086e504e2499e1bb8360a4cb1b943719263810e059a915c6970d16019403382f92455498637281a106ea0d8292fc1a70f4549763ab883f0eed496e086806f24b31d444328728a4af219c3a65255a4aa0c2c76c52558dca0d741808ed8a4a7107c206525190ee2142924c6e501124922927c4350835493638f8778906b21b441a524b8ef202ec38f8746a4731b943719238a49309dc1145247a3723c1a922c6e505ca490e1ba835ca4831ce491fc7170e9e03aa91ec087247148ee0e281f2a473037c0b55237852e48d605d87992467219439f5231809a0292917c6e3089e112c916cef923ce3c02915c6e50182030c1b2522980ce09ec913c1c90405489618186d29097019c13d81c904091c86390884aa447012c8dd47a38dca1b8c1afc08702d50d761af80c506b91c9639287a283ab074c0ea869e8e471c8c4305221823a0be28fbd1f70f49487e15982caa41f1bc42b6920f10d5487635c921b86061b528fac70123e9486608e84c68f77073c01a47278e4e1eea904c1cb009e0792274c46d09d2482290bc0fd24291e861b782dd0f7621dc3d05215856a484e18782caa42315a43fa920f90da205a906c46d09d6482e2a3920981fe1262903c2b524070c2c9015205856a480e08282caa40314ec37f51ff8d6e13c48fec70523f70c3436a47f790ba1fda401c80310ee1d9a3f9c7f323f321dc40151f790ee215a8fac5e90da11ff643b87fc85430a8406351f38d8615a48f8c85b10ba20628f7c6a509a2119424341cd839a072c19651ed86520cb48f5c089039609dc11351e9873a105a8f3c08b073a107236cc7030db1479638187070be9478e14c91e18ee2477e4328798865b1b9419647af90ca1eba8eec06907e21aec1f751db8faa172641f87568b830fc42e085c90d3d4766378882510ba21ba0e7c1cd039e1a7a8ebc06907dd475634686990989474e0d1855ea3a31c1436c51cf818207028e6c6310dfd472e2bd8460a39303140e051c78dca317261ac37d0551105e045841689931a2c2628c348987132434784c2a38b161c2c086fea38715e42b986fea383383c2848e12986b1b9461a51bf898a130c35d91bca36b022c1cb91b4a37b01a41ca83f0a377018c03c51b9834646de2bd8560a36b10bc20b51b38de20db4435886d0f7946c60f181dd006946be2a486fea35b21dc43451ab8d421b142d191a990b2208e4368822a34f08f48d2c6f10f26213443851a38d2a4686318919f8a821bfa8cec6df0a4e101c288519b8e060c248ccc4f90da9465e34c868f0bbe176413e82029b27465c6b684d31b25465e26b84dd1ab1465635084e10d911b1e35086ad0d8d464e19b83391611271e5038335138d464623884730069463e30f828f0cb1463637082ad067e0cbc18d518b8a461b7c2a6846b0a1931a68c584d709b231a28c5cc6709c2323a8c4d189173a13845e4518989ae13645d05187851e187c11e518583de083a361c6a10d85) (ReplayFast.packedGroup 6 0x39c403f9323031e031405e805b0dca06cc1be9391019a096c9cb8ee708a648dc11782291d3e001c9708e30a72f096c062864f0c9616cc32881f52687478414d436b82160674062939d03460dac9778e7086d74e741b393c5021603141b5820d25de0e4e9cb8eb486d70314085939d279e4f149e993d106d6096c13493b127210dae9e88ec905b60b4c99180d500b60e4c0fa877910221f5c6f78edf089614241b54def817a1b8c8f3841d1dba0e1c255844f07d50e4e06280c10b66193c77385b91dba4d0c1fa4391821212721b5cdef00fe063c02d86db0e8e1c743b280bb02a203340b6833727820dac00a87bd07220e4c429c86d10a61a229e8d323031e016c9ea93d103e54f56062825b04d24ec475a53d38216031497753d18ef220443ac936aa79f4bbc771539d86ce4f1408586970d160cf416a82fd273a068c53d80c5041a3b0c9ca8f04a79b21543aa936aa773068c73d539da3be0b549ce826706ce4f340ce93b9094a153473c858517c14ee6473854b021606740c7805b0dee1b8c34586f50d2a2f4426284cb23ce39dc2258407176e4f3c05d92ff0e86003c42a877503e607e49dc85b3237a111a9e7c6e323ce067406280cd019239b470e937d0b0a4a9c23086611cfd4f369ce93cb029206c44ef53cb8dca2e229e2c10b033a031405e86e30d2e1a2c37286951cce4bbc0d182fd1d163a549e293c90a123a448f3841d1d1e132c01984ab045a3a0418c8c3aa7931b8c372939d067e31129e3c6e319414f16062810b25de3a2c0ce8e670dca4f147408319036a30029e2c0c5017a1b9493753c3a5e21e729e0c0bd006e00e401e8e3127823b6a991c0c5017a1b940e181c526454f0621e80a6a77f0e541f753bd8b66193a9ddd3711d594ee60ce80c5041a4d4c73653b7810201f40418e25276b493c75253b384c6096475a53b1a67a3b9a9d7c30105ed4eb60628449089a3bd47838e458baa193a0c0c0390076387c0c08e44a60b1b8c982528584d63ab2105c0c5018202f43718edf23ce107476e8033070e12ac942820aa75712ac61d5227859a03140609226a7530fec1f253a78b6608129d2c36705514e8e06293a18b8e193a92dc05b255620443bc81f3001e000c92d52ab80b61cc43ac92aaa73f114c9175297a52e07da9cbd3971dc94e763718bd6a73702ec1a68745107e1ed29ccc66d054d4e5e06293958cda0aa29c9c6e30896113c72f91e71cb94e4675a82d51ca94e3e0648e1d06fa09349c6c66d05554c86372827126414e2e06a819101020c6416a814f26d64a6c3b0538990221e2a9c3c6e51d364e16044926ea70707141a687b30f6e215440887750e8e07e405d85b308a648bc139864ea7034e0473f537183964dc29c0c3191d594dfe1368e808fb31ee43ec537d810a1b941238228a6f7197432552d5a5aa02ea9bcc74101754dde3a680eaa6eb3a6c18c8eb4a6e702249a453718dca02249ad536f80b6032404a807126db4bc439c536b81aa04329b4c31904314d9e291846b0a9a143a9b1c6e526c54d960339328a6c7069c9b0c27106c14d7e19a828706e14d76143828b196d059e9a880870f4a1b8c34b86e5033a059c0be830105954d6e136822ca6931b949a447a790da1e9a9acc83f0f114d5e3718564a6ab1e2c408873ca6a7093415253518f4a0c04737534f810a0934970534da4d239b29a5c85b0f7d4d260e8827504594d1e1fd8e72a68b09bc101533f8d8a4cd6378885910da21aa993d29b021d1dfe426877e8f4b1e944cd91df264e1b8c3729335267d4d0e3458695025604fc2625341899604b4260533f8f4a477c993830b1cdd4cf6330864aa6730c2c16547238e461fea994c26f244d1e963d291c6a6371a5c98d47178e2e3a0a402c86d10091e963d28cbb06161a5c9948ec88f4b1b6c3728367065e0d746f78ec917d60ab418e87a510ee215c99c830f1bc94cee149836ca6731ab43625337a5361e1a99ac19d0372059a42dc85d10b54cce3a380baa66339c491c8e58a65f03a4165532da47239ba3fac86d0fe94cae07e82caa6530b2c98b8e6ea64708b474f51df86ce4c8c8e347838f06477c14b53278dca4c9a96dc1c525b648ea993d32317f54b1602f86e5247607cc9628e6aa64b0dcc737532397d60cfc65d472786da1c9c3d2531f810e1b9498f5321834e0d9298fc22b045200bc06287a2a473069491c4181810e1b8c37280d9030205a298ec27f0cb6192a3a6c74d10ce1caa5a4cb4914e94c6e98b82caa54f39ac3018e7696930a0c5a4929526263a2410692a91c052d2698986970d161b9413f81a106ca2d2417c8a751d1208340948e02a38347046fd4b498dca09fc0d0836526260bbc327868b0d2a175495684cb1cae3b549538b48a55b1b8c8dc528b80ba3aa475192ad03324a2a982c44f08964c1298cc6e503560b941b2531781b2497a935c0bb24d61e1298ac8650f054c4e37293118602490a987c575098d4c363718ea523ce3a8a940c1c525024a1c560530b811209dc3728229045a08bc0e19280a6131b8c20d8e33083e00e404b5303838a16e40fc52fd90aa1dd297ac0cd019637d2978c8550e594af63718e0f23ce3822922c05f041a4bc238bd245252a4af497e86e31ca21c5c0cc9302a57b1b9403d807f0102399c74081a725791c5e94a8e5125ea017492a930704be1b9405d87430e2e)) (q (ReplayFast.packedGroup 6 0x70c9b992850d261a2c10282030bb20b3433693a506914f469578e5b274e0c640ce800726e64a3c966818f00b64a1405d8745107e1ed41eb81ad018a0304349868b054e4f4433685d8a7a3082415282cd06ce0d229dcc6950a961a2c1eb84cb0dc61b946228c3b0a1212ac72f53a7800e4dcc0ce93a382ce4a9c73f53938c06104a9a1c18f033e068c7298ea9095614242ab528584c64a1272dd2cd255e06740039373251e063c06280c1017a016c3718403083610742178e5b1d5a3a8413593810175396e01992cd033a001c9b9928f031e0314060805b04c602ec9a193811ce60c640cf854b07ae1a2c372869509964eac72d53818e8621543e983870066016c1fd93a707c94d0e0ce800726e64a3c966818f00b6098c05d874310aa1f4c06280c103464e9c9a153519ce600f41fd8070a68f0b3410152cda55e114422781a31e0d4abe9c981aca5071284917c0d5021d489e20e8ea49d8b068c0d08ee284174a0c76a41ad800e082c0d68eb5252a4e8c76241ad800e082c06281ad256a3b1c7228eb9089e068c7614e638c0631726f7c2630632004400981550816087a0d6c19d000e4dcc947820b1d36098c0c7805b01761d1441f87b50e8621543aa819d041639b4003818f018a030405e805b1bde3b0c0d68e5501aa489c0864defa6e63a6c13183190dc61b94622834f0a120b3475d841d05b300cc101420b833a001c9b9928f031e031405e805b0dc6082c32793a30b66175416c825d033e068c6f780bb0e8621543e98ef71e0a398c95f84ab1dfe0fac1c3841c9bdf3bdc2278f04895b016c96642d98416001c9d181a11dc9082e0ce800726e64a3c02d86e3252a4e7410582d9000e4dcc94a939d095a37bc22692ae9bdf06740039373251e4a549ce818f00b602ec3a2883f0f6a0b64913834c895b06740039373251e063c02d938103463c1c91780bb0e8a20fc3da922706910b660039373252a4e740ce928f031e02f402d86e31bde0b6473f9381033e068c7328f0701aa48bc05d87410e86219c42a875f0fa605542848f0123ce107477c8387072e12ac1f183fb1de10b6602d819d000e4a549b9939d1bde0da4947818f017a1b8c9a884ad0c064abc05d874310aa1f4c16c93b91cee067c8f3841d1c9e39d41c3839709564d1c1f15343817a016c3718efd23ce107477a8387072e4d0a957c6e308a64f4216cc319033a001c9b9928f031e016c05d8745107e1ed4913834e85a30b6416891ac895b4a3c0c786e30d161b6c37286951cd637b4957819f034602ec7298ea90e821d0c3a280d510ce215441f875f0eaa203c2548ea5261a479c25584cb022a0cfc61d44a981aa14242ff85f702aa05442aa8557062e14bc25684a923594d46947818f0dc64d448ef82cd27a64abc0cf81a31ca63aa406a92ff095636dc284930ca7a70c648e353d188a2068c95053cfa3ce3bf26f7d373251e1b8c105c1a31ce23b9c74f8ee3033e396406a8def04154f2e2848db68417063c9c780bb0e8621543e986e31dbe082c8f382cd1dba12ac97f471f8e3e3be42248f00a78b3b8c0d68e58a7631cfc05d53a9a49e3b7a9ced3b304ba3a7a003c19f000d4e6e9478e6b038a0e4a952c6e30896113c95253979d8a171475c5393818a4cf29c7c6e30896113c76f91e71db94e1e9c3826904d63a2a9c3ce9904ce3b9a9c1d26f1d594dee9278e3ea5434a8477e5343a7523bb2991c5091d754b161fa84610cda176a925c5b92751232e16b82cf23590dae3018c40800f001c06280bd0dca0dac9378e528727492c0fa436b800e068c73093931ca20dac0ce8e4f00fe063c062805b04c2232c732864f0c9616cc1c981f50ef220443a380bb24ff03343308e548727083472a83931cc5232e0038e51034639849c9819d1c9e1b8c4658e5f1bdf142453bc6031b6d232e1b5819d1c9e01fc05e805b0dc6479c20e8e5d070e0e5c2dc8e5b007a0fec1f287d110ce1c4c00a80d31c8204cc72b4393818a4dea1b5c0c5017a1b940e181c5045a394a003c6970d16042c9e2836b000e0cf416a82fd072637bc53b927f01920b5413380c5017a016c37293cb0632232c0f981c3045a4e1c712934f03662e5a465c18f119549fe0c782d504ce0e4c92d4a77a78a0dac00382d502161a5c345833d05fa0e4c6f7826700b60334962927f03463c1c03f82670dca4c8c754831914ed4c8e0c780c5017a1b8c372822d045200cc117841d246e113477e527f80b6099c16a8393019a4b146f7807f033a063c06280bd279649fc229939aa4ff1b9493f9381045e08a2962c0c50c9e192c2d98651268607da6f7c267033a063c06280bd258a232e3ba88550f660d321c9c2d504ce06740c7805b041a0e4c9dc8e6f1cda39f41be9371271e232c9c18e6a95130c645c44393841a0b5406293cb06324e1c1c9837d172d0e4e9b88e9c800f4f149e98007041a3b2475a837d0725001e0ce93d31ce24f14991810b018a068c9e7836b00b64f4476480071bde3b9c5449391019a4e5a544c0c50c96193c37186930d16197454485de9bdf0674738807f2646042c0c780c500b61b8c1348453273a4e449d881f50ef220443a387d7017637bc0648edf1c6214249be8c9d2783180c74f53b18dc616e476e8a89a3ce3b7c2848a88a73b09a402d80cd01761cfc3a1886510aa1e643ba829b03ea18d465d4007833a) (ReplayFast.packedGroup 6 0x196c7824ef7841a0a6c8f0923a8f670dcc76a42ef85de4dac9ed44c980fe1b8c0ca8509099202fc12b827304fa09fc13c87b31d3e4f4c76f8eb5083610bc20e80cd070e3a347728eef8b66196c32347b3899209e413e827304ae02fc2848195004201fc3718eff23ce106c927842f083a0e1c0d692f30f66196c9378ef707f63bba3d9c05b0c8e16cc7468e8f1d7208343d94e8d80b6113c9688e8ca5e703340648e2a9d1b016c3e9877507ca0fec7468eb7038a08340fa41ad8a12065403f805b1bda3a6c9868e811d42032401c844f041a06b277fc27904fa09cc12b805b1d4a3aec748820d1dfe1ece0e286e50c8e16cc0fa877510aa317c3c387b304320a3c1a541ad87f606b405d52b187f612b293fc20d0725489e3719226a4df1b946075261a4d23aea77fc65b1dfd30c6372938480430084930827f18623b8a930cc311dc6498476a40218292052c03f805b0042132412b827304fe09e47628e9f271e3ad4064803904664b5404a44c9800e1b8c26492278116107401380c68993192c32d85091dfd008628486e30dca0c6426480250042009c061822d244d30c6372831918623aa28efc08b1e0709fc06344c98dca0c6426492cd1863022413c926e901b1b940448279045a00cc371841c89930c642848149029601fc003805b0dc60f5c22784a91d4a37b4045841b019200e4063841f012e095c96a44a98d261a2c044934904f206ce325864f0cb6177a0d6c74325e201ca003c0c5033a06b406680c9000e39b470e924f267a4e9a003c1ad0192033400380c50dc61b940d081a3036638cc25484c9101a30c47718efd1e0e0c641b54c3189521b8c3728c311889396e250810e986320340628007035a03340d984c90952032471981a30342067c371868b0d2a0c6472c8ee71dbe180c61884c525e63b82618c1a1000e06b4066880d06324dcc9ba858508c219b4772480d800e06cc9b980c11d4620341fa85cd1d55203600381ad26e6068c754819f1ca6035425480b3031e016c2508557264e2032264c64b1c8a198475c44a9835a03240d98e33034606840cf800726e61a2c372869527a64b3472d831909523bf426484c51df6129461d44c9836606b406680c91c6612a475d858508c219b477f44a98366068c0628007035a033406484a9245a4dcc96681a127a60c640cf86970d161b9434a85090c0630c478184c9036a06dc5fd8c4923be135c17b830918b530c60d681a3019a3b0c2c284610cda3c12254c4a90c9506ce0d181a1033e06b4064800726e61b8c3728c31036649fc95792b0a6473c1c2558e64a5631a5434583d709961b8c7718e591dce38c4255924f2562362a93fc6950d160f5c26586e327ad06ce34a81a30d16067c1eb84cb034206b406480cd000e4dcc6f68e5b1d8a0c64991927f0a1206cc7615323a6464ea69278e3aa6471b949d5527fa7723bf20d9c1ad0192068c06285091c764d3c0d993529d8b3b8c71885092751396e9ed924f1c3537b67548e250a124ed2618c69503461a2c0cf83d7099606840d680cd000e4dcc06286e30dca192c93f8ded0cc24dd476184ab186137b60d680cd018a192c0d180c9095319847158ec3249e4c8a16cc6611d3506b6003819d018a1b8c72d81ad1cea479c72293a6835b396c0d6819d000e4dcc947818f018a016c16c819f0342068c9ec93ad01761d043a28867107e1d7c3c287df101e4f9c72284a902a24f8c76244a98dc64f9c8f384a91bda4f8406a8155063229dc76f4ded9cca4f9477344a98dc61b6c6f68e9f261a394c7548ead01aa05546db833309514f9e72e8ea31dba4f9606a831902a94f8e0a8815301aa0c6472c4005800a01c29f0ce591cbe37be6f79392a7bf1b8c37292af863231123a4c74901750b6672d81ad033a001c9b9928f031e031406080bd00b61b8c0cf81a103464f4c9ec92cd275a0c6405d87410e8a219c41f875f0f6a4abc16c91e7245a4f6c9ef80d5029d4f7e18c86db0a524f7477e8df10a0e471c1a5834f0bf2180419b82d0a7bb0c643728e62a7b739842848e5ea45b3c1c284922c85b34dcc96683190dc63bd42848ef3069e107416682d8a7b34f6413182651dba391477353d9a6e63a7c7518e4525094f1694293c4a75b0314371933d273e3bd49d693cea45b1b8c91653d38dc63b7477191e70a123b7a966d30d0a123aa272dc19d000e4dcc947818f00b64abc9668e5b1cfe39ac9e9826501754ac63018ede9d8b03547294e5ba562396c95783d7000e4dcc371868b0d2a06840d18ec51d3e3b9c9ec8e59099612ac76f86030a12362a9e2ce9f04ca3b9a958ce5b259a4abc0ce800726e64a3c0c7805b021606ac9e28e9f1dce099405d874110ce1f7c9ec92b11dbd4f660ce800726e64a3c966818f00b6396c9578ee71d3e099405d80c5018202f4371841d27020e5c76d53d79ca63aa42558d8ca7ab1b8c3728c450632394c75484ab0aad4f4e96692af000e067406280c1017a1b8c9d3841d27020e5c73953a5883e106a9a1c05b021d396e0ce800726e64a3c966818f00b64abc94280bb0e8a20fc4078e5b274e4e949a18ea4a7a305b49a753a5a55e396c9d3819d000e4dcc94792cd031e016c94280bb0e82219c3c28319274a086411793d0a74b4abc72d93a7063206740039373251e4b340c7805b250a02ec3a2883f0f6a0f5c0d680c50182))) (q (q (ReplayFast.packedGroup 6 0x26c7548147019a23ec1368ec2829b022c9a48e95038e1b8c8f38ef5029a12b418bc20d1d85071e37191e71dea0fec8da8eec829b001c1369226828f008404d8f071dfa051c06680c91d8638ec9348ee3038e053218ac5b918ad071e136937c828f008404d8f071dfa051c77192711d52180c0e3820b9d2a082c94a41c7813606b4761820d158106b600386e504e21ecc1b041478042026c783814726e605369ee8ea8828f008404d8f07089a01fc0c9805b04d602ec3a088670f0a3a540a38ea90c060c640e2821e828f026c74a80211e0e113403f819300b609ac05d8745107e1ed4281850b1be61b6c0a38ec3041a053432981ad069e0d2c8e382d7059e0da42ff91ac835b194c03f819304d60c5c18a81c70b6e16d48d6414d811209ac3729235045e072c115414781121d0443387130e7e219439a809b00fe016c372826d26fa08a41168e3b045e070c01c82ef012a10140a3801481370084003814d013606b42808de901923b1413d92269bd3026c010814d035a14040f8826501164e7c0ca807f00b61b8c05d873f10ca1cd46f492951d6a317c7624de9829a06b4283c00704de489a280c19500fe0c64283826f0a02022c3718507083a0e5c1c3803304de098c10a91e7273e016c37a86e5017637a43a187450e8e215441f88110fa61ed4420834f0696493c12a8af51c5619046f6828f1d7138ae16680670b66081a6f6c05b0c820f9414783fb1d6d37a69cf826300b602ec39f88650e6a3b1c04586e326f6317e11993a505dd06b604d814d004237a40d68c5f01923b14138850098bf00840a6809b1bd206b40f8808b0dc610741cb838704ae479c9cf819500fe016c05d874310aa1f4c62f82711bda3a342dc871698bf00840f8805b27a63a2c9258eda835b1b8c12b868b23ce1a4c2f18215273e065403f805b0dca0cf418c8281035a02ec0648e3326f631642dc92e8835b095c34586930bc606543728745107e1ed40d6834f18b2317431a8c5f150a07bc3368e96835b1d1441f87b50d161a4c2f181ad1d311c5e38b8e889bdb3b7474791e11d7137a60a68507800e489a0d6c6e518b20d3c0f78a848137008404d81ad26e63a7c9349294835b008404d81f1029a022c9cf819500fe1b8c0d6850704ae09dc136841d27a63a2c75a83970b72033410692b11db5141e0d6814d0dc6022c372860083e3495477341ad81361b8c0a691e700424e7c0ca807f00b63ab47408e9f04d206b447d92d103e106b60108ead1d0209a404d8e9f029a022c3718271083a0e5c0d641f18eaa001c3728365059a4a2c72993191d39026e0a6808b00424e7c0ca807f00b61b8c37a81f104ae106c20e841f0066007c1c3839701364dcc13792cd1d423a6c01e83fb019a37b405d808d0e7e095443287c907720b462ce81e48137053404586e303e2107401982570dca0b44136822b0136140692792f2813708bc010868b0dc605348f386930bc6022c20e839708361404283939f032a01fc02d86e50d2a02ec39f88650e5237c4927809b18ba316431a8c5f08ae313c2a693411875026e03f805b01761cfc432873501161b8c20d841f0db6052418b831501364c2470f8de91c5616e410681c69be3016c74c8ef91d8e3bc4106803d07f601ca168c0211d5a0b440648dec83e305340458021273e065403f805b0dc623ec0f8806726e64b3494280bb236a3a849c0841c91f7022c00386e5019237b41168025018d07c601086e3029a022c37281f105a21806116803308390bbe01c809885a300849cf807f032a0cf49c3805b01761cfc43287350d161b8c0a691e70d26178c04586e5259a3a042dc8c59029237b401c93a5012d07c604586e5270505362848021273e065403f82ef029a3a940f88edf04f609c4930926e83e314240a68ea505de095c0108f011be21404283939f032a01fc02d86db0dca0c6462e85f90c0207c41378ebb019a02ec3a2883f0f6a0d3c1a583691da20b4409593da83e314240a68ea506323a440f8833d0d2e1a2c3728b8911970bf409582f4829b0bbc12b80bf004214249cf819500fe016c13b934904da3b7c7488ebb019a02ec3a2883f0f6a05341a781f185aa3bfa0a6c021273e01fc0ca82ef04ae016c284826d1d76033405d874110ce1c4c39f88650e5202fc9a48e91041a3c0413b8edf018637c428085070db6053418b8315038e16cc97691bd1dd200f41fa83f100e612841c383ff002a3bec0f884bb25fe4f6a0e3c0bb0e8e2044420874310aa1dd41c981f70c82071c16b865323590bbe01085091e021404283939f032a01fc003805b0dca30c4752826511f63b7c1b282cd24c202ec3a087430e8a219c42a883f0f0a1d543ba87b505de232a930c0cd24c123ee75286e5063223fc47d80c6a4df3a4475d91e1841a4a02465c265000e1b9474888cb1dbe0d941b082cd23c1232e74881c504ca37c40ca807f0db60c6410c821f06960d3c30c83350c02232a8f0c05b2476083476883731d753bfe9ed84c982563b42010c07f000e016c371802109923bfc04591e7101a107477a8ea9072e3bb401e83fb249e38ec064922704ae09cc13e8ec31d2a08cc0e2820d043201cc782d2f10f0d3bfe264802100fe3bf4782825704e609f413f82791d863a547718ea9019a071410681931dfe10248e34eff80b60e4c2d98eff0c8d3c16264864b1dff) (ReplayFast.packedGroup 6 0x3a52465c113000a12a6371820d155906ce0d6807f00b6054c9c380bb0e8621543ba8113036612a418c8e8b03e208342dc92c08953001491541b38d16054c34983d70bc6001437181b31d4d082e115822f246906ce00281530d161a4c1eb85e3035a01fc02d938701761d1441f880f0e8621543e986e303663a641058efb1d2906ce00281530d161a4c1eb85e3035a01fc02d938701761d0c42a87750e7e21943cc81130dca08340d980890952194491a829b045e4f2411582cd038607ca254c68b0d260f5c2f180050dc63a34002896b07ae01fc02d80bb0e82219c3ef873f10ca1ca43718df1236a3c041c78dee83671b8c7468eac82a706b44b5807f02a606cc9d98a771d16071428386470cb63b920d9c1b3062e3a7a0d9c1ad02a6044c002807f00b61a5c345825d01761cfc4328799062e4c34740820d0366194414d88cb279106ce03f805b01761d0443387df12d60014323850708ba004c92941ada55a3b2a0a9c1ad12d64ecc089800500fe016c37186e501761d04433875f0f0a06cc745831911e205540a9800f02da0864117823325c2387a0d9c74310aa1dd439f88650f32016c106923b25820b342d986470ca2196c14d93c91dc906b61eb8113000a01fc02d86e3095206cc74f819301764a043a083fb10ce3aac750875f0fbe196c8da8e45035a37be206841f08b9044e4b5811326263ac2089c96b000a01fc02d8eb503264984763826b01761d043a187450e8e219c42a883f10221d7c3c287df0eaa203c420926f1d724a2c08993731bde3a6a089c0691d6a3b1c1358193000a3a0c0898ec30aab155c25085550ace118432886410b660fd2937c96b24c20014941937324dd49864b580050dc61b94930528b8dc64aca38bc20d0e2d044e00386e30aca12fc2508112a4c30c5c930528387ae1a2c34985e30dc63a0c7468ec6a50301fc02d80bb0e8621543ba874110ce1d7c39f88650f321ca40028e811d3e083476280730b660004001864702aa07cc328833f053549be37186e524c34dd4622522f9d8612ac72a496b92d609bc0338005000e1b8c9304ef58942016c75184bf245e394a1b5c6e30dca3bd47548f0723ce0c641b58efca4c325cc063524b871e4e4a915c6e30dca31128e3c4ab021d3b2e0c981951dc529de00293de92d729dc3728271000e0d841b9922b000a1b8c4b59227028e031c7489255011225b43018e8092d729dc002814724aa1b94138800706c20dcc91586e312d63b2c8f38ed1018e02244b686031d3925ae53b86e504e2001c1b083732456001437186930d160f5c28092550bc616e44b580c69dcf4a5c05d4e9384c248ea53bcee7000a001c371814703e23a4c76e806923ce3b7c77880c704da29da778c6e301124f044b64e9383e23a4c7454ee7800a001c77892ad1dcd3bfe16a8bd69dcf1b8c0a3939f1e0e114422693cf1dcd3bc69568005000e1b8c3728ef1188a25bc4b980c706324dfa778c19300fe016c0a3938701761d1441f880f000a1b8c3728ef1255e01a40038eff1d6e3aa277fc0690326051c00286930d16155c2aa84a10ace4b12778c005000e1b8c349868b0bc63bc47734efb8aae36c41ed8cfa9de33a3400286e30dca4abc9dd4e938dc61a4c34583d71d253bb63e88eeb90ce1f7a774c08b08353b9e37186e5188a25bc18c8ea31d6f09b475b4ec580b602ec39f88650e5201cc00183929d6f02240634a7794ee3a7a753ce8b1d1a07c2749c5e31d1b16e46d84e458326001403f8011071e055418c81ac9c6702ec94c810e9c570f5c71541b38d261a2c12b81b29c571a4c34581b287d309c4913420b88a20f5c37180070aca12842b0805b04160e1c1c78df325da140c1f44df38dc637b6045841c8417114437180070aca12842b0805b07c60fac1fe85b9041537a61068abc98630b543018b8691f7019c13780c68a031a4c34585008f6b09f491347b387fa0fec77545b784fa39122dac2d51711142e13980c68a0f016c2d98393041a4e5a04dc19300fe026a281c3fd0aea3bea280c2730c96193c32e85de869b0d9c1a642d9800e016c3718e8f256e394494185648227016c9c881131ca9082e2ba8e92800b4ab400241c7894215920a6c19300fe016c105937304fa39143258ea3029a071c3e988550e8602ec12e82d88417001c0c9814706d2082c0a692b7062e3a0474d8e53095b0834202c2d524b505360a684a91d4505361eb844902990da612e82671d05082e0038147032601fc02d80bb0e8621543e98775038e0da4751820b04f24ef21b4c6e30aca12840c9807f256e0c5c740809b1ca50c5e13c8c308417016c3728e8f1d463ae40448279045a08340e181f4838f1b8c00385650942158402d81ad071e0fac1f185b307fa193c13c85751d4d06b61eb814d89523a920a3c2732679026e06a802185aa4bfa002c6e30042026c0a391e71dea05340e380051dc606b49619292835b3c1c105826508a201fc02d81c5035a16e418b8392800b071c03f81930009071e06493a8800b3c1c13286e323ce3bd4228808b00b602ec39f88650e6a0014761924f18be38ea002c6e323ce071c7838ef508a2099402d80bb0e7e2194394874310aa1f4c2838f071dea114402d8e950b7200141f2414d8042026c78386e3028e479c77a8451011601fc75493491d2a09a42dc836924e23b8c0c9814c86d3)) (q (ReplayFast.packedGroup 6 0x6b273ec00724f64bca720c38f0892020c1b486e30dca021c003816b019e48e402d80bb0e7e1d043a1886510ce215439487130eaa1dd473c8e411c93394497d810e9c831b8c3728087000e05ac06c80cf2472016c0e2801500763924720820d05aa48ea73cc6e30dca021c003816b01b23a6c72392451d0138ee2b28e3b0ac11f3e0028e770f9e09f432785c71cf939168dc81ac8f9f0e3c22482d7000a39b406680070dc6399c1068e450ac21f3c2ba8e788f9f1b8c00385650942016c1fe83e30f9e219439480769c8b0014733820d1c5609e473581c50892020c12e80cd00b606b41c98e319dde39f2254d3b3273a3a6a16bc00502ce001c37186e5028e0b5c73881f1010e05ac01884a90c062e2620e8ede89530b5c254826d1d3d0b5e0a3800705ae4dcc13787df1c890b5e00280070dc61b9416b8b890116479c5f6c41d1cea00c40b54b8985ae051c9c3800502ce001c02d86e30d2e1a2c3728e31010e48e40b587df05fa008c01880cf04da2e242b284a11c3a3a9c3018e911de6397c0e282d517da0442753d2391d4a394c0cb8a769c3b016c7328ead1d323be40cb82d5038a37bc5f6c757107e1ddc0fc85b307e12e2613686e30dca021c003816b019e48e4002816700b606b42348a77261a3a4472f81c505aa2e2408682170eae2b6c41f829f0eee2fb431a81f894ef1b8c3728087000e05ac0679239000a059c02d8083089a180c7408e5305aa04343ab883f0e8a02ec064927b1c4911a600281ad0dc61b94043800702d6033c91c805b1d5a3c1c6f78081273e1d5c41f874514ee02ea20dc63515890b5e0a39387000a001c02d86e30dca38742b284a11d4e100c045841b083a107c0198031070e0e5c3d18e731cfe399c972803d07f611441f587cf0fa21f5c432886710221f24389877907720edc9ad800502ce18542c68deb00b61b6c9478e6b038a4c0c00a82d7059e11a49284ea78dc6001c70e85650ac20f5c0a3868b0d2a38c491c8e3b89de131a70ec68b028e1a4c1eb85e3270e0014003805b0dc606b471d8403011610740188387072e1e8c7398e7f25ca0fec22883e513261f4c42a8743017603249278e1c9c771a2c0a3869307ae178c9c3800502ce001c34b86950e3e3a9c91c87df05fa132c13688f101023aac30192ed1dfa38ec72f4eab8dc61b94043800702d6033c91c8005035a39949918e9905aa4bfc53bc0c914ed3a9e345869307ae178c00280071cfe399c75085b9011209b44c880c68fbf1b8c37287de9d4300149d14e8d81024bfa722c00502ce001c73f9227254d38ee2558d9a91e31a2c34983d70bc625ac4784e31800a37c60b38e7f26e24a9a6f7c05b1cca29fc74c4daf832e399472f8c5f8c06394a53fc2d50219232e4658e5e94ef49ec71f496b9d5a16e474048f19d02394c465c2d517d1213e1338e808fbf021c0b58023018d1d1e1f18555a4da1ca2254c005000e1b8c3728e711d3e021c95d816a835b065c0cd8e61247239ea0a9d3711d49053674581f10dc61a4c34585e31dba16e46d740b9909e1f1c3e2837080db04ac17e4005800a1b8c55680b9000a1b8c0368cfa822749d43e840b9800a25ac089814d0172495494a81ad09524c1a05cc14d022625ac00386e504fe0d841b2864b06ce0b343288153263a489c3a380b9255a06cc2aa93051d29155602d8ef683673aec2258ec282a709fc0038317244e3a942258152829b001437186e5029a4abc08981b3273e203a0d9c14d0226001c0d980670b6e09f491385551dba112476f41b3a4c2053408980b70172001c02d86e30fbe232c9c78e8b1dc63b741068565097e128472c80d526861d443ab8865107e1ca43bb806f258200f42d981b291971b8c8dc88cb0dca1b8c002814d0632498474a820d14fd232e0899261260a08340a683190dca00143718a7e8fbf49840a68113089e1f7c407d2ad1dc51f7e089844f089225ac0028319255a085437186f50dca3bf492782551c7608cc573475fa7924f1a0a6c1130dc605349cf871708a211348dc86e325411c5e3719246835b4ad4763414d82260c5c74f81ad261a100c225814d1d5106b62278153a55a3aa2089c96b000a044c0a981ad252a1c5c3718aac835b054c00386e504fe0d9498e81ad0e8f0b8c76b41ad82a606b498e8e96835b044c0d68259000e054c1b5c6e505b309fc1b282cd06c20d9c02d820d24761dc443287990536194432541ad82a64c749388eaa82a7044c4b5800500fe016c37181ad02a64dcc9ce80bb0e82219c3af87850fbe0b641b5874727be07c476e91e71dbe3bc4301939308220044009841f02a2086c0b6822f046602ac718474786d60b640d6807f00b6044c4b5815326e64e7405d874110ce1f7c39f88650e6a0014371874703e2492c76f808b249e317c718474794ee0dae16c81ad00fe016c089896b02a64dcc9ce80bb0e8a20fc407874310aa1d5474f8e9d0e8e3a8c1b58eab0aaf019c2e683f486d700142508ef50aae0daa3a3c15326e63a7c0d6807f00b6044c4b5939d01761d1441f880f000a1b8c8dc812b27a90b660a9827d05b21d1c32785c71dc91d1e13e80670aab001400386e30dca0c6447880c685b309f49b9864f0b8e3aaa0d9d1bd1db5054e0d981ad00fe016c0a9938701761d1c40888410e8a20fc407874310aa1d5400288cb1d323a3c16c80690aaa) (q (ReplayFast.packedGroup 6 0xb5c043800702d6008c781818087df0b5c0c083ef04ee0fcc04080831d490fce002816703ee060416b83ef04ee09fc27f925500b602ec39f88650e5239e430191e11d210fbe91c92ef03010b5e0fb80051cda39dc73382d708964ab473d42d7841a001473b80830302001c02d86e501764c2c3a18ea11cd6215413f877525ce0d920fbc181000a001c34b868b0dca09c41b0836506e64cb417c4181800a001c37186e5030239c4043816b00622e240028181266239c437186e5010e001c0b580cf004600bc16b8e7d02ce020c0fb8e8b26e63a7c254860303e209f41f983ef033246e477143ef80b60fbc05d43f3889216dc76e43ef80b61d0c42a8755268e04320fbc00503024cc40fb8199101d07de16b81811d6a00149988e710dc61b94043800702d603647258e7d248a1ca443287510e7e096c04180cf00b602ec087844b09421594771418185ae001400386e3030207dc9b984a90f6a0fbc8db81ac87df1b8c8f3808b000a001c3728bed0dc6022c00386e507de082c002800700b61b8c7368e4f251e39fc066845101761d0c42a87d31be60e1c1cb8e7307f60f8c25084ab0aca39ea1f7c00500b648e4736928f1cfe033422880bb0e7e21943948df3072e4d420fbc6e30302479c16b8005000e016c0fb80af016e06b42b28df31d4e12841c38397247212dc7398e6d1cea399c3d9803d041a1d1c03941f785ae0da4371818123ce100c00281f7251639d474780cd247212b20fbc2d703021b8c04580070dca07dc105c16b006210720fbc3690366100c002805b1cfe39b473392e508a203341068df3072e39cc1fd8ec50e22002c0fa41b38dc6479c002800700b620346f98031072e1e8c7398e6d1cea399c735803d07f6033410680730e5221943b88e31258106060028167036606049b98ea1247236bc0d9818126e63a8437186e5010e001c0b580cf00620b5c73e9239250a11a402d81f71de6397c7528081041602ec9cf91b91df9082e033805b0e8621543aa820a83ef06cc0c093731d421b8c3728087000e05ac067803105ae39f491c928508d2016c04181f70176112c226924683ef00140b393730a0e019c02d874310aa1d540fb86031d46082e08784a107dd07de3a188550eaa019c02d8ef9021e128478485cd07e5060623481b305ae001400386e3270e082c9328181260206b20c0c2d7036611a49c3820b1cfa48e40c08ead251506060d9938705ae11a410592390d2e1a2c17e85030302112c226871683034c7c11780830dc61b94043800702d6033c932816d1cfa48e402d80bb0e7e1d0c43288550e6a1d546f7850503ee060404a82491c3d07de041805b01761d0c42a87750e7e21943cc8735045e00140b3820d053248dc31a93c9072607dc203800305aa02641248e1a8a0b016c72a8a7f1d05140e37186e5010e001c0b580cf0062008c91c8a771c39082e00280071cfe3a847368e771cea399c041844d0416065c0d692b71c9d082e10680cd011200140b3805b0dca02ec39f874310ca215439487750a06393c16a8ee703e618d40e1820a8a07083406680050a06035c9228e428a0701a4044800500b601bc01b803d039600d41ca8e7288d306cc16b800502ce11a49b98ea1247239f46d78ea10dc61b94043800702d6036494283d70e3e016c28286051d4a3934040803b01761cfc432872900e2140c2b046058dc61b94043800702d6033c91c9285000a059c02d80830a0e02ec3a188550eaa17f672d85648a0b3a8437186e5010e001c0b580cf24720f5c38f800502ce016c282808301761d0c42a87550a0e17f43019323021d17f602d91c71d51141e62f8e648a0b016c7528e5f1dfa02042558e3289ff3aec74d86031d8d11a61eb81b305ae13fc91c8ea705ae06cc27f86e3000e1a2c91c83d70d2a38ec0d9938705ae13fc04392391cfa1b8c372800702d6033c1eb871f00b617f405d874310aa1d5472481b305ae4e1c27f92390bfa1b8c3728087000e05ac06786970d160bf473e83d70e3e11a4282931f045e141a2fec6950d160f5c26586930bc6020c7808e5f1dfa4bb4255895a8a0f08341eb868b0d26178c02d8eab246e16e4948833f1dcd141675d93911caa48bc04192fe88d313fc91c8e7d07ae1c7c02d8e4111e211a475d8081038a4bb493f44ff87ae1a2c34985e3000a39fc73385b9000a37a473641b3800a001c3e781b300ce09f42db8e75059f021c06341b3800a1b8c72292ad05ae1f3c1678087000e1b8c372816b004600c40d98e8f07e2171474b41b385ae1f3c16780872472001c73e86e30dca05ac01185fd04f2033c018836903660834282850707e213fc2028e5e8a0f101472e44ff838a020402d85b30a0e4b0422587791cc2204416a92aa83670b5c75d8eb9272239540d9808325fe13fc25083f68bfb001c06344ad895a3972282c4051ca513fe74d81b3038a141a167c369000a001c3718e6d1cee39d473380cd041a0b3c2b284bf1c9e0c5e0cb8404859f001418b8e6b038a059c2fe8605010639b410680cd1bd6016c37186db0dca06b473d92a5072602ec28387430c8e21543288775246a48ec11882170d620b3c622850509fe46b23e7c0070dc61b943e7808702d6008c7158eb184fa031a715c3d70f9e48e475382d71cfa0da471582791c823aec756ce91095a397a753c005000e1b8c34586951c76) (ReplayFast.packedGroup 6 0x3ecc10680cd0632071401c821f0f0e2154396806e835b20443db416b8df60e120b3d101041a3da20a3cbeb011f42dc16a905a80f31ee43f2406d90ca1d72035d269000f059c768800702ce3b22003c0072472059c0ce81450d2e1a2c17b87a500d64dcc37186e5010e05ac011802f040609f4047406b800e051434b868b2472059c17b87a50de601e41c2875f0812051c37186e5010e06740b580cf24ca49ec041869500d601b41b491b9027a06b436a84c50376395c0868757107e1d1405d81f7019638ba0fbcec31d8212948c48bce82cf01e400380050276383c702814781060674932817d02da49ec91c80050dc638046fc92f51bea37dc12e805d032e00fc0a380950e6e219c3a080bb089646e47094147800a08bc119931f1bfd01e60b38067000e48e434b868b00f20bdc994407982ce019c003814506021e949a2801d00f2059c9b9814682cf001c04386e30dca06740b5802f02ce1b949ad4167800e48e434b868b05fa0674932817d028a1e9434b8167059501b60368e5683e3001470141678276051e0028e0f1bfe180c0a38e16811f3a743018ed880db0b54744406b80ba017c7284007811e001c764806d000f01ac0b3813b02521a5c34582f70ebe4ab4003416780d607c40b3406b80d64dcc37191b903ed07c6035814703e2082c0028e0f27ba385a105c13b041508660cf80c68417019c34b868b265204a417b41f180d600149b98dff02763a720d9c1c903c90606935821e80d701ac047c005255237ea036c00502763812035c06b000a4aa4702406b8dc646e4035800503e101ae0d9806b000a01b40c08e1280db1a5c3458509011e01b43af41f7800a37fc8e093de83671bcc035838502760bfc09581b283e3383c09d8ed0830304ec76a41678de604ec1c24153808a46ea04dc7450175023e34b868b0de60bd41c2875e80d701ac0a38df080d7026c03580c1000a023a04dc6970d16026c748816705fa397c16a818102a5059e264809b80d6068c04d414d80be4e2a04dc6970d16086417e8147029a0f5c03580c5017a1b9404d822d02ce06ce00286e31bfa37e48e08efe813707c418c809b036507c67408e5305aa07da0d9c6e30dca2e1c5bf8603245906063728a88829b01ac28081811dbe07c40a6860326e23a7a0a6c501029a14240d18ee283031a2c03585010d26178c34b81811d223c04976819f0415060603585010d16030434b821905fa4dc40d981808433067c035420b85fa232a0c0c0051bfe0c64105406ba6e201aa0b3c025003a01e205ad2d5013101ae349868b0dca01ac05a93a3032606447658edf1d163a7c0f88e59256e180c2f18edd029a16e40a58c56816b059c7388197035a02d47274167832606447658e59016b4adc280406ba51e001405a8147274606040b3806900d6023e0d98e0480d71a5c34582fd0dca0c640358e910b6a397a035c6970d160bf4035808f05ae0b549ee8e6481374f7c28493db05aa3a52047c3190dc61b9446388c916fe2e1c20485090a0e180c20580d51d323c1c0e285650942026c08a87570eaa20fc42a87190f121d8400a8219029e00dc047822f02da029471f41678302051c9d1868b016a001434a81671c0a3b7c0f88603029a14247718ec90282131c9ab41678d16051c34985e303024e8c34b80b505fa1b9418c81671d22397c78092ed05aa2e120b3c181028e4e8c05a81670dc61a2c34a8e3a85af4f7474c420b800a1b946fe8df91862385a0c0c14727461a5c34580b505fa1b8c74f8e811ca60b540c083d7237207de37192cd17ad0606349868b1d46178c4b58be8816b02d40a393a3030201940d9416786321b9473181671e0d06ce02480788303001437186930d161b946fe8e051c1e385c18c86031882470495b85e3062a38220b3c3190a1248aa05ac00525bd01ae035826304c23a2a035c84f1d3d001e76885091da900160c08005000e1b9413d836505c64c6c0c083f3000b001c37186e50366022c10581b30116060400286e30dca01ac73582770c0101ae0fb80051cda399c10686e30366479c201818102ce1a4c345806b24aa178c972928714de493c939406b80d602bc05a8181000e0daa0d9c181000e1b8c37281b3010e05ac01792b90366001c0fb8181000a059c16b925509fe49ec9398b4905b2180c1198e3685b31b8c3728087000e05ac067926502da060498b81f700d602bc7238e7900764dda16bc181247209fc97741b383ee01ac05780b503020014003805b0dca399c736820d036602249248277045a08bc1b08365038649e20d9c00500d602bc05a8181000e1b9475082d91cd501ae03582d7036611a4003806b03020b5c1f781b285af060400382d707d239f20d9c06b0116001c37186e5041601ac0fb86e323ce0604002805b0d261a2c7338e751cda083412d81b324aa178c22885b927362264985406b830201ac003827b00ce0b3c20e4469800e060413d87de883b060403583f3800e0fbe372827b06ca0b8c0028e6e80d7060434b868b00d60b5c91c8e7d26c64c841b982f885af03340c08005269901ae0c0806b04ae0b5c91c92ee85af1b940c0800704ae0d840028e6704b64c94736406b8302001c37186e505ae021c0b5802f25720fbc0fb8181000a059c02d806b0dca0fcc92a84ff08a21134983863b0c6e4c341068a85042e478a1f9c6e30dca))))) (q (q (q (ReplayFast.packedGroup 6 0xbf613182fc901f02049b4480b8106492a400c06126051ffe22592be8ff701f49b747f18dca47b23f7c069018d0bbe03e82ee8fdb098496e407380b601ca037c05b00dd01d602d807480e3016c038407780b601da307c6dd0c1d182e36e860a8c1b1b7430646098dba1822303c6dd0c0d143636f850c8b4b1a8c2d2414f80fe053a0f9c05f03e5026603e8098813b01f404e421b8102086a0a8c07f02a1055603f815487cf01841f343e580c20f9204ac07d0129103e041840e87c701841f143eb80c20faa0fcc05f03f107d602f81f4822b017408a410f80ba043a088c05d0221043602e810c881b020c20644118106104204bc07d012d12263528488843f020410f44138106104a362c6a10d890c6e370831a8a231b7c288450f8dbe143a18fc6e1063d0c76370831c8d931a8436444878d4a121a10ec08104391fa68c989c68fcb0cd48c345a78d46169a2d0c6a30b41168e35185a28fbf21743ff477d90ba1df23eec85d10491d76436875c8fb721b43f4478f90da1e3a3b4c86d0ed11d3e42a874e8fa721949d8470f90ca1c3a3e7c86510791f1e43287dc8f8b1f1c3e247ab8f8e1eaa3cbc7c70f2d1e063e387808edf1f1c3b747cd903e20723e5c81f10151ee640f87fa8f6f207c3f7476d903e1db222ac84d08a91ed642688388f67213441847b1909a1fb23d6c84d0fb51e6642688268d1321dc344479390ee20ca3c5c87710591e163dc88428f071ee440947798f721f3219dc81106751dd640888408ee320fc400471390ce1c4a3b1c8670f951bc643a86f08ebf21cc378475d90d61bc23abc8690de11d5643886f08e3b21bc378468990a21a2222ac7f108a90cee3d6833a802b1c7400a47198e320052389c71300291c3e387801486930c640c9826306911d4602f8e928e8f035402e927c8e8b019c9a247438dbe4d9a274c54709d102b604280ac81530214054420380ce080a20cc08b0831081e0338206840b019c102420980ce0822116c0890459089e044822684530224114422b811208aa194c6e50651146637185188a371b8c28d451d8dc6147228bc6e30a2d0fc603483f08243019409040a7810a029a052c085014902ae04280aa86571b9419543278dca0c9a0b2c08702c9058e043816282d3021c0b4451f8dc6147a1fac06907e901ae201806a8e83001495e473f8d6a47d239bc39d23ad1cb60028e168e3f00147094717800a384238ac0051c1d18ee0028e088c6f00147034605800a3802300c0051bfd17f60028dfc8b6f00146fc45b5800a37da2a8c0051be9141e0028dfa8a070014702425d800a3852047c08f04ba140a282c7830435140e09591228a0318b437f44ff9e4205bc788425d811e0974095910084bb023c12e812b21c111a638686fe883b21343c9425d8102097420e808f08d20714095812309fe21543c3821f0632422a27fc72d1ed24074264c0cd248912b622091c488d3023c09590b6883b04a404743dd8d6e1b4217ec08103260c6417e814e811f023c1ee83f78276448a1eec3dd210e42ac86e905300fe0c6413381c507ed0f760a983dd06d6107409d905a883b0d3c0e2808104ba0c641fbc21f0f0e0fce42a875501750f7612e90a520f641347df808103260c6406a8233043a1e2c4088765029e05bc098900286d704ec870434f8276422a05dc19300be0b549b5408f8176023c8609109212e43a47ba906522460d3c1b58368875716b41e7436b81aa064406681c500fe083412d805f0076491439488650e1e1d443b892e3002a043c0fa838707ba12848ab806900be0dac1fb87290b662194963436b80de00f49df9152869f03540c880cd038a01fc12d834f04361e1c42a872d248a0da61649024869f033403f8085045e48c4812804f248a0294394816d10ca1d740a8408f8176023c85590a51e9a41ec82680810632064c06a834f02aa053c0b684fd00b6020412e836b0f0e21543aa836921a6068c2fe4369819a016c12e836886d70204042821d045e4b821b4c7870f0a215443387550e820dac087434f81aa0c64040825d0ec21d8c42a883f0e9e1e2410f821d000608bc02780852462029480181f782da03aa047c26703ee023c16a904720a63cd4828807f0632071410f878710aa1cb40668133248a3fd216cc58508c107de13381f71e86421c82380cd041a065c92d41f784ce01fc0c9834f0326099c16c90dc81770da405d808f03ee42ac8528f4d20f63efc12e80810632033401c8233043a1e2c408873d012a05bc18ac133200507de16a81f7208d02ee1b4831506d201fc0c980bb215642947a6904d1f7e097418c805b046608749e687868177064c03f805f04ce0eac7af90dd20a63f3c18c81c501aa032401c821f0f0e1e1442a88670e2a1d543ba8741002a04540fc80bb070e0f7425085b322220fbe03483f68757099c0c9807f07560d3e18c81c5043e1e1443387b1069d0fa60d185648757099c0c982d9a0a23d6410682d886d7154405d4369a182442484b90e91eea41947ef805f04b601fc0e2820d019a064406a80390466086c96e87870f0a1e2c2d9885510ce204438a872d0e821cf400a8073017602641d583d922a646f48ab4315a0f63d0c8438fbb2102017c133820d00fa08cc96d42fd8416087a16cc0cd24b50b5e2b0856308ea1472105d3590ec507de03f805f04ce0b548298f3520a2) (ReplayFast.packedGroup 6 0x59e0d780c6802b00540b3910090d7035c09048698b660fc20b3c01502ce4382427c39907a1213629886f0907b495c0764167802a059c845408f852e118200ac015011e421c7e7813b1ebe20f40999014907b05bc069803901923aec88d812b027e414c88c8191107a1ce404b8841883e117422d8663238916462c880ea907b4bc43a7929b109a01c23fdc03901921fea16fc0d301d5023e047825b002a0b7c8408fbb038a08cc065821b0f0e4bc409d8f43041a207601c806e85bf023c00a81671f8e04ec7ac820d01960b7c1c6c12b20a10b7e01c806f0e56495c06a838d02de03aa047d07b05be429200ac08f02a61c5400a81a106ea446c027881d07c120ce087925d03f11c6608785c90e3120760c487ed852e20723cdc43d0f1b161422d42978cd2198c37f401582a6023c00a90a51eb20a5c1c6c2c920150a5e01d908101a60334106807f04b6017c0d08375025641440c8884109920b34394928d00da1f4c08784a1107a43dc22990f30af60fa414b81c0802b054c1c68015041a059c7a1425384a61bfa0c5c18b087e029a39ed2f90ead12b61ca83cc83ef00cc1e74015871a054c00a8f43026604ac09f8ffb208e12b4027803b09920344117872b014a495c0fb4653839e079231cc10f0b234a343a5438d85be41ea16dc4ab02290a2624280ec846309fc326416785be023c00a8231041a071414481310592059a144c25905123f5480e8233019605bc01f87fa85130964144821b27121cf416d80cb25523c4216dc13b07190a26119813b1e2108c611892a902cd08c610681c5046204cc16d423184b202bc05982950512086c3c3878d25361e1409d812b1e6a08c43a385b3059a18fc2c88f8e85b70dd40d0820d038a017c12c813b025604fc38a8f8d1e423cd402780d303220f840b681bb05b6082c189830106b50b6e0d08715009e0f840c4816d1e42034c12c808104fe3e3c31c821b045e0a2c05482db0dfe19a49ae463983221e1c3c492d925364a249bc810f02a2114c25084fd23a63e2a2c8c27f06ea06841ad8505856a0cb2146c1331fa900561468015019a0b7c0e282590a0a04cc7ea82330072213a282c28d002a0b7c28281c500be0964040812b027e12b41198fa71f663f9c069803b09920644394928d24ee1c3c08792d7070e128425385b307de3f82256c1c504b21fb410d85b30f0e4bc42564505838a09647ea901d04661324782821a852f13f40b681508417053c105821e851b005416f808f03420334027828d2462061c117829706ce00141f0428d851a013c0e28259203a034c264803b0e521cac98a9257043608bc0fb80a4851b013c0e2825906ea04cc095813f0a0a1dcc92692d90e62086c146822f10a914160d080cd038a017c12c808103e64b5c16685b3095a1ca4395931524ae086c10f822f062602941ad816d04fe1414069803b01d51416036928d1fea40f40c880d50fa6043c0a88453094213f41f49038895b03342648077051a40dc1fe91bd205d0a3606684c900de00f48134015802a032c1468f11019604ec7ea428d802a023c9548715009e12b4117828d246202940548189088210f437f8f6906f63df4790813f1f12127c2428c88895b023c16f92a9015e071412c87ed043616cc3c3929b04623da21f0c0a7095a0702118c1a106ea04cc79080d3025604fc79a8f89021e128425284a71f163e042bd83e903820fbc29e883282e71104054401585be023c11881c500be096404081731e2208cc3f6821b0b661e1c9c4929b0e7a0e340918f3503220354087933309420f847c083ef070e0e5400a80411ef90e3678884ff071a3c8217dc7c50de105ce098833d02760714094813d1faa08cc17d81c500be0964040821b0a0a1e1c96c938925361cf480e8fd502e60e3601f8094846308c409881331ed10bee12c92a3043508c616f808f02a608c47b442db9f123c8422286291efa127c2428d7e84633c840698e0d1c16071402f825901020cf41ba8639045e08c402780a5015205b40c4812b027e3cd47c482fb05b60b4c21e8f7d093e010c24280ed19121d2c1b792770e1e1ef496b8591071a214a31cc3750342071402f825901021fb410d878725b24e2497e879b03e60a64166812b1e6a06449998639107a3e3a22ad1d90b4105ce19b825901020dbc7668ecf203a416c8a087bd0f82034c0b98191021e1d749bc84a5094e194c22a48678b5a0f42432c74b01d51e769208094852f096404082970a0a1e74001882690bb0e541e74855887a02a2428c39507a1213e10d8f0500dd1fee04a935504350b7e16f8fbf0466032c41c8f4d007242dc0958133027e413480190d1032203540b780950ff61ce43a7929b109b03b4268810e907f0b34172874720990b9e37887c506dd0b7e047883f1022400c85b804f059a3a4417282e705be04ec8268f4d019a00ec3a390d50b921cbc038813f21a20ffc86383990b5a10f41e748438a8207021ccc39b07321a7a222c04f04a61114054484180de49643a3483f811e42dc1ba835d058a0cb241ec27f06c520e609d90b6906711ec28e483182de204a416c75f0f9a15a2413d2f100dd209616484fe903f1b3c2f9481d88c212b422e481381a60bf217dc7510eee17243a342f385e61a4417d4811826642da282c2590a0902d603e80b48727017c1c945c180d21702388c0610e21)) (q (ReplayFast.packedGroup 6 0x38be23a85189c5703640b14e1f8d22484a70ec27706c5386e23784969c2f0e741f84e158fba20da1eac7010dfd0f2e1e5801f07a9384e3aa87210cb138461cb83cc9c1f1ee43af4e0d8e061bfa705c6b723f53826291856a9c0f14e4237849890d318544344e058fea208c2d08683090d380e237849c9c0314ec0518dff82ba06326fec11d0d7e132a6fdc6bf05ed37e6236849a9bef1d543da860c9beb11b424c4df18d7e047417b4def8e0e1bfa6f5c53d18bd37a63b6875e9b5f205c2b44c5f82ba146262bc7f70911310613b836098631c2437f4bed8c3a10a24b5c52f12d52f3e26e8570971311bc28b48398a4a20e25c3d34b06dd2e1642d86c696ff0a3c11f4a89a66a1b0a53fc7b1101129de15a832694df072c11349c7810601f4214486981060204434496b80fe01f44adc33702f523c63a188c9900e21d642d86c290d31634306483f8e161bfa41cc4670a211f5e02f87d725924934967800b03e920c629d851c904b0e548eb481380a2029a3fdc3e50aaa01ca3c4c1a3018d1e1e02e84ab0ffe476c08a466ba51a1cd227fc0cb0842010405a43f387b2444c1ff910c87b30fec1fe910e871b01140534383834a037c0b1436b8c62111a17ed1d10db20702146c19705aa0432128c4750a6e156428b424d81b206740be8162843b079415b82ca8417160c37f4181835e158a0a3c085031902c62a386fe81370e841cf869e802b005404d80b1028e3d640648fc71d4a4d3c027817382e6053a0a3c0b106d502ee21f8189014d02c604d8015028e032405887fb1f7502c604d8147019202c410e801504160a3405d8fdf06ee09c49ca8fea8177071418c821f0f0e4a6c05d818084170054105824d2461082e00a8875028e001410e81c5013602bc058801504a2448c80e831901a64d3c0b6820a84a3094406982fd0cd6458217ec1c527a20bf2128c66b2075053e0c4814f07061bfa0a7c1890dfe471433782ab029b028c22f4147828e087400a814d029d05ce128817284370684063414f843a026c0a780b101d2086a1bfc37f0dfd086e41f838d1ed1053e10e809b0162053c41c821d038a026c058814f02763dd44098f20829f05b427f838d029e04a47b4414f838a053c10d438d825604ec10dc1c51eea3cd418c80bb266e087a0a7cfd525a608bc10d878722460fcc82d409b802a026c0a790e121ea0dcc1389394829f026c870809b21d208740a7801521ea0b24752866b1f8e420480580d302de0f6405d838c87b300e42c8414f81360dac7ac409b802a21d404d41258cda30d204dc14f212e026c0cb8830813704940a78015043a1fec84b908b213a3eec01c8261038a0df4164809b00e21ca498a88250435026e8458fbb00723fec3c48261038a020402f82d501a204343a987590b921c4c926809b070e0f640fc8869213120c6823812b21151fee84580050cd642723c4c12b208d0da69b68096829f049410e8261038a00540a7878922c2448c7ef837d06d205bc3fd8825845e4e323c4c21d04c2071418c821f0f0e4a6c05d8015024a053c0c081230592416a0c0c789025606047ea47899f6620c47fa414f800a053c8b091230cd74d3c027824d015215241be82ab0c520d3a0a7c261038a0c6410f87892512053a1a7c66b0dfd053e002934f02da06240a780d3030e1fb481d418190624072092c21d002a04940a3814da552053479a812b1ed105367b48181104a05320c0c373029a05b40d080850e2a09c4063801707c105360d0837704e209840e2819101aa082c189835b059a1d1c3a982a525b208bc10d4125824a051e1a78f42824b087409281c509fe051c7ba8831029a06021fbc2730549051e0a383f6918f09cc32e82a6828f0714418814d028d13fe0468261038a05bc41f8f7509fe0c6410f8787253602ec0918f34907f0fdc13081c50632087c3c3929b0176051e09481311fe904960a3821d038a04947ba82fd029a034c0c0cf3502463c82092c147043a07140c08fdf05fa05340698fb3024a3e9a0c0c147043a04ec0c081871073448c0e282fd01a640720a3c14702da087413081c503023dd47888319010a087c3c3929b01763cd410cc0650431060610e8261038a06047ef8319043e1e1c94d80bb02523eca0c0c261038a4b4c117821b0f0e4a6c094813b224602ec82d414782da087400a8273018a09840e2808100be20e40e0857b028e3dd47c78f8b0632064c2298180828f04a409d82f302a6051c7ef4839853a0df47ea92d31ed1204620f8096862b19b422e421d802a429441c83151f7e087446346678cde199c37f421d86ee09c410e826521ae1984154421da0f63d3440880c903420ddc1388039054a08bc04a87390e6a4a6c98a821d06260d6c41f90b6918f20e47a690a521820c547df80c9119200e483d88c70e6a025c20f8e91002a232e22d845d0cce4712464d07b062a3efc408c16f1022400a44cd1c508b50de62bd81c0862b3a4400a831504e24d3c0278378862b2264852907b2182232483d90a52182226485b831501a6231c43248c98002000c17e48c78632098c0369315029e003c10f487583420ddc1388874829f0c640c9814e913305b49a7801490ef0b341b1487586c20d8c15d832c90e7053c91f876086ab0d54063416784e2059a1bcc24d26a60a9c054837910e318a48d7486f835e3c0a436c38907c5) (ReplayFast.packedGroup 6 0x13b629d81d90a420c2c38286d5099a1a943af87b91c8a03a4276456d817a022c043868f0ac6147a276c5210a7607643af87cd0116021c761445f8dc20cc429086a50a7607643af87cd1d890d1e9978e44868b1a7416542fb89da3ad2048c091037e260a16ec7b9090d08de31386fe812302440dc888e83b318944ca4091918a0cc435086e10112021c29782370122241c46887570bf247e446b81490e8623540ec84eb2106085c46f41d989c22332048c2dd0616231411b86a10a5e0cc437080910c461d5c8fc86f10f560ab4356816d03b217e417d896d11121d0c18e895d09d61c94270892685f70cc431182ad042e0bec22f41d986621b8431186f10f2e1d5c0458087128e085c2c681d908be1a2419e814908c624fc418851d126205ac0498283047d0246356852f06621a84370808b010a01ec044808711361d7c3ae87cd10b21b0c27084d7124e0ab4297821703b241fc8278fc321c20d1c1a280911d1e112c2b6489b8116021430886250c3226544c589470a8a0f0c22342378a5e231419886a10dc20c2c4a684dd046e226c35686c310b21d74311898a9137137429786a1120e22463ae88590d9108de04484dd0a5e05b419886a10dc202140438891113623a436388590eba184430c88bb0e121bfc486907f046e3eda474c08911be085c873489b91d202fc015820306621a8437080870d8e21643ae86110c3222ec38485e50dfe263448681ef20e9224629784dd06621a84370889b0eba216436388909137186444d4ec58116021c0748ec3859615ac34e854b0a3d22e630b88b89d831ab48d54ebb810a022415184229d731bf412a4ea5810a021c2a38109031939a629f84e71be9382e32087752665243629083310dc21a8446f88890d5a14e429b853b121a24dc3128a8891cb02f4045808711ca158c28d499b8b1a168a4a6c0bf017a022c1b280069113253444449958c3224da4a8c4070a1924e623384888bf3022c04385390bf11e86203860c8bf311bc28e42dd85ba17e239ec88f05f705244b942dd85ba00a405e81210e7a0bec27889a48e7b1c144d242fb817a00a409082dd05f5117e3708089010e0c7c734873c884718ac12a42fb9c16269216ec45f11fe0bec16e8939111e048c21188c50f42245e10b899a8f43022404387a0884702f401481210116021c0a484228f4304ac83f45f991fe17e449c46098f6a182222fc93905ba23fc22f89950bf3245c474445f85ba022447f82fb111e0ccc29086a10dc202fc04580870c961e84752897313363aec75c90810bf21d7c3e5883912a214fc2a2845e9d77021c09590929d731b842fb86030de21eac18f82ad11d13a9604580bd00520484128853b08bd1e8605e8029024223fc17d82dd1272223c04580870292048c211c9730f42108c23a84b70a3d1e8604582510a721e844c14ea384aa02fc154493985f624e444749958dfa021404482a304a90766370833103b124e605e80bf06ca24e24a6c14912d922ee45d89950c3e22e245dc6130c3222ea49cc123025602140438ea485bb04b416e4423810a022418c8fc902de403216ec8ff05ba108c4744917867e245a211c10b0846245a16ec1bf02460bec47f8029021602f40908df502560b7449c89431d46137c4904939805204ac05e81211bea3a8c3d0c4dd12a10b7643d88871102137416e8725867a1e8216ec6ad055a0b74361872510c5244e0a4873d0639241e30c88de91cb022c04384750a39233e01c807126da0bba17dc8ff005202f4090810b010a021c09682fb120e244c46786fb11c9244e05e80bf03720d6a486c94709ba25e2467c1b9119d241e04280870dfa2396091818c919f022c003920d0112021c37f81bb0a9214f4467842311ca240c4858907121d108e1978422919f022c044808711a2236c46788d711be1374483c40721e2457c18c909a91cb241c26e890c8f430224043908d21c60c6489244238d5a0ab419f87a085f700a405e812d0242483447f86e1017e022c04280870372048c095835b031a1bec29085491d6a24e4472894d12261a94197833f1fa2448c1b7842305f53ad635b86d498af315c38e4ead9c1e121a751c085010e3a8a755c8230eba19fc2d14ea98d6e13c438286d49d4f218c3624ea5a1123f440b790169d47407c846816f1fad3a8613a81d104093a7e1378e969d3b01440544e9b823a11b424b91bd098d076630c82170eae4be418d41d783ae076434f4e99a316135c2a68daf900a36ba12cc08104b24cca74bc1c90409104e224838f07d63bb42094e958aee158a749c37d05493a46226838f0b720faa747c0d51c653a2e041844b0fa53a0e336837d055508a6136824504513a062c691aa9cfb169c73dd1a90d8939e619a836e9cc301947304c5f88ea317a739c58d0b4139c602b884e9cdf1a84736c6c7066a4cd2732c335051e46ca731c72110bd398603484c29cbf14242064e5d84e20a9272dc27106c520463e6875e86f3032401c83790af6116c0b688108513010c1444e59811209dc0634e5784f6080a72ac53d03191d361ff848500e21d340764e3380ba38ca729c057006939462cc8e4f8d7a1a7a726c1a501be0482725c52b0ad2205c40c87f510b6122433e86c29c9313e436c4e478b16168a722c465099e1222721c30f2655390629f86fe9c7f14fc24b4e3b8d7217ac718c7010da5))) (q (q (ReplayFast.packedGroup 6 0x24e606182a88e2b018c0138df300d701ac38a489d8a4a24e2280c24d0bc214041fd80690aea2272280c24d0aea14024bbc027002e0f4431683cc913b04e489d45018afe160c27a80050a0245d489886cf052e1bfc44ac45d0c5a17d2280c005004e005c1e8850107990936126897e8bc301a42f090330af609342f08ef300c601a478f80672002118433688952025178603185b5049a019c44e83fb07fa3b54820902b200e410c2ba846108b6264420f842f087240ec76f89770b7217848224ed5913a0fec76a80630b6a391244ac20d11293b5644e83fd0af6161481f489d80c63c9c12680631e4a22742bd8f1b00c6019c78b806900ca076479485b9027e25dc35d85e30d32131a44ec0631e4a019478a8f1b049a04fc79184a70af62552126c0630ace093476a889d1e3604fc7914ef98faa4b242e492cf0012043a44ec56711393b562b38923018201a403284cd09c2136c26a894b12c2130c2b08e07113b248c44e824d1da93bde2c686150b453b560318133026a3daa725c545052d261606186650bea18bc153494d8b1616822fbc267080909362fb82c9049925160ec9172913b138426d8105129517fe1fd83fd22e2460422d841f085e3b7c8bf45f79246019c44e8ef707f60ff480390432056118422d8991085e10e4328841f207611241c78edf1daa411413485b9129a263c2fb85ff1c961b244a288590786208c2d089849dab3b542f04edf871e112406085b30ac6158425084fd1dbe0faa77bc89d1de701a481a45e18cbe1bfa2eec5e10d1a177244eced512463bcc230845b113a133427084db09aa252c4b08ef58a8a37d244ec06700d240043369013041a227436488610f9a15a429082969de73b541fd8e4588b61184336866903b2019c7108fff205a4044066820d1c8a3bc48134e4580ce3ffc2dc826908a201947f8845b083e118432889910186030402c8023004a020c1c7894d0c064024113822f246a1bfc72281910a9205947fc4ef188620a5a126ced500d2093480d846108b60fec80c90211c4310e414b424d826a3b540348eef049a44e41fd846108b6264489782d78cd23882126c0691dde3b5406083fd07fe44ec896846108b6264421784390cd20b5c486824c9ddf45241fe913c9dcf44cc1fd913c90cf009c00b8866932b265400683ea83db01a403390b51c1e19b489e410d80fa00e404b87390e6a4bc494d87d300de07b40864edb8a763b6a772c4a10ac53b8e01380170c52189c1e74edf9dda103276ec48b09f50e462a383909db7030401191af02c93b6629c86fe9dab030403186e30ac21c7a768c62908313b3e134825b1ee219747ad48d38026000c3fd43b9807a01c41dc87630e551c164af85e911a50c1e35c83070e093b3631786fe9d8f11942434ec585260dc2761c9090526257a754cea9099e136c48d4ea9923e13444aa4e8fa3024e5488e4923861e248c0318e8f1eda248c747806500d2130c8a3913b20be0ff4253891a91a7256446981ef11253a3e060806900ca158c2b086b708ea131a722c6e308b648044c8c4610c52116a491c4f113221b3c06080670ac642ec4c889230182158c367806903b244ec2dc914c9247264436780c109ee13c42b18027002e11842f485eb124625144c283d1076244c24c8c30f1d1e0304278856313223912747c0c300d2019c35a86d30bc21c043254991925626441ed89629c8b01a489d4e2188721bfa708c5930bbd383e03480631ece083487f499584b61f5a4c6c25b07251c4638881f493170aec194498387120fe41f14979886e0e5c20b496781a605bc0a845138a260d7a4aec1d504052536207863f0eea1f8a4a1c50902a924fe0c880d5022924c61d2869e924f09840fc4921832e04523dac7b51011245e03382050056031a401c80302f5243637286fe920f11b4474c6bf0d3d234631088d091bf11c41e748d7876239ca46ac301243d23461d785a0919b068472c48af867222ba462c42711731edc41448b58b62015c70848af8c4a024c3aa87b1085922ae31a858f0c0d226e31880a304a9223e3118335050e090a444c4f51c0d221e02880ac910344d47b883fb227d21267a490b307f642d23d5c82b0f02083a39ed0a3216e180c85f47258fba2122382c7050da51a2638284f70da915b600c8ebb09db06fc230445fa1ce3f6c11991048033006447f40918c0642ba00cc019012223140de888f0616117c0a489170112021c83f445f86161c2c4b985370116021c28e868f2331006600c80918122269200cc01906163aa44b34019837200621a3c6b50da50066250830b017a021c00c855f068e1cf48474347930615344b941d98cb6118200cc4a1061617e42b681d90e0a1b4c22d808b010a00b400c834707a2111c3318460868f17ac23041d98bf202140168019011214ec1e681d9124222d44438943126a0eb40498fc5042e25e20ecc53b0a420c2c38284a10ada1b5426685f90dc2076443c88af11560ccc352846511721d7c3dc8487075a22a20ecc53b0a420c2c38284a10ada1b5426685f90dc20214044833103b2117c276869d068e22044a38093042e3f0a1a3c6a51c1e0d1a22fc53b03b20cc429085f90dc224c4352875f0f72117c72244ed810e022c28f854b0a760764198852106161c1436a85f90dc2021404484ed1102024c3448e21042e251a344c4cd1059) (ReplayFast.packedGroup 6 0x25dc26f84db0a92133403180690c761bfc092854b1cc206ec754412580d2018c7c2857d024903b6031806901d20304011894b0c723c3c0768f41031305fc0b240ed80c601a40328f3301d2252c31c8f0f099a034431d80170322043c3a9927501da029c0528631031210fc222893d12a6127c0a489791f02250c37f8f850afa474a222c63100d2019426186ff070215f48e7418991063bd443f40ed80c601a40328f3301a20644087875324ae49d431c8f0f02da03b40a880431ef625e47c085091f0a111403180690c7603040c486ff0afa158231cc06300d2019479980d10e723d040c8863912bd1ce601f806300d2019479980d100ce3d2c06180c1004605941af816d01da1d2c3a7928d0e720a340878f73015e0c9404a8f57045e08cc7498f5c9297133403480651c0e24f4261854b0ab2248c4a0c94109c2252a4afc03f02de03b249cc74f0ec1093601380170a7e3bf2105c20b00c601a40328f330af616147c284a51f05082e250806300d201947998f670c76082c7c1845b08c209343678e4b09f5093603180691f0d082e252818b89aa1364092c92312f90006092813f12721184000820b049a01a4033806500c6016400b81f11e363d9c7a48f2f1eca113c7b7819909560e240ec866d11023d6c2dc83eb0fb2257c786818b052d19963328c3492bf01f412d80cb0e9124e62c28124912b1be4220895f08b9198632d864c8003049409f8001024a01a409a901a8bc3198c44a434f8b0a264209cc5930b6100061fd824d089e082c092806900ce018c02c8661033212ac09c8ee72166161423081d90cda220487e85b9019a08344ca800082730934092820b07f61784330806702723ffc81589390d9e1504277834f1126404249cc0051c8a40aa330c06520ae04e47f845e1849a049410583fb0bc2198409c89388cc301947f884ab0cc124e649c85e107f6082c126806700ca415c859845d112619b487e4939824a13bc22d4661889e0014033806500b23fc47ff8e4508ba19a40cc857f0cda257c8088fa300fa00022f0c3fb041604940348ee7027240aa2dac3cd09ea116a1a7c0630b6a26141a7420b841604fc092434f86fe0d3c49c44cb8b5a0792249c2172319082e092806900c607c42658e9b0926082c23082972279082e03181f10415124e24985e100c6219c7b745e1849a113c013801709260f3421e842f0996018c0f8812500ce019402c8963228a418485e8fdb0106066425580c90bc2118433080012209198603390bd00ca41840138017079a10bc8a280590cc2453c1348ef91d21258e24988668bc33a6c105449380c60494126806900ce01942498f1b20363fbc7fe90210b0a118433684eb1126403a265c125004e005c2478439079904ce34e8691099504960138017024a04cc2f0896308720f3429f845a92c701a403189598e2a3d9c1ff912c8e2b0ff41fc8f648bc304cc092806900c6407c7b591391de60fec8974133849a152c73081250266150429f8027002e0f342f082c90e29227e35586c28bc30c3c44f893d09be2582099c125049a152c730845b087215142a481330e2a178418891ce8e2b01a40318f2320620fec81445e19d52227c49e412580ca17844ac812507fa1c541648ff68e2b093409284ab0a961c2a092c24d0a963984034806700ca04948658963209504964ac806900ca04941648ff2824b0934092854b1cc201a438a911312c712944b14e0f846643ba38ac5e1041a09344ac854b1cc21c547074001819a083412d87d31c661ca4000806e9c1f01a4164903092b317840348125049a152c730806700ca256489c905d2172440c449c4ab041a224a4acc069049a152c730806700ca0ff482c90b51c1e1c5625288928bc301a403185e103e23d9c7b583f91ede3d9474d808fa38a023a385ce6112c517860998125049a152c730806900ce019403185b51e323c7c78d8f151e2e3c8c25583f91e4e3c7474d85e10e0a1c2c76188928e17018c0338f1700d23c7c013801708ae196c1e78f290bca1c2a382c46112aa1944270896106121c122f0c83f011d0496061806900c61c542f081251e3e3c8c1fc8f271e3a19b49ca8e9b107e1182092c5e10e2a030c09283fb07fa41048148e45272a3a6c41f4125818601a480d812520691c2e2dc89588bc31c54034806302661c2c7b38f6b07f2199c7b285e108c11c2e38a80691dde19b4230870b22720ffc2f0912c8e170fec1fe912f0bc33a6c8e24579a2da0ffc8bd450187f60ff48b8424d8bc209342808efb0e160fec1fe8eff0af1252606191710cda252422e4eff9dfe15cc8b745799df61c2c2f0824d0a0215e2780c1c5072515e62bc83fd07f6001437f8e9b0af645ba771c26125ad3b5637f8e9b88763b8c22e4e8f8d7e3a6a385cefb049a1784280857b0e1525268e682a6920b24141478948913f1364268894a8e1715e4002806922f20ffc8b5917d1de63b522bcc0c300d21c2c44f8e8f0af244549ca917c9d1f1c2c06183fd0af23a3a44fc89f07fa15e41649146913f01a4033889f0af2433244fc20d113d3bfe0138017092a3bf62a083cc9df71784126857b1df5257e00b80a9121318ac37f48b192be242414788b09df7018c1648f6c9de7009c00b8439092a0f3276ac2970dfe10ec22e4501849a178403185010aea3b5276fc041046602d276ac1391ed9)) (q (ReplayFast.packedGroup 6 0x121a086c8110ae103b62ba84fd0abd030e1b9836280b3016404ec13f0049026621f829680b3027402c857b1cc216042c38099011e0fec1fe800500ce43248b7894911260f6204ec0590b02161c04c80051da90166047802500b202742a584ab1cc2030a04ec08f00b20264012892307fa0fec002806708b62644230809d052e1bfc86c85ff0cbe263c2dc9182813b019c222843906ea0c14864915505aa238a02cc97f08b6107c047809907fa000400280d101d2019c02c86c910c21f3404e850121b21ce40f4917f1fda1124064856f0ae20664297810c813b118432880010132023c1fd83fd00ce19b404e83d921922514264825b08a216e439487cf0c810276047809907fa1b2443087cd08b60004074843910ce37d404e84ab0add02760008099011e00ec1fe80d112aa1b2443087cd0ade15c40ec852b0a5e20f43a94017818201a40328027002e130c04e83cd1c0e158204cc0010132023c253802501d203b42bd870a81db116c04e895509c2030e1878960813b01a403284c31dea152c491894109b6137c4be4099804a0c2c000808f0132116c20f806301a2030c06081c1088a05b40768f13007e07ac250820b0ea64bac04e8097045e032c1528f608417018c0338f4f01860304146811110ee3dda0f5c063011e030400080990382116c22280ed1e2605b40f585631f2107ae000803f01a2023c2c881d8824b0dc42b887cd0f8503b603187170fda3e4a04cc0d10182018c01180170ace15ec7308f910332113c25581d90eb606ec3c188830aa613f40b28f4502de14247898f89086a029a012c06301da023c04c87151ed6161422d808f00c602640768f6f0e2a3dac2c2846103e204947868ef10049049621f87ec804b023c03180ed1ed21124041841f000202647b2804307121c547b58f6f00ca3cbc06880671e9207c402c8025069e16142308ecf0cda082c7ad8f3f019606449bc409980c603b40f88299087207ac23082971edd009603380631e92030c02c802525d604947a98227045e091404c80cb1eb507ae00080e900ca018c0f54299800203a4032806308b607ae2c2814283d33a6c21e845b08ba1c1c12686fe81db01a407680c903d23b9c777879b1fb507a607680cd0192018c0f881e907e63f320f4c0ed0192023c1fd83fd0cda117423081e9087a161489741e98b0a3f5a076c00101da023c1fd83fd00c607c4061806900ce07a4773912f2166132487e93990cda4e5412784610afe20fa0f4c06303e2009c00b8e9b03d216b41e78439052e1bfc23087030be907a60348027002e3bbc0f49145085e16d20f4c08f01da000403390bd09924414032906101a201a4777803b00de018c0f8808308920e3c0f48753051a44a42c2837708b61184222866683d301948308067217a030c02c8713024a07ac0f490e70e3609140cb82a506ee44a2076c08f000200ec061806900ce019402c80250e564bac0768ee71dde42f4830858501a2116c20f842f087a45147ed838f01320494117822721cd03b6076806303e20a642c2845b1c421182186d14d2286180c872429980c600040748065028507b62c1857f0dfd07660cc84ab021d03b604783fb07fa44bc2c2808f07f6019c85987310f3e1ca493b80c300d2018c012846103b21944336888121fa16e412f820d05324b5c117822721bd023e000806900ce018c31d80ed011e42d418683791dce161422d846103b219440f6866d227e43fc12f80cd09921cc43cf829b06ce111414b437980d2023c89e830d0002023c076803b00ca01a482c80630c76030402c858507e6116c23081d91fa610bc32881ed0cda44fc03e80c9226e01bc87f825f089a1ca439587310fa64bac3cf8199053644ec1b38378861b0004032808f00c603a40a1408f81da01a401380170afa0c341c0808f222d0e0609f830d000203b403480630c76132c1f9806900c618ec1c086391131132e26580d1019a03a4060806900ce01642f08fe50e72433c8bb825b09921ca4395928d25d60a348ae837506f215e48be4739804e005c332c42f236a381c1e645e1804e005c047c3ab1d3601a4031863b0872023a2bcc1991d15132e066803b00d2018c31d806700ca005c012904b041a01bc838872b25d60fcc7d88579083e026411784ca8af3009c00b83aa87e7005c05d87ec861b03b4034830d027e15e2186c0ed061a000218bc28f066a0dc2186c57d00d2018c31d80e90186009409f83f3062e16042bd849f1cc2199444a866308ba18b43188227061a22c42f088b7115a0ec426891688bc301a448284d11c1e3f8a186c30d0bc1199618b858100d2018c31d883f0cc90c5e2be89910cca0dd4034806700ca04fc1f980cd0e720ffc83590c5062e454239cc0cd00d2019c032906f2196456418bc20d04b60c5a332c06900c618ec332845b08c2111433486fe8ccb01a4031863b238915f62be80c30cca0d3c31cc0691d3615e22bec06900c618ec465837d088a01a4031863b238a199c2304445818215244214381887a15e2105c2970cd23b6a076c06900c600047b3820b01d9049604081c50e2503b6034806301da04fc7c140ed80c601a40608027002e1334076847f09b6121426f8f7b079a04941c0854103820c444be438192ee018c034863b0dfe0e048e7857d0e0639844b0412581da11fc013801700d2018c2428f7b079a) (q (ReplayFast.packedGroup 6 0x148c6b24cd99aa635bc26c8cd899cf134c26f8ce68057021c0158f02925333fc2688d94924b356c26a8ce2923b1ab43548be89233485c7ab8f2107920f041e18547056a0424165814703ba3d2c0008919027e249448f8929123a14b46fa84071d32246a790c54708de0574790851c9eaf151c07f849f027e4812195c329065602247a24f4f810e02241954f4b9e8a00d40ac8f029e8b0b041618034828f021c0a34f438d5a1aac5c84f418dbe1b746da4c9d8dbe1b7464e4f3b880e351a79cc52d0a462eba79bcded088d3cd613682269e430f0c6d9c397083136be6d786170c322cb26d7cb6d0c4a35225b8cf210c32184c5b84d478a9a36bc8c54b299a8e185c30c861316512d4679a8db30c322d4279ac6130c3e2d3a56cc6190c262b62799cb4f0c4a34c2798c62707a93cbe309861916b93cb68eb85de9e5718b47354f2997a6149c5d84f27828a14423dfc7bf06e13c9636f8db69cc31b7c7304f238eba1ef41b843a5874a16c2790cde30c3e2db278ec52b0a46358a6a3cf1d1a8e18945b44f1f8a5e14b45164f1d8c3a187c5934dd39ba6187c30d8b609e331ab45f54dd39ba6188c5b44f17809a029278ac52d0a4634c2789c52f0a46293a788cb6d0c46375a787c62b121905e629781789e13135c2708cea920f1b944834f078a9a2f42782c6bd0b361a7a781c32d065209dc1134eff89d6130263acc7518ee149c64c4c758a4614b463a4efd89c23b9c2d14efb93fa148c4ff49078576241a779c6a115113bc61d4849c9ddf0ea473d4ee7a3521b0a76dc6270b2617942d84d458d52351276ac6bb0d3d3b3e15d8357064d3ab6756852d0a5e28aa761cec318ee14d44ff4ec38a5a14bc4fb4ead9a6a14d45294ea99d5234ec29a8a589d5314b42978a309d3714e4237805700a61272749cd670a4e348a747c6170c2a3472598cb310a462cca73dc6151cf639ca73fc6230eb939de1d888299ce60b7616e88289ceb14942958da49cd71b948d74e678a4a14c46994e6188ce3352725c6a91b6139161d98e049a5b1494298852b1a59383e292852b1b5137de22b8ee89bc313745ec4d3f8a56276a687c58b0d5246aa677c6bd05f10f7627883dc99ab1a947564c5f8d7e04742624c358bd21b4a513c6a90d8915f629e857c92630e8c49849c789a613746c7498f8c2a263a4cac2bb06a20ca24c8c9910c461884593499196c2189469e498f8c32185c591498581261d7c3db842a92ff25fc4c28a230a5a28da4c2c52f0a6a346a4bfc5310a5614cc514497d809e029a4bcc61518f125de30b86151455258e23e81610a3125861ce841892bf1b742c6861512ab47642d149538246130a4a5c6bb0bc5252619f8876925700044954945800224a23cfc6ab0f3d250e0188dec91af031446b494189ba238c364493d89ba1b22493c6ad267d248e0d880c6920b19ec36148e390c21f345e746758d761302339c6dd0b1e1aa442988b68aff15fc33986750c1a1ed4288457f8eae219c8fc857e91af08b40198dec91a7069406f81649197134c54448c98f9a15c245bc8590d8922be2f38593115d04e62f38138916320d44238654915f1ad42ec48ad89ae138466a48ab806a0b0c44cc4790d3d1fce23388390fe6121a40ad1f91029225630a8e80912715c48f886c88b770f6c2dd4883876247ba440c861232921fe26d84cf19d521de5c386c690cf1b746fb48438c361bc241fc6131bb120f626d84dd1a1d204642c86c28fff1a8c3ff480f89aa355a406c1d104ea08b2405c4db09ba133c6774801833a07023ffc6dd0c2a16346fb47cf9bc2186c6ea479f89ae2a223cdc535115d0eae02b83aa8f0f13ac747478383321e1a1bac6ab06e91d3e069895e8e7306544a147318c2a235a38ac27104351c4e0d18e948e2318744e3470b84c6203a382c44910151a2613288008a0301843ff41d383a61402324c6151ce50c4618886888c73184c45545ff8a7a317a177c0c905dd15e603f86e3010639dc8f38e75010239ac9b98e67101a39fc349868b0af1178637186e502d200c49318ded034e001a126c1a904990bee38182fa8b6b03f446a45918b1e18322c1c5b907e515fe34185108afb057428c869d065915e62dc85e3132515be0e482028abf1aac464918a8aa7188c723451384de0822280c2e1040d132e0e482068993196473186c889630ad419443e787120f9a222c2790c910fce469871087b306bc2b04381838a249a1b9c52506e50de61bc83810c3a186c69e438186f2374c3108d4686f3184c30b86151a7d0dde59b861f1afd0dd6269846509610dce2998531144d0d3e29f8498860b1abc3558dde85af1afc35e83ee8533342c31a8d10851b1af42c985d8849b0394289418b936e27041d989b88183072c0f2409d8b3600d2047c5c507e101963808063861e1b4a02cc707121100961378204802f18842d0400180ca018c000808f004a01642db809d002e0ff41fd906d20e63a6c060846105ae116a060c09d00b2023c0008025002e0ff403283fb20da3a6c03185b72389005e03280630b6e03a40338f371e5a0fe47988f3b0e723a6c79a8017049a062c7308f39094603047068960818301940318f370182008c26f894b12a614240dd81651e55062e03280630b6e470a00bc0170e0a128c0c5420b8a8a12720f5c17f014d03be087875324ae03ba0f4c52508ce) (ReplayFast.packedGroup 6 0xac436f8523081616d4906870f16862b443dfc6150b1a3b02387c6a30c461c3c6498bcd066a249a387c6230b1a3b043518b851721102e26b88f085631fc40ae802b155a0ac45aa8ca11eba36dc14387be876b0424165830b242e1fc40ae8f411f06051435183b51b6a32e45b58523066a1d5c8fc8743241a36721dad2170fe205741da85231b750ed62c692171f061fc40ae81450d46168c4af882123f20ed43a1920d192a0cd45a343b5993e0cd45a942b18c2a3c42157c1831f0200ac7c58f6d1ebe16d426e8d950d420abc5b68cbb17d63c4473642af89ba365430a893d0fe205142c684dd1b2a1a840b68f5d08ce3e3419a88bf11862b6c35686c710ea216440387f510a620e424481e9055e0ac420583b50e1e21927c6c4dd0c2a2e5c3568f769edb32343508f7b1b2a3d7c59e83350eba21647b686ad0d893e2e2da815d1f130ca40d088449f033e047c3d217005637727c0d2171b9e0ad40c18f809dab11dc2cc8ed49f03485c7c18f809f0b11dc7284f838c4618545b54f81a42e2dcc90b8f811bca3ccc29586a319820cd43aa87990c920ec468b4f81a42e361a4cdc99b0d913dee3118615166d3dde361899ba352266a7bac82313353dce3fe88569cc329fc2134e0f9c1e35c23dfce610f7d3d7e29585231acd3d661618f029ba7152474c4c358e021ae41818c3496c7374c30986190c2a2d8a795c52b16613c8607f84f709313a6631483d49ce71b748ec8e728483090473bc7971055358629585231ac126564ca8658817302e432c4e618fba266a5b4c7250cb118263aa858d0c111ac61498b688b7b163c358863503de16f25a6cc9b066a2d32725c407084d35961cc83ce9323136c73b498f931e26426a6d1f91041346e04d83ee99b31a8c4af4b85866a257a58fc0e9099a12224aec27d12b92a5e0ae87f0805700ac0ae82b50fe1265639087c0927b1a94295889091e31aac4784919850e1bc48d98797115b0cf43dc823c910311dc8d8483d851e0a2c54347f3867a1ee610a8a768b2f0a4c57b44c98f7a4d7a14ad2171b9d0a1615a818386164caa015c1831b6e0a540c192170056365448c8dcb1b063444142883d1a920eb40f487b911010a560c192171bc9060e0158183052a2d546d48619056a2ab467d84e116aa1b9446085971b710a560c192171b75060e90b802b1b2a246445681831e561c245b88285156e2d7c6808d711b9a0a2c26f84c8850b3cac3848b7106ce24640b683130fe60a5455282851b090cee23b869e852b119c48c8f2b0e121fcc291893c850b138429186a10d92132442c885f10c20a1414582950eba1c843e688c3117e0cec32a856908a6153c999493d89c20ad449e86c88fe72dc46728b191526345426e88c08307485c01588ad1232060c69d8d011ae2101c1d684df03d21fcc3dc814510c226544d0c6c717c1060e6d789191a36485c01588ad056a1b940c1859709c226847908aa5167a23046c249a189c22a5c59688c11a99060e6d782b50dca339458c8cd3152613744608d150e12189c37f87f1030605141658d5f05fe201c5c28ba891830a2c26448ad856a24646e78d1716e6361c4568ac70a463c8423384db1a9e3cac3848de7051619644608846927b2164460c7f5091203a499c45978e12189c37f87f103064ce2015c02b242e24f4795870d1cc23402015c9190056360c0159217127a365448c8d671e561c3448c85231b0e2cf46728c8d1aca186427083350bca3364779402ba42e24f40158f2b0e1a3984688402b8a56485c49e8f2b0e1a36540158dbb194233ec5aa84dd1aca186419a85e51c963bca015cf2b0056186446086690b2d00ae2958f2b056a078c01589a109ba2c7c730c6691acb00042cbc2b50c5a1fc40ac81e30056165c2d883bf23612c7e3528f610e3a398443a83a90d523b6c68549a18a5618b42a486e51982345c5b989a109b60cd42cb8e6107520a5c2d8493d923224f46b8893d1afa485c6e78b5f19520cd46b2493d9232346c90b8d951ee6246468d8d95127a36dc2338daf1a9234447af8e990a123d6249ec9191a36485c6ca893d163e34cc6dd8ca119f62d541d684e1066a335666a8ef2927b1a9448c8d1b242e36bc7ba8f2118fe353c596833512793dd63528d171ec224f27b9ce4f1b0e2cf46728c8d0d4213847368f6d8b6a2f127b2c303243d143e8fc850e9ec331c419a8b189ebf119c352841f075a136c24387f30f7236bc203875f19760cd45b64f5d99420cd45aa4f59875a136c90881e89eaf01440c64e1d86121b5a422c32d1c3a0ca23c5c78b10893d2e0e485de9e671b746f24f25875a47ba696c85f0f6616f2465c6ab1195346e6968d1a9e43119c2038e9989b60eb424384270f621fe2727ce4f0c4a185c59b4e4f9a3e186458d4d5f88ce467268dcd1b0a5a148c68c4d1b9a36149c6af4cd58cfa335249ecd2d1b2a36bc49e4da78b26393a49ec75d1aca216449e4d958dba3c926b2cd2d1a0236a46b284df1cc12c7e79986170c322c7a6becd7d0c2e18645904d7d9a6e18945ad4d659a760eb468045978b2e16547a5437786ee184c30c8b389ab735c42708ce49aa70a2c11e4bdf97be136c5d34ce78a5614946d34cd98d5235f2494c28706d924965dd84df174122b66f2861916e51e0e2dc8782901724a440588ad12491fce29287f292533364673892899ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12141db4073819a01ca806d12b0b7244822b4c52d0ad1398e73186c4a01714cc77950098c561c24151867082f30cdc0bc40f78a7a03da5e6c0a317993c862a38f208e2314b438841538a6e054a70dc5391c35401e35c919a9df30b04193471b80ba1c6a3bbc05d1df107d63bb872f00de000c0fa4e7f8d4639fa755c6a31d55400e293871ca003208c2d34fff852646ca792c5311e493fee0828ff6879b01541e64ff982420ae41654ff789ea0d3a5c3cb870d893fd6062864a9fe7021404584469fe3047c17c4f799eba3de25e1c33f06d9247e347869101cd03c67a2803501e2056423c891e8ba7174c34f48a7914e2f0a06fc1e101bd3fbe20b80069f8b06741af4f8b9f8a33024a2cee9000d247e08b80e686771afc19d491b83c63e2a2a1c1c91ccd03e61598e5081bf037c26685430c4e3fbc0848df509321a546ce80f9128a000448f84d712353fbe0dd8d5b01bd319e10b823c969b2d3426984df18cd054e2ac8e2e81bf037c22b862701be06e40a98d9d0dc63ba40038e5d25522d263028b490aa13fb61ed8da081bf24ac07c80de9fcf1b8436e8c5c87931b7c3708c4481f3150c08481471fce3f941e481dd1f1604fc07c4fe79fca127423991b09fcb0f04238849c9fc3189430c8c1a9133189430c8c7a81bf06e406f8cc11b0e373c56386a50a562dcc143833500563ccc6f28c610c3246cc19f85b517dd102e35d889882b7056c6b7852d1a41056e29585311a71037e0dc854302a6189c7f281e31256056c07e8147031a116c0a291bb088e0efc2d48f6d23623f8407b80e501be1c5c70791b9237e1a7c20586a70d86218443187cd0f8a15c4654935f16bd056e313815a9fcb150c7f28697052d3f967f080fd059604ec38b82969cdb39b46b885311a753eee0458fba9fc706bc1944fe1827e4caa7efc52b0ae13f6e05f82a482b73f6c0ad8595077e16c20adc08b1bda46c407bc0f702b606327edc4190b2a22d2474c47511d1150e2a4854308b53f5615a932a9fa7015c2d84fd1818a0a927e7c3351f930cbc57a4b49a4922d2411986008457072c1154fc3856a0b2a7ddc39700693ece068810e82a706e40a94f9383de2a4a7b0c277045937ce48e8ef290ab00cc017925f1be6001a0a9c08510aa054c5efc547021212742388ba188e6249649591b0914f24942708ba0910322047c9415383c2189c3cf815291033de44404783866a24a2337cf6b2206083485c415383c2054c0f1845701510f6608e8e671bf60b9613d820482a7356c172815303c2215476d8085009e19bc8d88f6d01ee056c23e83d9059519be45380011ec10b960f081dd04563f0c2a4804f02a6215476d80850c4e24ac8d88f6d1f7616c434c86930dfe19bc32f83f1086a0b921ecc12b01cd0b9607b82cb019e356c7d9835d07b24a7417282cd17be43648c0917b230645fc3c190729f6703dc495808502fe3ecc0cf80e69f770214027815312563db48d880f705963f0c2a484351f760a5a7c0cf8116e53f16630833f17dd3f0e02781e101513efe35088909f270acc474415383c2189c42a85950b62054c7c98549052e493c0f88fbba626001a7d9c0c7050216d42654fb18b6a0d727c9c01f01513e4629e847d02b63e3e20c851c97432e6c5d084dd174d3006198833518013e2e8d88f6d1f153e3635e8f5d0d3d3e2e07b82ca9ec308bc6728f611a22342c6808d170a561b7430c86a91de53e1e19f8c5c9ebf00ec0384a8f8c4a090a542c3951ed929ee53d8a85067e2a3a707cf5f1c1d3e066f2821718c121560f088549ef31afc44c4f6f81ee00d27b6c2b7057200d27aec2bd1eb9215602888548ce71a843394f5d857e00d27a0d10b1ef20834861440b956e2aa4563840b15593c4687c91650632427a781c52d0ae13b0630b8c769d2734ec2038da89cdb14ac2968d229bdf0cfc19788769b6b3dbc882820d217903e62a39191006a03e424c4d9d8a8637ba0d8c18d03620d7a6adcdb51b3a356a733c6bf244137f634e82f497bf37f427d4bc397be2f0a6dacd171b0e136c6e74d9d89be13746804cb9865e0c7a64fc0db01ba1a7a64ac1a30ac532460d08360979b15241b5435584e60aa21a9c35306a92e167338e9296d73bbc24f4b5396a6137c2698cea96a7337c26c8d56969b319426c8c80968f10cc37f4b43876239ca5a0c58d11a1229e00088a6965f0e541f74ad1837600aa54bc91d0d852a2635e85da927b1b746c1429587660a522ddc6350b75143e2878756924f39dc121479f80561c1c2a1890c852b0ec466841838a8e1262015c2950056370401582951bae0ad40c182b50f3e249c906829500562a5c6b04927924e48343cf4927924e0a5401586dd16ce18642da893d17ce1ab43508a8909ba35e254bc6e502ba11d41588f03065a1afc0eb493d99620cd45b3479f852a00ac54b879f0a4636b23cfca97124e1b7414a802b0fe2051449e8a9b0f3e366254dc61916cd257e26b8d548f3f1a843cf493d969a102c64883351681249e7c38295856a0a52478c5271a6d22fe35d869f013b166404e48759e0a00d2157c15d06510a561578dcb052a0abc2da87bf17c121961de849c9043015c1e788078066079214ac2af05291c3e30a91aa8bff14ac54d455b89ae137459742b182ba17fc2ad8844855f0abc08482cb06160ac21dac6151eed0ac61da87f1028a) (ReplayFast.packedGroup 6 0x46ec78541118ba23e74843803107e216cc8eb80e1022217248258f990ba717347d64111a1b23e5406784a10221174686c8f95019e00c42e8826f04e209b47cc8fa11f36475c1f884a10b6624841c0d25d07011746014818f0fdd0966137802f04b10d26166820683e743848eb41ad8eca06b49c4876125fa071416a870b03e60a1c1a445cf9bda106429d851884c7008c014818f018d09863ba8642822717442eb869e81c3098412b802f040609840708faf04d620ca070c26104ae00bc070822d1f36098c86f8fa081c300a412b802304c200c400d802f1c323d1407082050b9e174a070c0310626098412b80cf031e038423e80e508f23e546f68f971f4e193c2d985d51f4a044c2b28faa84c3008c7cc818f04c11d1e13484ab0b7224fa039c20d00e519063a38f990c8243547ce4747807a0e2422883f90b660f943ec87330e8e3e7406680708e8f09bc1be93951f5919061eb86331c3217743368f9f1d06093e12785f7a38a11821a6cea11f31099e9268380831f43440c790d2848b00f4919418f831e067c7ca418f8c823e6416a87470c823e6416a82671f5a063c0628759035a4934122820d1f3a0d349ca42458c823e6416a8fad031e03142fb8751019a3e6c7ce824527311c9e1978726a1cb075c11650d383423e82843c0cd21a11d1e0cf819d0e8e3e52419c2e31f411f4e1f38fa2801b00347cd83eb0b663a82320c0c511aa15ba1c9c5b31d3d0966166820280070e4c3e98003210d07e613f808f005a031a007c5b304ea3e6c1378f9d04fa3ebc02e825704b243743ba92c90c82190c32886031f5a3e9c2e68fa507d60e24005d0d308b900260cb805d05aa002496792ff25fa003c0fc40098012002c419498d8102071486a898ca1c7095c13782711f323e840e282d5127f07e492e893ea1c33ebc2288453089a3e947d58fa7096a3ea425a896123ce3bd42ac84610e7e356a86fd29d1f3d15d61fe85751f5143760408263259d43660958f9e84c3096c1308f9d1d6e3e6a86bc09b23ad394e1cc8e5285c70b8c7cf47478e8e3e5a780c0811e0104ee09d8f9ea1ab08348684db3885e36ca869c42f1f4543469548f0aa19b15ec2b14405880a3e52865c5b9071211441f54cb5994613746424c5989ba2d5a5f4ccb518b20cfc5f450c997ce32c419f8c54a18f2c34862cadb067e2bd2852cc8d19521374660411b8236050a467c0c9119d049619b852f02493fce19b90a48eef38cc3bb801107c53f1e19681a7064d395607181629c832f14617833f191930ee61d8bd1067e325a4f1cc71066e0cbc4f149b58d7248924c3c335066e26d245ac8b5079524d601983d090fb21f4452490b8c42185c4c34903810a021c72a448988ca134c24448f58c5a24d2475c6c723ee463243ec87d121e242c48188eb042e022c0428089010e024c7e38fb5080e052447a49698e0e390249ac54507863fca499c969126a148c49949698a4e14b44b450c389d6041477a50c18dc614dc37f50af8d221a6c2ec4e658c3e3992211c0850112108a7a8c0bf017a3d422a1c6b90a854296297810c86b702fc05e801906b53d4628283609e8f3d1c3018f508a0b02240438504822714040898738a13f18b42d843d58c560f5281cc6dd0c2e14d43ae49eb8d563c524f2d03913d614ac4f250398a5e14cc6124831806211ec41890390a2d4276641852f13f13c5677386489df714bc2958a3899333bec297852919310cae01a8161065523c678a88f11b493c4e7898a550a52369284dc6dd0c263bca84cc3390a5e1d7284bc3b30c9139de31182431cee1682849c0d10332043a847c51523a542369e1829a9173188421688b90b4d422e2aa9010a11310d422e50878e5201ba841c43d1025420697580969ce718547394b878d5a2e1a807c043201d144e70485130ce138ee1818e3aa0ff0cfc83dc6e1065e46ca839c4b50e6d319e1988c669c0b381440842ed8d3e178c0ea82ec83ef00740fb42ed84f60bb410150718dc23bca837c33506d941b60f082aaa0d715141e184969ef33de401a4b6996d2169a7f1c1a91fc5419623686bf24313b663718ed8a0c31aac2a691f2a0bf13d424f505d8e62137c773505b9cd214fc2738055092d25462358950a0b3151c24e5057811209e40634dfd8d1e37f22c1c4510b05414e13c822c8e4f463419f8726a0a3151424f504f8d4a14cc3ae4e639cc61962826c27f0c95412e10681f4812b00e404a504781aa043a822c0d502a1410e27e8164a0831784283503f894e138a81ec03900e1048607081209b7b006c6de503b855a0c7281cc1a902c53746040807f1f6936f601883ce83a3074413a82029ae736f46b984dd1ba140de1ce83eea06b06cc17fc2b305fe014c1654013801a004c1c950339af213d46e04e0984fa082244fc54d1c111c8e391889e9c633db401a80f30595150e1818e3087b30c04159854307b140c6371853d07a940be0848e06a05b0cf40f382f4a0570bfc90f502986661d72813c58d0f32168a812c2ad0a5e0ccc0bd833f0ece4be418e48b18dc64802448c6a10a6a0cdc44846079162181a810c0571f750f6618083d88c131a8c304501f8b7244f280ec22100550b3e0ce82cea03706740b150198342499a80ac199094a3eca809c44f13054046224838f07c51d3601d874c86f70dec37f42db83320b6a807c38907f2)) (q (ReplayFast.packedGroup 6 0x421c9548f0b0b66172c0fe80291f4e36cc7d1803d07120fec07687fa80533ebc7cd808125523c2c301838f01da2a441fd8fa3001a38640148f9e81db16cc228908725523c2c02d800d1c323e7c0148fa307f619041f28fa9259204bc96781971f2900a61628e52804b019c005908725523c2c02d818f1c324a7c7d38083004a3e94224838f1f5a01dc7cf8faf1d2e4a742b782e905c20bac12f85b30b863e847ca869f032e4b3c96483e507d614041fe83fb09423eac7d48fa30aea1b3c76e402580ce063c063802d1f5a17341f8400b9f3a3eb40aa8fad0cda002c03b8faf031e01a475b8f9b04ca009418a841f01da0454219843b1f4e3e8c22686030716103c13087e2801703b47d68e191f4a01dc3368faf02ce1174012800b0052107c22892a91e1609b47cd8115086610ec7d38fa30c060fec2078eed07c9002e1c7838900163e9a0d6c42f08b9059e7d681558cda386412782aa827716b41e541159c320dfc7cf40ed87263e642d98fad01da04547d785b91f4a385c3368315237a0aac012836a822b19741aa40ed9f5a19b41c98f990b663eb407688c71f5e16e47d291bd0bde385c18a80250c5a111a076c3931f320a74076411188362b02076c5b3031e01dc7d785b91f4a1fbc01683f081c3075410240cf9f2a065c202407988a23ea412f908707fa01e47cd8081019e3e6486a8582819f3ea41fe929d09963e841748f95094e065c3bb407984be421c03c8ea1019d01e61fe8583069901de03c8f9d1f5a01dc7cf40cfa1aa3e6203bc18f02763c2c03b820d1f3209f42e3891680ef03947d490870cb6033c03b8f9b0e5203847cc827d2741039632d82d880ef04ec785807707fe0ff47d180c31f49038693b8ee30ea216cc0958f9505aa08c47d040cf82763c2c32d818f011209e482b821900d200047ca8fa5027e3ea425380770aaa40447d384450b6636cc3e940c3872a023a03ccfad0cb63864139845d004a00a67cf939506fe18c4153402588ba150423040239f5204fc7cf402186be3e5a007c02d01163e9c7d68449011e3e92006c0c31f4a00947cb800d089e11247d58fa70a2a46e2006c0230052063c0638079001e3e640618fa521b23e540708021001a03947d785b900123e8413882771f3a3e6c86a8ee30ef61f6474890cb1f4e46d47d1400d80f2003c7cc800d1f56030c7d290d91f2a033c05790871f3a059c139826d022a3ebc7cd87590b72099a072c079001e3e6486c8f9501c2033c13f82791f423e6c0cb82d51d19008603c800f1f3200347d580251f2e43647ca80e1019e14547d3808301ca03b47d7827f1f42065c01040ed81ca00947cb800d1f5614547d384fd00f2003c7cc80c31f4a43647ca80e10b7200242098fa10c0609dc7cd40e580f200347d590d91f2a033c05790871f3a059c139826d022a3ebc7cd87531dd6039203cc0c31f4a43647ca84a71f52128400687131f55003e007800d1f5609d47cd827d1f5e0204070826f1f3a421c86c8f9500ba09ec7d081970e9201e407280cf031e071c71940e5804a3e5c0618fa509fa14543828fa6801f00347d5802300521e22006c0e51f32003413d8262801b3e840618fa5019e43647ca800f05b61d6c3ec929b01ca3e640cc84ab00ba038407692ff21ba0032076d0871f3a09bc131400f81ca3e6412c8f9d210e0b3486c8f950332030c7d284ab005e081c007820281cb03947ce80c31f4a03b47d785b904c6030c7d290d91f2a033c13682711f363e8416a838105b503b607280ed1f39039607290d0802716e486a801281cb421c86c8f950332030c7d284ab004a3e5c0708031005e083400985b91f5e039404080831f363e9c13c822d02c237b2072d0d91f2a03840cc80c31f4a12ac0678e3280271f5c00983ea804b03940128f9c81cb03947d780ed804600a40c7850a804b098c84380e51f5e00947cc90d9028a247c7ca819101863e9407080cf031e09fc13c8fa11f360b5418c81ad0222055422784fd1f5615942b08479261d03960128f9921b23e540c880c31f4a03842dc845104c603b47ce90872552039478582d50baa3e82076c26301863e940128f990b7243647ca8191019e063c13682711f363e840e290e306320b543a384a1094e1a247d58fa90ee649d4076815481cb030c0f98fa4804b00bc07281f5210e00947ce41f581ca07d40178349022107d60618fa5004600a40c784511d623eba072c02f01ca09ec171820281cb43640a2891f005e3eb407290871f3a1d141379395057e0df417b40e58b663e847d685c701ca030c7d28faf03e71144088d0d91f2a01fc0c880cf01c21c6a072c0c31f4a3ebc22890d91f2a064403f805d01c2033c018818f059a09647ce908703a24de43a48f9b24ea1f6418c815509fa37b47d3838f0e720fac0e38faa818743647ca80311c32030c0c88f9701c603942e08fac818743647ca81110ba63e647cf82d51f424aa478581f30ba216cc16680e1031e17540fa80c31f3907d686c8f9525523c2c2e885b301c2033c0189087041a07d42e485d68bab09c413b8f9d1f36421c1068f008ba7174c2e841f383e6190c7d041f38ba2044486c8f9500620b547cc85d503e5190e2e88031004600a40c780c704fe07ca2ebc10f0942475a0b3d0d91f2a008c014818f02cd174601883f082cf059c7d088fb05aa3e62088c01b0222) (ReplayFast.packedGroup 6 0x190e1ca839f093919064b389390e9d18fe02987ba8c1306448234095846602522ebd1e9073a475c0a9845a8bab066c70545d38d1a1a6c3498d1a8ba314b41d984dd1c09172e08280ce8ad313842b488171032208c42d890511a102c631580b08b8f13dc90d45838d660f6c2c581ef0b7d15de3188e6a8aeb1d5c97c903a8acb1ad44578e110abf09f42b745578d4a315a090c12110d612622aac4f52415142e2988e448a0318c448644c7855a244a248c3371ffd11161e18eda887707bc86744298dc611bc74d865282ab1c240aa44278c3e354a20dcddf1bce18d46f24413860238c4208c101243d090e19c80930a6a469412144058d461a9466d43f3901a36d21f2c6252131038617b82f904f603821c9c701069907460e88a77065a09ec0d383628703052481d437f856622021bec6e1055a214a1aac309069b13c475a434989ae3dda010c0210bb50c5668b8d0109ae33c2175c61516850ba62e38e0885c70b8c4d9832f13610b8e19a833113c106a619c8337160101a60348a8482c7058c0b481a90a2d0b8602a884e85b71b8481440b38fa21cac1f180b300e10b6619f8c70854f034c3a642818896397a05ec0bd0381099e38e867f0b41099615980f910e9098e31086171bad05d606c819d02c9013602680a6821b04340ba84f709d636820bac10d0a8a05d427b8d4e82eb05d408685390a7e1484266826309ee3cec6dd426389ee373a0bac10d09ee3792086c10d0a7236dc29f8dcb0a42133427590611b3d0436132810d0a7e14e42a28e931b2a05d42908d33099a13ac8308d2a82eb14fc29c85451d261a8429084cd0c2e101c2758d8d0d563fcc6508ef30666481c622410d8a7e09940868d010a72099408684cd19f613ac2af8cf0821b14e46ca8545021a05d430a8daf03c2350a0bac53f0a8a34ec2488521099a05d46a1858d1dfa13343568bb71f7e0cdc8158c7e82eb151429c8d330d4214840ba875f1de61f2c33e86ad0d5635142888bb71a56164c0a48907183d05d62a2833903c22cb2086c6a10a7236542488521099a185c133817504c636b40868539067207845aa42678c2e099a131c61704c5099e29f852104ce109c21483af012637040f08b5e84cf1a843f587b110b61d5419b8ca9205626820bac5391b2a148426686170d42099c21481750cfa09d636188c910c105d630b810d02ea15c440a919c84cf1ec440d857084cb297c29f8545146214e4528840714b214842668d4709d62922131c3af0b1a2314468426188fa11ec8d8425b9dce169a12cc4dd1de5093e017801b03c9091649385a284631b841998ef2843f18a4383919e8437185430442058766005a0fec3c5041507d633f91aa83e70acc1808df0823b36a4024c9730d5236c43568bd70d5636344b786a7023a13bc0ea81ff009211dc1f684c680930c040eb80530092050a0ebc03501e623520eac2b30602399a0e9d12921ce0c6484841c78566164c44041c58a66284a0cbc4351dd1063e37c838482cf1a3c34e82f682ab0a8c1c2414b8c5618c422e41158c36162c32a87250b41019e2938617080e39844a8400b80ce002a076c46d20d5033e2758df4814b0ce4312898480e7134c03940798d1e042482c80778752169a039c465076614c4243405b9bd63f8c2b1403d866a39fa014c03523220ef482c402599ce33fc6b740238df61be4052844680431a6c34682f4802709fc10d400f886a02aa006c577211d002e0e48e528013135c26e8c80800701dc0098fa525523c2c00580251f320834843800d0b6646f47d1803d0006209c3f0400380263e9400685b307e20e1c0048fa71f5e063c0348003004639647cd86031f5a003c70c8841081d00360048fa71f5e004c7d2818f00d2000c0118e591f36180c0128f99038a003c005825b25523c2c106800d1dc61dcc3bd92d91dd61e1410f863f0626194422e841f082213f40a58020800700247d380830006002c0128f9904b6421c0048fa701064aa4785805b001e004c7d2820d0b6646f41228fa28007003c00580251f32096c9548f0b041a421c02d800280473e840c7819703363e547d584bf219900260098fa51c2e16cc012818f00263e94034929f00160a0c01182811f420e74045800f1f32096c843800d1c321cdc8ee84a100123e5425e81d7006a00dc0118fa100263e9439b800f0016421c0128f9904b612840048f95097e3eac0cd92a91e16083402d88a12465008e0098fa5073a003c03492a91e16002c0128f99041a421c0c78e591f36475c70b85b31b663b8c4c68fa324ee00f4394807307fe3ea425d90731f2a06647d5400f80263e9400780231f5e113470b8fa68047004c7d2800f1f5e11347d390e10e6d003e0118fab001600947cc825b210e4aa4785820d21b2033c7d080131f4a01a4007886e8047002c0128f9904b6421c9548f0b041a43640678fa100263e94034818f08a6112c7d791df1f4d004e01180b721b2004a011d2a91e16002c0128f99041a096c014908707e60ff401140298b7200a2009c013005301dc7d74013a5523c2c00580251f323e5412d820d210e063c2c1845100260ff425084ab1f523a547d540259f5a38640128fa50b9a155c1f883a109960cec0e98f9e804b4aa47858029004a09f47d7800b1f3e04fc03c4029804a09f47d7845104ea3e6c040827b1f42095c05f80670016))) (q (q (ReplayFast.packedGroup 6 0x18a445840178a620ecc1f9867b0cfa0b7400b450b8a1620424c6c0a3179a06342018f2692bb188c30a8b12838b14940e2493f8f3633cc6358b111746149419f8e64910f221c77b4939a43a2c7c7b2459f86fa167c0f448ed8c36409a3f2c2170fc90c7635688fa86370cbc42c88630f4e1f1418e831b06da052410a82831136285a45cc553050e221e4c6882a8e17119438547e186620cbc57b47d78c3a1884682479b8dba3442130c92b04c10a5667182951a0d1d662758e068e47077c2be4655820a381a2bec92b0afa37ac11183a2820f24ac0838f6e83ff07fc54445bb8b1e16ea2abc4650aad190e29b82368bbf18a461845d18a72380a2b6c707046d15a636f9002893724e4834448f815e01c21f9c6210ba10d162698723031f14cc0c74311865e205a176c33f06dd0abe15a82ae85a304241a2905885731ad436a429d8b1634b213cc6151ee908a63098654831f134c763416b9272419a0b4c1051111043602a8f5680030004247920305721a7451181050616043424e8057006a3f9410e410d821a0fca000c48f24061a4418882b90d3a288c082830b240a077c0f080350eea063c321854702d205542fa800082d31d644be80271d7100061859205020a480c15c848f1446077c01a818f0c86151c29c8169000208a40b5418f8616480c34e86970d221a6c188848f020a0784176818f20120ae451181df006a1dd47fb8458831f063c082830b243e480c34e86970d221a6c188848f03c20bb49028279036a0d9213cc49b02aa191a0c7d2030d3a041415c848f1446077c01a877506160a7413f827905a2063c12a893f0372204a24dc69b0d221a5c34e85df12ba42ba176c5f50be2055400982ec891f0414185921f240a15b21f9c10524061a7424c85451fee116a1f2c05704390b4613988ca845308a40e9402784ee1f82000c1bf24061a740828027093a14e4290849b09d61334105905914e60c2c902921f0ada1a4418882b914460b440f181e1015a00041f983e513d230545738339012618947168fbe87cb1a8436f848f16fa304c4f38ae50d8e0f9442c448f8d561b0c42c88050d361a743eb918b07ae100c1d343f3983a27c461c8c4315e6153404983e91fb10b46901869d020a009c24e85390a42126c27584cd041629cc34883110616487c90282d118a6303460e8c3918860ebc0338c5a85a30b441f98c3f20c230ca1f9c3f316fa304c3568a2e87e71aac8308a2f18290b4660190611809009e539830b240a041490f856d24061a4418882b90d361a5c34e8a230752015c03482d103c200040138775091e314c5418c1d0a5a22e4046845924460a8c0aa862b04aa004c1f982ed0be1123e1859205020a487c16881e10752123c5bb8c070d5a39ec604448f94e60c2c90281051446487c901869d0d220ae42b6805705a200043ba81e100d20ea4270848f0d5a1b0c43087cd0ad23c0c60c456984b639ec3108c1a891f13845bc8b830c42096c2b486ab0a963bfc5be42d1820a015c539830b240a487c2b692030572288c168848f000300d400088ec891f04141d492030d220c4415c869d061648143ba8397078230640dc8aeb180e314c4f6888709c21a84049879b0dbe38e461f848f02c523b6476803485a3288c02b82d094e70c2c9028c4e945f0ebc310825a94470adc90149e18b1616922e3c6b90b8d195e2de878b0cad26c62a3849e8cab18d432a49a1a2ce458430190ec8ab7156c59f84d31665011e02391ba9323180c880498d8f2e1eea4c2d295000d25be1438cbe92cf0a1c1498b6e92b71a8c3528d768d671aac35949518a7e127a49fd19109390cee19d8f78927324e425584a522b124e68ad84a722c5249e0308451259524862188b46923f0acc9d743bb890a010c1dd43498d560d2207cc08b01f2104a1d1c47d08f600d207cc3a301f1245e5118a2f144a0dcc392491389a613745534907958629cc1478a8c8b4b1e642d244438886204a482c6e118c123ee350933e91d3058423e80e691a312943044323834e0c8c72a48cb802605aa464c54d19e1231e29a8531141d231623a84c49183453c80f90bc8f3b00fc065823301a605bc3ce48819f86487c1ae417982f214bc6f44245866a188c143824490eb128c252906290df35348ce486b814618c479b486590ca35043128b6490cb188c3108b2a90a73e0c5b286191ba921062c588d09067435c2f147618d46186c16d44978d4639ca067c46d019e13ac3b080f5072a125a418c33f170d20a602b85ad10a12076064881c904f11b471f481b8a5e0b9a40ccde7158e0a4c6604817867e40ea40aca410ff714bc6b847efa13a14cc29589fe8fd7304426e8c16816b00fc06580b48fc7186c3098dd68fc31a4434b869d21c9058e0b1851c8faf1aac235854d0d863dcc25746b38d5a2f42081c6b317dd019e2a6806681eb03d408180348a171884285410d8a8e04323e9c41510611eee30c8c668f13149c4a847858a5e256a3bdc63111611dde12492088eeb15144324773a4e62d223b2c0c920791d8627590648eb309c480c47518946404a3a7c539171105d60be81748e9301f46e8474788da416a0d2c1a524791ce634586930c8e177c37191e7209a001a392c6a5119515fe36f857e8e3714ac4c8470b8c2a20a2382c61f11811a2637188e88cbb14b45f646538ace3caa15ec2bd1e09) (ReplayFast.packedGroup 6 0x2f96299853114552b5e19b83351395175622985d494e729cc56a861515ad29ce30c862317c9232e7a58a7289cf232c2734c5393a614b44ed4c439e3e295259acf7b166a18646ba4c3f987e2eac29a89d4987f14cc29889d28faf3bec3eb8d68987b32cc30c8b04987314fc2e54c338a8e04247f28ba109312c4e0b18e06961f30cc5878617162530ce30c862519992c46510853519a525764ae8b110c32340a5d7c5350a522eba610ca4d0a4e28aa60fc5291a5d2c8e591852d16ad3076623852d18312ff65fe832f066a2bc25fecb0906622ff260bcff506c930560158dc7194e2f745ae8bed18951a063408cd4962b3054686861916293056309861f16251a06340848698270ce419b8a66982314cc2958a58981714cc69f4a758c3229d24d3c3330662269a603c4d909be3552601c32f066a2baa5b3ccb11bae2d9c62a8bed842e23aa5d3cc8509be31aa5a5c02b14a50a860da82a096631b8436e8aee8ca7194c598852516952e961df909e97471b8436e8bfa96870e8c28b4ab38dba378a550ca83168524fe559852b1541244e489893e968703d47fb406b80d6001a57fc4dd09a6349a4fecaff067227f2581c11906b20bca56ecc2109ae30922edc6bd0c8a08042ed40098012323c2698c82953335f426e8e4e946b25f412a4a238a9a3712009d0090026055250ec2f910960bda509c4eb01d9283e19a8337138127a6372821e904f2c0c1988bf885c70b8c413833306722b724f1c033003e07924c6c5351a39058e237853902c6036428e495f8a4e28d2035c06b0ee525264af8d68927f2a6426b8a9c86530aec0af8359065123b619a8ae8918f15142388a8301ea0f1424f48bf99d2134c66d4827866e0b8a3a3c5250a5630f2273c6fd0df619c2139c74709ce0f3c41342438c4a090a138c0e911a9008635e827104e60082438c3a304c9205e36e8dd68faf3bec2998a528ec30cdc827472388ee22fa2cfcc0317da284a18ac9e9118e330a157cd091a2a288c42f88ed1a2108c61d985a6835f057415a82af0e4606bc422415382a6345a0dec1df0069054e5d48153062a06f460780011442342435687090d42339429981bf1ab61b0c11888590c2218843fa8cd3116233ec233859e862b06f40a982d91752278c350879b1a12288463887611a020c5440d476194421ab43cd845719a6188429a88fa862b185468841bd862a00040de8ba90d5a33946ad8d01098f14ac13a41bd837a0c565d484c7181e31c40dd8def241a0c52263cba902a6303c6848ce518e20cbc2638d5b1291131e383832f0f36344430a831d0a4a14c467d8cd3055b1b8c43841539a2e054c00082d917520ab45c38c70890306ec202c70d235d043608680a316850ab60a98c0f065e000463841539a2e101426382ad0902303c6ad81bf02a512063cd8d09175234546728a210d5a186c80544058372101460784c7055a054e5d48ce518e2356c2698a2319e221640a987a7102d101660784c7080a342468a861b0f362ea467286ad0d863bcc42c84811a21131e3b084c7181a0cbc0dc8c6e898f303c19784c718e206f46ad44c79a122ea435683818d8621644118ef71a210ab668b84c7055a0e040df8d5a87032ea4356840507023422263c4c70ec3303c1998a20898f06e415643818f3634546728cfb0d86186c2929334863715244c642ad98260b644f184c7038a278c16c84050f36288c42c87d70f4e1d74156861b0636302c67b8381143907160e28c11141d0c6e5d28b7713a22e243b042ad85b2101466d8d0518d6301c5d18cf3127e0ab418d44c7880a1e6c6718d071a262e9c6068cf9143e071430d84c69827304c0dd8d5a98270b641ae85f522ca04fc8944a238d8a1ab45d447d790b62164202879b0fae1d745118cd70ad2330a508ca11141d3046299852919ad0b663da8b8b0f6a0b645f847b5981e0cfc5d447898f6a1e22604c09b0b8130161808bd09007200c2884c038a5214d46634bed8a4e28325e8c105243d039e07381fd00692e264e88529173d285650a85350a5e332250aca150a5a283224ec49d16fb11cc2388b6583be2d260ed8034945f0b2c0ef81db0d3a1dd456147d78fae28bc6654b4789ea07025a1c5471c0e126423981b0821b151c7038499093e11cc2388fc5021900a62a380a3031a05640a381df03b600a246fc10913620d3c02b88de965b04247e1410d821a0f3a56fc52320c1205e0a288168fc31f845f8833515bd0b1616283e490671a6434e88329423287c2698a109257154c143882b0f0246121d1c92b07450cee495833a81f324ac07c48cb9256232a000c92b0001033e49580ce8c7f24ac31f40f5925603d2009c92b0025104e4958412838f24ac0e341d79256075a04ec92b013922fe49588be84cb24ac13241f9925607e258fc92b1ca52b9e4959020805324ac0144ae592563e32195c92b065522ae49588aa859f24ac1674ac3925638c2078c92b01e1248e4958922954f24ac7dd491b9256246a1bfc92b06fd0d4e4958352952324ac7b64a8d92563d72544c92b1e89233649588cc950b24ac72c471592561c52150c92b0541031e49580c6806b24ac01a4a8392564642539c92b232d28be310861b199d27d64c389f506722bda280c50115a1288e2928531198d1eee14387ba93d314cc2988a0c9023085c21344818b1a3c54240837c85bb)) (q (ReplayFast.packedGroup 6 0x2b5c47d8619161226cc57d8af7068a0b4c1d48edb18792ce60f0883c93fb31946438d2b150d22960828c8f114a078440286dd0d4227ec4fe8b38991f326476183c30ba122960f0861915f222945d0c3c30eea2e8410549fd83c20b8c0d48505056a1fc40a2874313fa14e40b08c859fca2492503c105191e31a46428a06991f32642e883a91cf6328a503c6dd140e2ce2642cc1518671bb44cd4a078c2a32c2501c6dd186525e636e875d207225e24d5c9ab140e16f450140098376002263ac95b12492f6e6478c84907b1ab4362885904f232c2004cca918ea2f6c4a080090d5a1b0c42f87210d82037c64586130cb220f40f08afa996732cc5804c8f98e62d046324c7597b600246984bdb98d22f6c69880ff1a5a151c7f286dd0d5a1b046478ef318ea17e463f4c8f81be323a69dc46f1f1d2f6e5ed8ca89a632f0c6584d2d87862f7a5edc6ad0d8621843e686ef0ae12f0e35683b4957f125c5f34a8b8056309207dc8f520d60f0c07d9050910b22144924a7d8c2e0c7202cc6e30a6e0162538ca7d166d1ac65388f870f061ac41b64a7194e22afc540828f178529f63c1833f1851299e5ed8d7487cb0b441f2497b8c32266a445c97b12d6222a48dca8b150e299c53e833104b10b461688ea50782246a695c58f03de0f6c2df4d238c561bfc1ae90c91d91347610690fa87cb04241f282d09a3714bc7df4d1980621c8a689cd1f0a5a35aa593cb5b1e062c9a584c6190c262c2257cc6190c2e2be265fc02b197e2d7a647c6130c2e31f25facbf5042e2bea61fc82711f530de197833515c12fce57c833117e51a063128531075a1a02169c4650d5a0b4a5fdc6dd187e1d74566c6190c2e2b324f9c52d063926e619b8335137119ce5fd89f285a7163c33983db0b7e0b4c1ba49cd866e0cbc4e649af866e0cd44d749fb95fa27ec6478c338c324262592cb45092630da576c9f5142a2c3c59c49f79fc22bba4f3c9f713d20b8a33ccb2513d22bb2137ca2513d2279a07ac69d01e90086137802080530424014401789ba005a280c5490a01040e3558102812b032404a41f58cf207d256fc4d715bd2f7e7528bde974b3a9461941ff8b3607fa3e9c53b0fa5256e2ca8ba486431a844ad40278642009a3bac4710ee92506295894093d714ac47142678d46099a455c6e51155224e3778892814b14d405242598a560962303c6130c0d15962f3856484371b7410d41f58dce07d2195cf4f06551c6e26c89ea8d5f185438d45bb8d5e16ea5e4cbad0a5a2f22571c7071e1d2b2e5658339066227ba565caef066627124ffc9ff15f60cc45fa49ff866a0cbc57149cf939e0ce456541a9835227fa5fdcafd067227ea5bacb750666273a4fcc70b160e0cc45fd470b866a0cbc577418b93ee062c7a1850b15f60ce44fc418b8b3a1bbc19a83371376062c38589b893ef26dc4fb833915f126de19a8337136d2b5e56b8a0b1a1b0ce45864d079a0e2c1c19c8a049a0f0cd419b89c49a0b30a41978c8890671a3c4194d03866e0cbc4f74cff9462142c5204c1594ba0cdc65841638832058a2eed0530bb92f760ef8d6496733bcc18e9188947b28f45ee8d9316712f760158a3c97832f742958bc0967330542958c8b178235fc59c8bed1855336e66d8cf109a6339267bca5d0a5236b2679cd6b0a5e28ea673c53314b9336e26c84df1ab90b261648ef10b4d335e6e5852b1b0533366bc852b1b812d2e51985291aa1295e0158a570a4614bc5264a5794ae2d2a651ca010a5e328a640c9dd0a522f52621cbbd0a562f62532ce7514c90ade4d7852f15a507f65d9852d17b103d615b80f503fa2a42611c653184639d410b87469847299410b8bf99846148c6124bcb9ac235a2532cf1d1ad5293e6c1904f14bd27ce640904f13f526a63d38c21209e27ca119c233119d269e4d38a4f0a4e28b24d3c5290a6a34c246dcf1f188614d469b47dd8d6623ea2d0c6a10e3a23ec3ee867b0d561ab42d08bca90f721ec29788da8afb269c4d4833914c915ae19a8b3c86370ea418d409f8a7a37fc04f856b0a9615f24f6cccd13da0cdc5fc4cd58e8636b25fec02b17f9209e0158826999f31e419b8a2a94a7294c19b8ca2999b0cbc1998a00999727b42978c4695ff14c457f4c219b0630bc6468493167903ee07d847112491ee619e87b9047d307e59c849318552f966108535183d2eee6658be51775332e26e84d71771245e1b989170a6a14a468c495f92be28ec2988a2c92bf14cc29a8d1e922f1ba4377837312be245a663cbd90a5e277252bc5291b4528f652b8a3d0a5e35b252bc52b0a66295a601ca771f8e0d8a0abc4b114ee055c80e80c697c71aa45f14be589a62f225edc6211a3d057e0af8bdb0a361a747f14bdb82be147254ac62b1469271e4d680931529209e6018826931b2f944c64949938e25224c6c98d1471270e58289c3066a280a582c33706722c125dfcbdb09ba2efa661c1611eb123a616188e8997f124c6274b6796ce2f9a191c4751c5e145c1c189610985069e19181a71c560b2a659c33117ed31fe7c8892498d731ac5d88531177531ae296852b1755319e654852b1919316e5f084dd1789041e0838a91059530066008fc916192b2662d8335065e2b2262dcb7506622b2a629cc530a5e14d45d84c5798ae29042988a3098af14cc29a8d229817302c5dd852f13a9) (q (ReplayFast.packedGroup 6 0x18543098dda86b71ab436288590dba0d6a1dcc5410e0e087c4f487bf21920d746918ee10282140a11ec345042201e435680090d8a216436e823d06f20d6e47d8279182908f635686c510b21e9c36e805906b60ee43df89ed063a185c4bb823d1a5e052418843b980b21ab436288590fea0ee40a284b1067a15ac19b88768ad70ed45158a451e4a285a1dcc6ad0d8a216440286dd0d420ee419b90390ec20f7e30a8d4287730ed45158d5f14990d6e35686dd1d1e23ec19b83b514710d160dd821085231ab43628859100a1b74148883916a239bc5aa42918d5a0ddc2b588fa847b185430b8c18842301e411e821118220d6c0f086ad0d8a21643508b3d1482280c6b84211801201e41a2823d06b6078435686dd15ae23ec30c8b3d0522084413a8f2e85231ab436288610f9a15c459f42118d5a1b7447d86190b3a107c36288570ffa217c3d9877f10b21fd476383a91db609d45358b590b1e07bc16991850b7e084414883df07710d6e356835b076a1f5a1bec33714810d6e35683b51b8209d63568274847b0d1403c86ad00121b1442c878f0d820d6c015887d0c5a0df406f8a3d047a1b8c202423d8dd61bbc3298c23051e08f21bec87d001201e41a2835b00561ab436288590f4e1b7436086a110f223ec84d861901be0ddc578837d164921f60048079068a0d6c0158bc316cd0d6e07e86ad0d8a21843e68859100a1fd41da8def06b607846138941188d0d6e70081e106b62f2c6b085251b450d6e2b88d691b1e368c232831b1d8d0d160048079068a0d6c0f0897f0d5a1b1442c87f50dba21f46d788fa90fb0cdc19a89b9136e26ec7928aec86b701e400486dd06b600ac43e85fb11d739b418e45fb8d5a1b1442c86a10c32185c7278b1d15c20df623288eb0bf60df243ec35b001221e619a832f00562bd21adc1e1068b01e400486dd0d5a0d6c4c7834512fe062e43c818b11f50d164c786dd0d5a00ac5e18345187d0d6e1ad8079001221f44bf86dd11e607dc18e48f3866e297243ec07906b625fc35680090dba185447d833719fd0d6e004887d06b62f0c6f786dd183a29f460c487d86b6002419786ad076a31521adc0790d5a1b1442c88050a0a0ad40ef81db076a016c15a835b028a3e221adc35b0785016e1d1805a878735a469a8d5f1b450d6e66a8d9880f30024356810500f213d429f849f075239ec1ad88f3020a0d6c29f84f5093e0f0c35683a91cf63fdc34a86dd043e2d8c0dd8a0f10fa23ea479c1050a7e13d424f83c507863fdc23891a323ca076c5508087011214144798f511e210d6e35681050a7e13d424f83a91cf63fdc23984710dba237c0f0853f093e24942d68087011214141ad8f1111fd237e0828ff70d3a1a54347853f09ea127c0b4810d17ca2f7443cc98f141e23ea086c4f511bd01e60828079021a23d45d045f98bf224ca086c0090d5a1b1442c880500f2043414181e110c21f3436e8ea9091723ec2b88d7c850704140f08337066a0b8c43c89bb137e0ad43f881451c9a1d0c4de853911d23212086c2d1027e2e9205ec0bd01cf18646f78aea817b1b7418e8283199501e6004807914662f0c05e8a9b001201e4519810d178602f436e831d0506039c66542838dba1a845f6833f16ae206c4e040e7863a1ab436288630f8a295c74d80c114ba29dc68d833d16ae24a455740bd820a15143ba80e720a212641e2847303b602f401a40e7821a2f0c35686c508c204143ba854510c61f1442c87a7150e43241b682830846127407a8a2f091604bc0ed80e715ef05141888c54950f04143ba854508fe141490282b503be127409781db0916039c01a814502c2366442c880519aa40ca519c0790012043435686dd17863ab447d81f78c2e350a086c3371866297203cc6ad076a01e4014802b16cd00a675281050eea03d49958029027e043203cc6ad00120ed42a38ea5020a01e457b849d146607dc5434af78dba263c0158345063928ce519800880f31ab41da85471d4a0414413849d03ee01e4543d20b1497077c5414a339bde28ca03cc6ad00120414362885910461b04376832f00f228cc4138ad1168230da519c5471d4a0414356849d075239ec62a813f165901e62a38ea502a61b9401582b5093a2f7403c8d0894231b0451984d9142127f636e8c57063927ee35686c510b6216436e86a10c2e40e42b4831d0a5a292a4e1c9c309c2136469349c3998a135c66449b39ab2136467049ab9ed23dc43018f5292f3185c44849698a622c8245fcc07117d222615784d9148a14a46c4487d911233da41ec4f511120d3c5f28695043d1fa63f48d8f09c233a23f4c4d91a110d1660e8bed1645063e1d485d080131ab40048345107a063c43e86dd0d8a21640f08b0914163234686904e8b7b26ac58486dd0ce6413c3f48c130b7a2c1243ec4f502d214fc08281e1069e3f9424f8473078621f449246739916321c2de8a86831f1ab44b4883d169a1b0c42c80090ce63b6c1d48c8d192e1fd40c78a0a8ce71ab45a686c310b21b7450581e112f22bf430c867292f31ab436188570ffa217c3d986dd13fa14cc4bc8ef313ea0b4c4e149798c3230f41698af692d320f4313834509ea2296082834f0d2a25a20b8c8050a6631e44bc81711abd21f6282887c868b31a400486dd0d5a1a84361885910be215c3d987fd107a22943f78b3913f6) (ReplayFast.packedGroup 6 0x18e43399097195507de0dd80e683d3322c657909718f906a64b0867482e3039c61c800881cf002436e81e903ee039c0b881a9153225fc18e41a9835213846be831d0a42172a0d4c5cb0a422c3c18e417182e20cdc19a89bf09c2261a0b8c1a909c227d2073c1f703d20024356802b241a09bc07386c510b21e9c0b8829104720a0c59042919666124c54541718d5a1b1442c87a709ba05c458d828389261faa073c1f7005607a4004920d04de1ab4073426f93fe137411bccb3065e23b20fbc1e900121b7411b81f704de25fc18e86150c2e0a0c0f08d34850713740f08e8e84df133408281e10b961d646fc852113f60ea424b8d4283ef08dc0f480090d5a07dc19b86c510b2208c1378283146e28a484b81e114a50a0e19b84dd0f7e078451c426f899a04140f08df9075239ec60a41f78d5a07dc26681051bf20ea40f08e7b196108de00481e9241a08dc0f086ad0d8a2164411826f0506062c11c8d3485073bdc6b4426f89ba0a0a11bc1e1046e0cbc37686ad0d8a216441a8805104607a400486c104de0a441588ef71a690ac6906909712ea311c37282b503be08f46d183c303b6101c0a280f1065a00c439182150b2235ca148d20d112a35a2137c1e909ba1ab4004920d112a35e211bc1e9001248340fbc1e10f7e32d20b8c6dd0c2e27ca073c6dd0d8a039c42c84dd1d8205c20f4c0090dba1ab40f481f715ae08dc4bf8daf1de508de36388610f9a1b7435685cb0a42122a0fbc1e9046e002436e802b241a09bc475823703d200ac004920d04de07dc36e861704720c742968b3317da3092137c32f066a224c57441f78c3237bc57041e983c207a400486dd0d5a09bc148897f1de618540fb4291820a2f0c3ac89fb1a8509be0f48237066e2f0c52e41e983c2002490681e904de1ab41da8d4285071b7474788ea84df1b74356861704720c7429683b51ad107a600482370d5a0ed40f4423d856a0ac20f4c32f0dde08f46a1816d0d8e216440287f5032a03f41378dac832b119c44e81e91abe101c286804301a60654439426f920606bc62a423da41a35e211cc6dd0c2e14c418e42378dba1ab411b8af904723b0c56b8ef2847308dc57c80090dba1ab490686c310b208e4779817118e614b464142398d5a08dc0158009241a2be469886c310b21f6c36086ef13fe2fcc06f8bfd0fc2131c1d68b01085a08e4731423783c234c20b8c6a10eba09642988c7681cf1b746418c730c2e14b447d40798fea05c444e400980f21334073800901f6336a0c5c6dd0c2a39ec24188fa8013002403c80e719b6062c26686dd0d5a04141a790510d2a0ea473d82370376283c11e831d043e2d8a11ec4cd1c0e20f44444237899a0d3c239869d0d2a1a3c828821f055e076c58f84d912ad062e26686ad0d8a218c3e2818b03c203ec2ad935f1225062e356818b112a25220c5c4cd0d5a04148288eef0fd1039e03c800901ce062c11b81bb047a09bc30c86171c9e134c58e426f801201e407382370376062c11e89fd066e0cd44dc84d3137508f626681051c0e0d3c238847304de08f430c8617161e136458e426f866e0cd44c384d9137508f635686c510b21b74350831d0b3e136444290390a52349211bc0e700f21ab400486c510b21e9c36e82370ab62a6419a8493063a2bfc4bf802b15b908de0c58079099a1ab400486c510b220140828e07174a0a0c4fd89c28317039c03c84cd0d5a002436288590dba263c11b823d037609bc0c587bf131909be41186dd0ec20a4211ec6dd020a237c29f8b6a846f263c11b40e783c201e435680090d8a2164411823d06f2039c137834513fa0cdc1be829189a60a4451243458dba3a0446f426f81ce043403c86ad0d8a21644118ef7117d08f603c84cd00121b0431580e700b206ec452823d0dd6245a11ec6ad0d8a21643d386dd047a0cbc188831d0c2a185c4bb81491a5d08f635686c510b2208c36e86a1047a134c137833720721d8430a8d2884df09bc148d097148908f635686dd1d1e23ec19b8e81147108de3568e810fd1039e03c86ad112a1fa203cc009068a08f414880e700f214cc35686c510be1c844e5918f14c101e611e80e700f21ab400482118d8a218c3e28b3d062e3612073c2910dd61bbc073823d068a084403c86ad00121b1442c86dd0e0e08dc4f482d30a66272c5f689a885a71ab436288590f4e308211bc5210dd61b0448b86e3046d0a46073823d068a084403c86ad00121b1442c87f505a60d6c2a0862d0b3a1864309837711762c545a291ef09120ea40748def15e21b9415a81e30dfe1fc401181451c9a100c14888e9082a24922cec6dd0d5a23ec737833713950d6e35686dd16520d6c0c542d381ce08f41a2821100f2002436e82d3083e27a44f3831d0c3237bc57a42d38d5a1b1442b87fd10be1ecc42c87f50dba062c1ad86190c2e17ec5878b1d062647bc16983a91db619e21adc6ad0d8a21643fa88fb1cde1d844db89871e4a26ea0c5ce4f137223ea073c23d068a1ab400480e716c6062c1ad8ce707734174157435b80f20d6a0c5c6dd0d5a23ec3df8a0e81cf084422b834500f2039c35683b51319039e11e8345042201e435680090dba062c20f89e913ce0c7430a80e683171b744c7818a847b07841a280790d5a08f41ad8533076a29721adc6ad076a35e211ec345042208f41dc835b0ad7))))) (q (q (q (ReplayFast.packedGroup 6 0x2164411885b0d4214d42b4818d0ba20ea40c58759017906367558daa82af1ab43628859104628b40f08a5b0c42169c1d78a1a817b3c24781409f83c2002463d8cad0c42027c05e8c3919120ecc3568e7c817b027c0048c7b195a243c3568c93017a039e29f8105093a3fdc23881df079d027e0048c7b195a18843568ca507e6322404f8c9309d604146fc83a91cf9027e00486ad194a188426b86c310b2208c2d383af18d901ce00486ad00b21b1442c87a701fa01cc2a480a3031a05143d28311013e1bb45c3833d18ba06ec2a4814702ad027e0f08029037621843e688591046039c04f81f703d231220fbc1e103761524051818d028e077c0ac82b503b600d439181e91b7e391c6e141e989ba3f7a073c5490146063443087cd01ce07a470089eb189107a60f08859100a208c53281e91282119c18d818a83d327ac6d240e79aae35ac07384d7113d01ce0dd8072813f48346ba809f1851039e614815d1ac501ce0f080091a9201cc90680090d5a1b1442c882301ce36fc6b586210766062a073c00901ce18846eb40e78a5a01cc90680090d5a1b1442c882301ce13746ba893d11f6027c68240e78a5a01cc00486ad01ce483435686c510b2208c6ba809f18523414838409fa41a251c37282b503be076c72380f11a3235ea039c1e10012352435686c510b21fd404f800903d236440398dbe83d31ab4073c3f31bad027e0f086ad0d8a21843e6800901ce251c6b58d1f1aae299c29684d701fa07a404f8c291a0a1b8447d41e995be358a0c5c5a71b7d039e752854701fe00246a48263093a0ea435686c510b2208c2d38dd6817b3224269850a80b332ec004c6ad0dba002402c80e70d8a216442f8721017a062c0f48a1303ee084411b86130ec2463c4e542378012039c05e818b03d2016450981f704221ab436288590dba29845b8876084231ab410841f78376016400481e91426062c05e86ad01ce1b1442c87a70dba00ac11c81f70c260a441378893046d08e601582d283ef00ac11c86191e5e2bc426e8dee83d3039c0c580bd16c60ac435686c503ee07a2158c1bb0012039c35686c510b202f40c58ad1241a2d8c3d386dd05a63f3c148c259197d08e635686c510b21e9c36e8bfd183e0964625849316b9062e0f0818a83ef21641dc81f68317062c05e86ad01ce1b1442c81e9077215ac0fbc6dd0ec229720f4c05900121ab436288591046430c0f4418b80b202f435680e70d8a21643d38549112a028c11c86310d821b9424040bd81ce016400480bd1426062c0fb829105c6115c15890c5170d0ac635686c510b21e9c36e86190926279418e4291817a1b0406f42839c820dba0c5c0bd00b21ab407380090dba062c0fb84570506304456b88fb0c322d7c35688e30d890a0e0c5845714261ab436e89b91ae20a0c47d861916790a0e2978a4083ef078405e418b8c5207843cf40bd81ce016400486dd0d5a07dc0c5828308ae0b8c861829111f6185430c8b3518b202f2148c83113c90a0e0fb82830012016422b80e703ee062c35686c510b21e9c36e82910646209c12c82b086471ab4360905d02a50ac6623849316ad0a460048059241a039c0fb82d303170a4422b818b0507185454d418ba1861b74141818b141e1f5c18e418b8d5a41744c3818b07690a0e35686c510b2208c36e89b905060c72148c45700550a0e77b87d683ef016422b800900b2039c0fb86ad0d8a21843e6828305221bac30a8bcf1b810a4614186ad0d8a216436e87610522096452c42918f7e3052141d0c3050618546bc4283a1861b7414183370ff60c72141d0c3148107de35686c510b21e9c2a480a3112a07dc11cc0fd15ee06320fbc45702e3152437285050cce055c466889a81cf016400490c302e207dc073823916120b8c36e86ad11f632342998a0a84731ab40048059218605c40fb80e708ae1fbc17186dd0471039e0fb805901ce05c400490c305060ad428286e50d5a1b1442c885f0f6616f435d859308161a7c23b8924850707dc0b8800900b21ab486189e90fde1b7456b823991f6186458641f7837605c4360805901ce037c584800903ee430c36e86ad12361b1442c878f04720a0c12c8b0117ee204465342838012016486181710d82039c0fb80df0dba1ab4584891b0d8a21643c7823904de131c11b423995f6322c4ff8bf5084d07de0ee81e30a9203f40a386c10dca00ac15a89e90fe203c40ac895b0e4617ca0b8c1e101cf002402c80e708ae32c435690c307723232073c00900b232c435686c1218642941da405981ce002461c805909de06ec03c8ad7170a1b746d7831c80f314dc2ac832304a215644b084c312a604ac7e1405983c21ab403c86c510b2208c00480e70dba30e402c837903ee08e418e833702e2305484b8a30847330e462b41e99dee35e202cc07901ce1b7402c81bb03d20dcc141831d04720f7a141c3730d5a1b1442c8823066e0cbc1418ccf0e622832141c8050fea208c84b8a17149a137c0ca41e98012039c0dd8059187201e436e8e8f02e22e1418e4171866e1efc51c407983c207dc0b880e700121ab414182af0d8a1ab442c882300f22f6c0f4905d18f10a0e0fb817101ce1ab402c88b700f3208c5ed807920ba425c631407990462f6c3508a01174e01e464d41e990b2208c0f4885f0f6620d427782510ab211d420189610cea) (ReplayFast.packedGroup 6 0x2b347df84cd1c0e1f746fc83a903d22e642708bb083d31b7435081e913b62b4c5e98407014907a636e86a10c2e1d7c3db84e11c962e7a0cac6dd0d8248348c48fbf0c26185c06f8bb4831b00f4004818d031f07840a3418d8012078402d403d801200f46358c53241a03fc5e486ab01e2381c2e884cd07523c540fe40f19e723ca204fc9cd16e900f636e800900b200f47df8c5b001200f436e80591f7e133408287dd1bf20ea455f403d807a0024078809f028f26bc4e740f181e20cdc4ed89d313ba005c4ea40f197262e345ca8017171d027e01e800900b2041403b84eb0b9637e437b83a9172e273419b82b513ba39ec3538bdc80ef002403b833713ae276c1a489dc80ef3d0c503403d807a002407e80590dba3efc62d8fbf099a48344d883a90b4100f6004803d00b700ac564403d801200f4197805900ee0634372850503be0ad40ed805b047a03c40188723013e062c6878bbe813f0024364885910461fd44028ef717c6027a02dc18d056a14140b6805b028d06365bd8b811706005c5bc418b9bc22ef204fc16d00120ed404f8bb2828f2eec364885910461fd4402809f04f22eca04fcef7177a06545ea407781fa3a942a3849d0752483400486b31cf62f9a01ecb8d007a2e52039cc5b1f7d016630a8617176500f65c98017171e48345c88f4309ae3c541d78b8a8013002401e805900e6027c35686c510b202b437486eb0dde293a039c05900ee00240dd895f02d2269a02cc073001201640a3809f1a0e2db45b886ad0d8a217c390885b0d421c748c78ab2828f051c22b8076828f1ab402c86c510c61f1442c878f10b601cc00486a1013e341c0a38b290e3a1b845b68d4918ba297c6f18093051e08fc3f9836c828f01cc6d780770e0e01cc004809f1a0e1ab4362885b007a1a8438e86db0c86365204fc1bb00ef00f40048077013e236c0568cf30a5614cc52a409f80e6002401e809f00b2372c05686ad0d8a218c3e281470d5a27ac3624147966e4d7c54f40ad91ea02b205ec4fb217102b60828ba0813f01cc00480771a0e1ab404f86c510c61f1405680bd063a0bb44fb40bd8d5a1b1443187c50dc22cc49af8a80815b027c05e80731afa0ad435680090d8a218c3e288610f9a21643b480770fe22c3c0a284e1164e18940568a2c817b1ab4004809f0d8a218c3e288590f1e01cc03b8d0716da02f452a8ab11a6e1e0c14380930f7102f615a86ad0d8a218c3e288590ed21fc452f8145015b1e149af89c6813f01dc0048a0500e62c1c63d809311323294683803d0d5a1b1447d8859193a1fd404f8c8909ba1a04636409f820a3a6c2e880ad07820eac71e407780121b0401e80730d5a00ac4fc8077013e02f207acfe518fd02f6652852b0a5a32246968c7a80ef01cc004802b13f200f436086ad00ee027e36288630f8a037c358407780e6002401589f9007a1b043568b07174623ec30f80df196d00f603980090d5a1a8402c86c510b2218c3d387c5007a03d4683807714b62d8405e809f18a20cfc8c682db046a0db205ec5330a5235d40b48daa813f063440b831c80ef01cc00480f5007a1ab402c86c510b2208c04f80bd0316148403b81470a6607a20c5c00900e603d40c5409f9a0e1ab436288630f8a21643c78823031a027c290818f00ee07dc3c18287115907de4d68533153d01de08284f500ee127a0c7c9c50a6614a459b8169169d06364c789e916c503d60dd803d8d5a016436288630f8a01cc004803d01ea2d849af8ab881eb341c35686c510c61f1407a818d03160bb44f7852f18910636311883115dd062e683809f8d5a027a07acd070d5a1b1442c8823017a3aac37485211e2603d467987610a56295207ad20508de0b2205ec62316d900f635680590d8a218c3e28073001200ac01e8c5103162d8201ec07300120164015870b0d5a1b1443187c5017a00f437586e901ea051c2958c4903170cfc73c41478d5a1b1443187c514e22a7a07acb5b04b22cda01ec00900e60164015870b0d5a027c373803c817b03f405e8549028e1ab4362885910461dd407a932b03ea00f437585a7075204fc24f403d8d5a1b1442c803d16d902f6015870b0d5a1b1442c8823131e02f40c588fb1a2614c42958d36831719fc370818b183502f64c7802b0e1603f435680bd11e2174470383a9099a096a05ec6ad0d8a0c7405e818f079102f642c885b1046099a04fc1f511f501ce0f0809f00e6002435680bd00b21b1443187c5025e063468181e903ee14cc14141f7801201cc04f80bd00b204bc0c68d031fce0c743f18de3013e115c05e41e98012297a0c6ca5f1b06375c299833713d21ab436288591046216c6f1861b04ce0ec4157412f8c6213d409788a502af02240428ea2825f041427a8ff703b6231a05ec0730012016405e8d031f0e2e1a05ec009017a372c35686c510c21f340f48d82817b077c2828009013e01cc2a28105240a1dd40ed8a83006a1264266812f11d23c4c13a8dca813f078404f80091a91027e13180091a92027c00480730d5a1b1442c80bd02ae0cdc4af831d0cfe208c6eb82051b05062e614820518a1055e4118a2d14b628ec3108230817b1ab4362885b0d4207840ab8337017a039c0b4893712da242c2b440bd83c202f41318d48817b0cdc35686c510b202f469b8d3d0a5e3aaa05ec337020a1ab436288610f9a)) (q (ReplayFast.packedGroup 6 0x14840008d5b01fe06a453a857d1be62b1a07fcde5152e21843e685711b9501be00a845b08c21c2418580e7070a18a445880190342060407f85df0a420f5c00083ed1db648a40ba8fc30596054c1b28a910c8a09dc0ef91e71ab60f2403781a91bca2b2c78c81fd0d862cd442f88610f5a1f342008fdf076236fa037c3c9064215f4560806f036a186433e8ef3158d00662828423003105d600a830b08b611840738709000204d409182c700a618a44588175070a48a407f8edb0d7646e48ea84c5025e118c0e68153032a06d20d4c1a90e7906d65608aa5156e1abc55d40e788c20a8c07382a08303116c185801508c21c2431488b1237206020d3c5ad0be1063e323818e832b356c337418183020b2c34e8691268106060918135098501a602b806882ab0ce40498a8e828f015c0f4412f88161c8c01a40ef81a203ba07fc629087230c200ac1b900020052073c5050031029634783a681231574048409f92b2027a048c039228d01be2be8ac114da0bac5344015a55213b400a809106160b2c3488065036a06fc27d806e81230c2c00a8135036a0bf40df880b2291004e75d8012806f10c422d4015a552005418581bf09f606d401b806fa43e07da01bc05309da0054102830b037e13ec40587170e120e1401b806f24620c2c1b3866f0ca2196c07f406f8e120c2c04c8384806f0724914827b05ca0d4411685e503ca18ac03740278b5a07a200ac0371a2213b42f485eb004e0c2c0df803701ce081438483850122087400f83ef009e3d940ca9213058a1a5c34e921523d61c241858385034e051c00a8ac1042208341184015814a00540c0851f279608d2052d07920ee0fec79e409180a604d40d9866f1581009e01b80e709da009c0aa403789da17ac2f4830b0e1200dc266921d23fa065434586912426014c33680a503ca07a4060923100660fbc0978a930cb602440a381a9835208344d541a9a1b6264488340918122051e0d482968123051c04890b31f7a428c85b8421046504be185865b052e06a411b812f07f23d9a11bc3ff07fa44b20d4c43108310296384830b070a13348fe868b013100de27685eb06161c2401b921d23fa0654348921300a605540f4866d014a19bc54940a5861617a4052415586161c5c0aa80998c560a8c466806f84aa026451a403789da17ac2f481bf06161c2432883670d9a009c12781a9032a04d490a9213043a08ac34e82c5003e00dc02783ef040a0e140da901b03020d942e7825704fe147c0378039061908d680290ad20fa3f043ce90a680df2124108806f04633c6c79f8f530f3a3c32037c0cd041a0a6c9e1806e842343fc87e83fb1eb5081633684ec804f0c2c27682a30c56055409a92130d2e009c1ea8a95087e09520fecf191de507de7fc814283d3201c1e841a9861640ac1599035024e0be20cad36524520e120c7c18b229d063613f8c16807333ec4648d00800700ec01c80028123428404890aa83170a6468a41479e8e3d32097cf551efe180c7be410d8d321a3c465409f813e44ba07fd14b1ed6440c85c8fd704d20334846881c81eb1a8c17540e7800247fc0df80e719d6337c2678cfc81cf039c43f84d11b21039e4078d6a814b44bc95483f5013f3dac1fd913880ef13e423040739a4a14a4512405b948214a46b3405988de34ec1cb851c807b394404e8ae4801300f40048bea807b002402d803d00ee01ca01ec009007a016c02c86dd00ee07840a38ad91f7e2f1426f8ba880f315641288475035100f6360803d00b2027c06f84ef00b6002435080e708ae051c5fd807910b21b7435086c5123a012456d8bb713be3b6c20383a90149039e0f08058813f01dc02d800900e601dc02c86dd001207840a3809f15b21f7204fc009007a016402d807703c2115c0a386dd159a027c3928b9113ae2eb45ce84df1121027e36e8b8f17722eac4ea8b9b09b225e203bc1bb0079016e02c803d0dba00240dd818f015a07840b48c39159a1f745d789d30a4e276202cc009007a016402d81bb00e72f1429989de80b7148427a81691872041424f83a9037632045c4871b178e14a44eb405980b2002402d8be700121a845e282eb1751016e004803d03762e5c19b89de80b300f427a853f020a127c1d48c390dba002402c812f14e606ec0a385a080b313d429f8105093e0ea461c86dd00b216840868147013e1414073403d80e6016c01e80090d8202b460581e10056037c5e080770f22216c45386c880ef01dc2958b9315a61f945c04077959e2e3c3f28b7a80e700f4004807700121b2442c803d00b601cc07a8cc712f60ada07ac78f104600ac77b8b9514f22b543dd8b8280e701cc03bcc5b21864622039c5210d9201cc42c81050052208c663887b0c920ea424e40738dd6266c621405b807a00243608073015a229c004803d00e6078402d80ad0dba1b247df88610c321f345678fdf15a501ce07f807700121b7407a818b0c2a01ca07ac07700121b7407a40ff80ee00f400486dd2186462407acfbf0c2a2f9a03bc0090d82016c03b88a70d92216441180f51dee2f6207ac6c910b2208c4a08ef7177903c6355889480b7016c0a34077807a430c376802900ed00f6004803d031a14846358c5301e217e407f80f4831b06540c6800918b50636004803d031a1b747df81e1159906560c6803d00121b740ca810503c2) (q (ReplayFast.packedGroup 6 0x43ea156c01318cd098e38083468373098c156415b989e14ac61740f78f56154a012c0250372075a012c263004a03dc004815a804b0ba407b8263004a1b8c0eb82b70c6214840d7840505fa0d747c58667052e4aa444d880d1e810ba613182a285ab30b42958c4c81ef03dc15b42638b6a075a07bce0f04c6078466680f705aa14ac55b42d5954a03de07b82d50a56361216acdcd01ef075c736852111ca03dc0d786eb0dde319c14982d50352265499d42d58dd61bbc2958e4126761ef441185a30b1a335a07bc0a301ee1b8c35c82b30606076c58f8015082a2f32156cbc50a562f82131c701055a098a163c74717f10ab60eb852107aa1a5c721426383ae194c1568262853b1ad4368427d8dca235c3d1425d8a7e417a12ac61f1cca1fcc8d342078a8e042424e42038d4a1bc20cbceb320f5063611082548317058463a416b88ae05d20a9c33302d504ae354829d144d017e27e855c800f007c01986e5237604ac00382c70bfa017c32886e308061d040cb825d0aa219b432d807d0c0a1dcc39692f70a0616e414c91b90e3d001e32886e326e6081c72b8745040618042d98503000e1814062827d0102100c77492f70e5a1d0422b80610ac20a6438f412b803e46ec0f8812b003e46ec37280310066054c0c586470e7206342e280070c762a9c31b83f901ca1c5a0c5c01f2376054c09586e503160b1e1c2800683171b8c349868b003e00c4019840323ce2a9c3a085e30c6e0fe412e881f0e2d054e00f91bb0dc600c401993730e8a395c10186010c0a12a42818007018a09f497b8403154e1e8c774872d0e8218dc283841f00c2114484481931dbe1542095c01f23761b8c1c380310066054c12e812b26e6081c17487451cae080c2e68601278a16cc3968605130a031431d808125ee1e8c493850723723b2a095c1f10dca00c401985fd031606348298ff50a0618043d18507063204ac5bb82d50b6d062e0f886930d161b94396818b0bc60e74921800682a70a8c00f91bb0dca0b1c0a9825d0bd22ea400f91bb0066081c2fe8f931a150e16009835c858f1b8c37283a319f2037c50f82c707090e8e34586f30bd61b4412e81410da50e169549040867313c419c40ff820a0d4407f437f8e0646621bec30f16590de635a85ee86ef0c3c17d4373861e2f4218ec6b506390dbe2c985e70d6a3cb42b7827d23ae22ba1b2ccf1060a342c6848d111a2e162c387435b8d6a0d4e2f4806486a31a7490943458a4e0d121a7c6c50d52342a001c00300e1073e313834e81c71a7c0e780e315cd0d3e20c8db307490d262da82a28363151c7038183136211cc0d843458c26467440487b11c950ce635b86d6866721d424d42198e0646820b3c0c7043206840b34331a16a113c85d4107820e265a070d21f00a60774070837e864731049b08254863b179c369431b98de334450f8b17050e090a175c2eb243d0b9675082e5064d038634c86930b2a1afc54680e10069033e067878685c71afc171430d8ba62cbc2d8430b877e0f1c54642ff9b0214ac6e442fd956a14ac55142ed85da2a742928aaa85db148c2ff42eb8d721c0461a86d5024e0af61598a1c819f11b415e80ce85c70afc7f842d39262105a114c2d304510b6e39b8825088d0b4e3c585ba8593353c1d98d8684c7098c4b48b32858f0524606423d847a377a162cdcf0a5a353a15bcb5f0a562cf2158c6e310e1088e1118ef882332c0c08c8c9105e50abe062864e80df188c03742a380260022150c093111d00a60f0802880b314e402c4179866e05e20d7c505035d0a6e2948802853309ac2ea4211820a28ba0fac1f504210a56043808b0a35047e5538b4281c3047c07041639626381c70d839702c50a4614884d709c233c2148cd0109b2365a141c52d1c2509e661d82d907b62fa213bc6bb115509d638390c083f707540f981fb1921084610888fa84b7096c483426f85f2049c46a41fb817e07ec1334269866e206a12dc967197a259c12d426781e6040401a42638a5a14ac58d425b85162c2a12cc3db087509465418ff6844f089c595861d16dd07a62a4886a836307a40d8422d845a28241998bfe847f1f3c30a883e847b3fb468b42399262111a11bc3a31ea237f20bac175052908d635184548467101c2bf4231967634840498a3e845b0cdc19789f0844f189430f8d4a843b26cc26984df19d9084633d806e83af304440a405b80b614cc0eb41e980a207a20cacc4b0a5630aa073c0e71616039c0ca4205818a089c7e341fd901a17720fcca6f1805075e2928a50836b075c0da41f78a4a14cc52141e9815206c20ebc331066a2ffa0dacaf3065e2c2a052c599014a17620c0c68f0d1a0e9a04cc099030237620d4cc4f19520cfc5f04195866e27220c0c61b0c42352a0bac1751aee0eb41d88d4082eb0ebc1d88d20820f22f410b88f881ff13dc24c86fb0da9039e19c83351411026630e861b1a8101be351895480331f4c29d88e50069004e9548012802b076c0ef8106802706e40df830b03e200548ff830b002a006417f806f03b607842308ebb002617c41598f8503ad01be00a801907b2006400a82ff08b611842ef806f08723b6a037c1b303a9006622d830b08c21c242ef80e7070a0064273809908b6118431487091162039c00c8181061601bc70b83850342177c27381f906a60f24063827b150a) (ReplayFast.packedGroup 6 0x3ecc0ca40479e9203240208ffd007e42cc02180150b0a011c42482ef05f9011e00680411ffa00fc8598043002a1e3425a841f2176025c33580da801b00fc00a813d001a1cdc424400d8082005401f8ffd001a41d40b7813d1e9242cc021808b05fa107c02e400d80fa00540208ffd025a4124068800d2176066416782570e6e42d419884ab008e38ca025c1d909561d6c3ec886c807f02f400ac03f1f7a10d401f8fbd009e005485980411ffa012c83a80d3007e3ef485c80a702da0a243a5806d1dd213f40a880af03221d340c39048802b00fc00a8fbc809700fc7de843512fa00fc0bf8fbc807f42e404580411ffa00fc7a480c9009642d41fe8765017241d40b782a700aa013485940b9807e3d2485c804b216a0ff43b2872f0ee21cac3b1872924da100c05c90bb00823ff428a91b507d242cc25084850712260c1f384e507761144095403f807e012e08791e6807f010402590b5217204a482483f9216a0e240208ffd090a00fc7428e8701a2129c0c98177130602dc0774177890a00fc3e887d50ec6495c3b883b70512138c296842502ee483a0c9d01523b61d42087c0411ffa42e47448961085e42cc2428433073a477470b873708ea043c46281930bed02e67a480c90171064e0208ffd217242cc2428ef50e7e317c1518ce307fe061e0948f48821f13f40208ffd097e1454824907503221902023c0c9008d02e685b90b91e9202e422d80411ffa00ec744841f086a10c421784331f7a42cc1ff807105fa1ca40b6816f0f5e4a3483a9015059e2004824825706ce0dec1c190b10626066c1a540b9a17201047fe8f490076043c20f8435085e414422b8fbd21660ffc24282fd1a2a233c0bb861f037e319414780b8821f3d24020810f236a381c0c381ac821f42e40208ffd007642cc1ff80710e5249b43a8810e830f0e5c0988ed1116a16a41e541319d1216b40c387070cc604c437f41878b5a161417685ef23ca0ae2098c43908b614fc1e5410785be41d206dc0411ffa128425d90932091005621b881301160e5c00a8e9c817b10bc3c6409580fa01047fe80d1033238cc12b82ce80ab01047fe816f01a61ca4395806d25d601540a8405d80823ff483a816f1e92034c2eb88490eca1ca4395806d25d601540a884fd1dd101560208ffd02de064c85888cd0e2a0252025d0b3072e012c332404d89fa46d2023c13d1e9101060dc80552166061c85c804107fe011a020c0bd05fe017483a8187217223442e4872f008e010405e8e890eca3ef42c38f172342013202ec05d020e42ec0cc804102623d2405e81bf033a036c85a8e890b0e0b3c12b805307c23ef43b280c90e523a2c85b839d12421062083c57b0179036e0c390b900aa42cc1fc83d7017a048c82484a719e215ec2614055817a015429b8107216a036c12f4107817a01542a08495072a0f3206dc047008201542218fbd030e42e405e82c7094615cc85d4055830e42e402080bd01b642d48418fbd00aa42dc0988f49058e037625182fe80ab036c85a81872172488c7a483fd030e488c7a48397085e022c02090831f7a036c85a805521721d94394872f251a1dc406e847f07a6249406b80d9209241d4253860881bb061c85c80bd0ace40fc0dc40db81b6061c05e882505f6041c24680dd08ae41ac17640dd80aa02f4744885d0ada117206dc39501ba036c74485c12179061e2c280bc808301040c38fbc82fb488c7a44095a14602548544041808242cc0b680bd02fa41d40dc81910af6161485d90b911a21d4c93a904509fa142412fd1b5216d035685f825f2151010602080c9008d010605e80410b0a42e2020c1b90666128425384a5216a42ec0be907501aa0644020816d05d2025c39a806d02a213f41f442e988420ba2199c0bd008205b41a387d50e760ccc04b90b5083e10844b090b6868f1724304817d20e90cce3a882ff8af642ea17ec76501920da2087c961216901d67a480750eca36d49a78fbc802349b494683e30022043a05ec13501790bbe20f845a85db17d485e42d590023e2205ec105017a356c85c40bd817a0b5464a40bda17602f416aceb50e021182023c0471e9102f685c80bd216604c40918f4920920ffc2528cf0817b015405e90b505da0bbc85c82fd2176128c16a42fd85da3252177c10508b610e417684fb1d123a6423042ed820a0bb409b82ef027642f2177c2ed094202f485a810509e210f47de842f216e42f4224838f05de0fac2d981a685df3d2420f80550fa24bac177822f004d0bb625080bd216a42e41768f4908b610f42178fbd058e42da176c05523750b5667883fd05a902f602a81051d12214408380db237a164c2058c9f0d6a202c05e4107820e01541768850820f01541ca885101120fc485191d7217a179c00981e10a0a0754004810685db0e5449242e98e6e42da16ad1bb1e910b1e1fe8216855b0ff42538217a1161d920ebc4b9096630220dcc1232091065625b904882b71a8c30d8756804b0ab40ca802519ae085c0ad81b90e4e0a1c16381d7127d0b1e0dc82cd0026002417e41d79cda18a401281950372335c10b8727050e075c81882ec832b056c0eb8025045e00ac0dc82cd0026002473682c7032a0b54314903082b7075c012822f0056056c0dc865103ae0094117802b059a004c004835d055a0a3c19f8727042e0bfc15582b7861e)))) (q (q (ReplayFast.packedGroup 6 0x2d4c06e80db0c261b7435584d300e6012450840dd81ba3572024c01300922d3419b88fa81bb137c67840db8522014410e40d5820a000446a800880e706ec1484049854616d406a805b00e6035414884cd00921aac26c80db143639ec1d4810512a1036e26c852901e233d2024c07301aa0a4437580db0b1a29242948049235501ce06a84cd01ba03840728a43148a149c07d807281cb038429a85291a4a03ec6c440e183ee2d2a06ec0d5099a13640e2859f01f633da06dca470a52362a06accdb099a1952069ca931a2a0a2c2cb40cd802641b2064cea5040d030e724837906fd029e14980a6802b184c00a40bd850e03da020c303008102ee279902e8173071c07040b785660c9c2588fc303963a840b08053056102ce371827c80af0cd402b40af859a0a8a054c6951065029e30e865880af187c5bf402780ae009a003c6e3000e3fba047c30f05a1018e37c80628077189c0478edb06de0f0401d409786060baa04ac35d056d023e2f4895b06dd023630b87a081170a7c0c6404d8996013203ac30f01fd01c61d889e080db014422e406b8b1a08d202ac5e70539014622b862700a24aa402a806b2389015631382751bed014602880df12f901462f58585061e1b62011cd1d1ec5006e00d82dd0e0e00ac0118709056a1c1c16a402385ba1c1c29d88e50046007400f84128047006c16e853b0e0e23940158051004601b420a803500aa0ca4063405180a201c46d9874e80e3014416e853b0e0e23941e283bd15123f8c2e5856280ab0894767405180ae015449a801b05ba01b402a853b0e0e239401a8aa7023e0e6c15a853b05ba057c00d870700561c24380854b0642158c344800901ce214c028406d805e330a02ac0550a760b7438388e5078e0efc544801b03161fc202ac66905b9014679980251b9e356c416401b8ef61c1c384801b0a76239402a815f0146070200dc01b082a014428a808b00bb07340de401b80a2105428a802f00360b0c1958fe3150a0cb2028c53b052a014429d851708f60a5402a80a112c62d2202ac53b02be18a43718667031a031a028c53b12c610545b2404f828a0cf44c5404d83de000a023c6b91c3901061758460807f132c001403b8272159402b84ac80730c3c00140158c6a0a4c32b401184ce0b2a001d2a91e92004400190b7010601047fe8015216600e4250803f2176112c01d83ff217a42e425d8585209211840688199008e19b471980cd215100ee01f90bb007201047fe92a91e9200ec0088e89009a036c2e4872f1ebe1d940668fbd0b0a1e34854844108c2053c3368074809b00548598003216e013420f84211f7a116c20f81bb12f9013601c8041002a3ff485990b9090a4aa40a181170236000c85b803f2176112c1c58f4900760edc3e487790f8e1ccc20682810eca13f483a81891f7900fe01c92a90022010425f84b5028500e601f80392176068c866403f8022475c1cf83f5002a42cc9548f4900820ffc85e90b90b0a1e34230820b009900e600891d7003e01047fe92a91e9200ec74480391ebe1d940668fbd215202ec027814f0fda01d201cc003216e112c01f801123ae00c400a90b307161ca43e3840d050213f483a819d02ca06ec01c403f8022475c00f80152166000c85b8e89083e108402a8fbc802b004400a90bd007e04c422d403f8022209485e8041083e0144824803f00ba20a2028ce89002201447de8003216e42f406190bf089a01c403690ba80e34aa47a480c900823ff401d8199012a3ecc83a875302de4202028c43d00a20152030c2a31a2d017677a804b9cd2116a008c0110252004485a8f4900960ff409690b8809701047fe803b00ba05b40258003216e42d41c7821701663ef492b817f020d01760258011000642dc85a838f00823ff40948f49025a00ec85c82c707fa3ef405990830ec642cc807841f12f9012e008819f216a128402590b9094642ec2b190b50096037485c404b825a0042022c3251ec100469549049216a000c85b80411ffa3d2401d805d00220114808401180ba012c0208ffd1e9200ec008904901a2000c85b90b5071e1124030808307fa42e485e80e5217e01b485d819903b21c643a9875b03863bac3ec840f07d61cf431e8e33019a03248548fbd048e3cd2036ce8900e238848e5405da09242d425084ab094e42ec38990b8809701047fe8f492092034400190b7216a112402590b2802301047fe904901a2000c85b90b50892107c02e90b308423ef40088f490097212402590bb034615ec772804310da01163ea87d90b921ccc2478fb2802301047fe80d1000642dc2248045071a07ac09e816d20ea42e40c883f9094e0a24008874a80bb412420f90b500ba3ef4036817c80e315ec22d406d800642dc3c682ad21710176824841f000642dc85a844900823ff4744908302fe41d40c8805d2152488c7a4803b019a01b43c690b880db0ff4253807100221ca202ed08300a205ca02ac04f08b611746ce80a6809f11040a580a8809b17a427d40478cda196c06a403f8976209200ac4a1104900362f48262800700540018fbd086a1e32001c015027a0034250808d00fa00540208ffd1e920324023816f20ea000c1ce84b509760b3c85d904904ae03440cc8e3308a642fc04790bc80073d24250803f216600540208ffd216a2124001872924da4a3443680b70662) (ReplayFast.packedGroup 6 0x1d7422c8a130049016e6d88d8d045236da02ac0551b76137c27084d91ace36a461c8d8c80ab2ab426689730026328402d8bd700aa36b40028d6700fe363405b8db90e7e36c42c181ef105e02f44118b55108234cc1878210816f01546d6807f1b1a13546d48651061e030a03fc0131942001408d8d6680ab01546b384db09a236a41bb8d8c80ab2ab426680131942016c5eb811b1b1a13546d4870300a201546dc8db1002a36da02dc4cd12e6401c35c83091b521b5426d84d50de61bec6b380cf1b19001600280179b7601fc69983b31b6e39ec00b811c800b33ec0028aad00b602dc06e87f90f321cc46db40dd910613c46c640b78e021cfc90e8db101072f5c0f78081861e00fa03fc0050692294419b89411b5204744f486c50792216482786151b6d016e002847f004a115c5c2400588fe00146dd807f0692016a03fcdb9000a36ec30d807f14a20cdc0fa407f800a0d246dd400588fe36dc0028a5100b60cdc07a8cfa800b36e45568db70b1a0a4c03f861b08fe020401287030a0231144438b552342168c002882b0f02084a040cdb719b20cbc90b8c4480ff36e455682931a660ecc30d8b6880f3187c84c807880fb12f4089407b8496030203cc7bd062d015e352884c809b0cd406e40458766400442380a6801f26640228999001e01fc041807d009a20dc41d885b0f6e1f2c36286c9131219f435484cd00e6264c02b893b00f646744ce89710cba01e44c04057899a003c076892d09be253a026c00f021e020c03e8081016e184c4c4860d0cf61b1442c878f00ae013205bc0b7132603844ce898900f7003c087836700121af4041807d0102164c2f285db020e1b9415d807b05a643d47f5824914dd041e0418081270a073c87a407b8dc6003c0878367001201ec15d82611b4d03864ce800f021e0d9c00480b713261b0403d807f0106020431481170b1219ec34186c510b220144c480df088a01442f280e1020e00947e9895b0c661444572860b0c3209840f088b2822f02dc4c980830102183c319898901c318a4007810f06ce0024360807b0b26037c2f28edb020e3f4c0ff828d01c2209205bc0830102163c30689890c3201360f088c2808b3bdc70a8868801f004c48a8117118622840948287066e01f4040823b0f2a1db44b580b71346003c1878045133a00340268992808b01f446c88e100a2003408f88dc801f0a1c4d1830f022e004c32882ab008a020c03e8fcd001e440205bc129066e045c4d18045002601ec03f807d01021ae40958651051e015c155841d0f820db419e83030566421417b82f5070602dc469412b82520cdc4d1804500fa02040958ac5050e08ec3ca876d200e222a095c9a30d7204a419b807d01020c0c1598e3b186a264c09586230b1609042d1412b80fa020444b828704761e4420e877d0f82083c816836c82530114446411f9326162c1224117808a22340098117066e245208bc117134601fc041807d12e20a6c233846b129e259408dc6b700e9045e08d81171301046e022888d0026245419b89a3020e020c04087030a6e0864766893b1312266429a87fe822f22840098915008a223419b811711fa268c297896b0ede1db43e18ec5133a1c04315801b1db2266449d894f0dba185c1014117808a223418989a3008a041c08b811b130213cc10c81628237045c087832f00fe01f44c0894f0a66046c3d4876d02f5046e4d1810f00fe0c4480388e6822f043c19789a300fe01f4040852f12d640943b587670eda1fdc97c87c3063e1a1c08b894f11ce24e445087011d8a267208bcc0511cd043e009891481671a8c42140459346004c0dd9217008a16d447e88c3122a300403f88e7067e40ec3d387bd0f062282022c45b008a020c03e80b31c6e374c90b899d03c2046c7f48e35021e04a4274891511fa25c44c48025065e047c0ad40b3816601f4022808102363f2c3a48e231c4a485c08781291302245447e8971022e0cbc291811f03c2374c4c4815b133902ce90b810f025631040599217008a01fc03e8fb9122a23f419f88e706063eda095d217021e235a094c965130215344b8411b83461584087c04500f601fc03e8081021e05747da82211245043e08781e101060204012891511fa26244cc832f0ffd043e2378f20808b01142bc80a3029a1c0431580b12062009403f808300fa25c449d894f107220243d8811b08560ecc087411b8c42043e0f08988808b0114380811b13020574051893b021e244447b80a300fe0204370832f133a24ec29687110c3a1f9c3d892f90eaa19dc18f411fa5f247e403f80830102144447e89150d0e32e208dc0450e022604051807f010601f449d811b09d226744b8894f0cba29fc41c411b80fe020c03e899d12e2259432e8a7f0e85045e0d291e90d6e04cc169410f9332020c03e865d0fce1e4c97c861d00fe020430688fd122a1a1465c4045830a011412940b391ae250c1af4045810601f404086e30af2011471280b31c6d01162bc88550dc6028c9db8045128902ce4a180b2820f17842bc4103857a049c90f40ff856a0742025c105009503ee1518f8a81ef46ec0f840f18bda063a077c65f08b1039623c82bf05c607c408940e1861616a419d4085810a022404381d308be228a015c223005503762c5806e81b7040c6d040d58b5a39c2038c0710ff101ce06a8cda8093)) (q (ReplayFast.packedGroup 6 0xf682680a903ae252a01ac6b500c500c65498035005a1bd437e83d51a2a004c018829318e100c601a862f0026002c16c802d0dea1bf41ea8d151a121a8c31886110072334c607832f20f600c429385311622001405d8ce48073004c6384035807200d2019c02d001600ca01cc01318e22c646888a9300723424607802d11720d6c685403b802e00b201ac013006900e600986fd0dea00b479880358556034c0058013005a00ce16c809480631e6c66982831a010026009800b001100b60058060804f01641c840218dbe143a00fc3990471007609f8e2c8033004c04b801d03c23f4438085eb0c4e396c1ee803b0a260fd41fb801904da007c1878a7711822fa200fc01d03c217ac7e88e5b061e44a200ec5eb0e02189c33889b507ba00ec02880650d22390c00982af0381006e0f7803880330a94338400f801e0a62005c30108220064005801d03ce00b45498013003617c40f08d17069e217c3bf820f16320a1c638401b8d7a0acc00c92a903e2007400581c9125e170c34f8a83003633c40f3802d1526004c00f81b30bca034c1078d170f021aac753401f803600b400e81e11a1233c468b8cdb0d560e0200dc019005a002c1598013003607842f881db03be4aa42e181f106763d440f9401ba43e006400e82b3003607cc02981c9109603dc02d401b9526004c04380890a0a3d44477890111523f6c1438020803307542da82b3001600b400c803119de006c0918fc280370acc005802d003200c467786bd05ea06ac019801306c24aa413f81f10152369c2fa8457003d006690f85b5003a004c01989f500a603a4678802d00161e6c15980f3020a13ec013880b004a3b4c048912f006a077411b8da7060a17cc00c80ab1fae006c2128cd280373bcc2ab82308033006c00c40359a1233646884033805a002c15980130596078402985f10bea076c35e8cef05ea035c7a880f7006a027404d865b0bc500b680380408043421486d831921f5007e00e8d090d46257400989f515261e6c00f81f50635007e4f1801d142a0c542cf842904e61af41b2400b86020acc16580f300a63014019801d003e345400580471526004c76b9149005a076c010910505262404637809d06762d32010c021055100ce00f800b008e0c0400e801307b200b40f08364805b0aac0699104803f007400f83d90016011c1808c0522920154405401f980a0c0415982cb0d7a002c02380131dae452400f81e105c244cc01680331daa07ea019c80b00e6087c0ba402d980a0c0415982cb00a61414019880b00e605aa00fc00b060245249548ed705660b2c0798053180a1af4023801f0a0a00cc04e880b00a206cc4f18f2c803f1af400e8a930566004c00f81b31a2e189c2c980490b623b54016400b80e2150c1808013007a01d495481f1039201b415982cb180a014c079812705ee3d44008800b06763b6c27d81b30c5607b2038c03d00e201d618082b304dd01c618092a903e201b410081c9007a0acc00982cb01f2014c079812705ee3d44133826500160e7c32580a480db00f41808102807b00f418082b305961af435c86bf060200745498013026e04146da84fb00da0aac0f080f080db1af435c86bf003a015201ec01d0d7e1af435c85b506020acc0098e9f1d420bc474b8a77018a2d1c27d82cb1c5600f402ac05106c900f65498d15220a074c1498bf0803f36d472e82f4803b0c0400e801f2552027c09a88d480670acc0ea83d90392004476a8276806317c402885f2803b00c400e402d8b5a00b4492403186020acc09182ca805b3d447ed8084803b0acc00983010b6a00b435c86bd003a00c47a882f1059630140d380f3210600cc0a38071018a0462019cc7500da116a018c30105e600b435e868b0b6a004c6028e97239247140a585af028d007601686bd06020acc00e803105ca0bca018c35906ae1414063401d80660072016c3010566004c48f82f91ea200b437283990392104a016c91f06020acc17c827b0026324200ec02f003a14141809205124a0f4200fc05507420e7c00f8031005a00cc159830101ee0cec01e83f480ab0c0402a40718026052c191405b825e164c0f2405580b60b5c1f891d7255207c402a80131ea20acc10081670225016e16b83f123ae4aa40f8805500263d4407282b319de12f431f8013110101561598dfb00fa0bd2008c69b0b32004200bc075020a387a002ccfb00aa36b400280131942005c6b3805b180a2f5a02dc005015e36ea02ac0051b7602bc02d8db117ae2ab40028dbb00aa1b2443187c510ae1ff442f877f10b21e3c00981e119422d54143906f041e0cf40f381d5060216d46c682f314a20f6c085815506ea34cc0568d6680b72f5c02d85e51b722ab40028dbb00aa07843828b5480b70c04002801319422ab402a89731dae45240f082b303c602e40ee8b551b4e2a0c14384fb220a01441554005800a1ad41a98077000a1ad402d830f06fd016e002873f08c1001602d80710bde001403f8bd6800b36b41838ca1000a0dcc6b3407180b636b46d8870100fe2f5c80383550b8e00946c68d6700e2220a03fcaad1b6207bc166808080b736c4556805b1b721c0431385eb136a0f742898bd71b1a0c3412c405b955a36c402d8da9200e020a02dc651155a01542b381e116aa187c1458659108e016c8ff84f119420aac19a8ebf1d7a) (q (ReplayFast.packedGroup 6 0x18400e8057011a01444f48321007a018c14380470106009c038806c811b00f403a806100ae0094013804700c61a943ae84c880e3149401280bb043d015e048802b010d0076038809100c6009c02c8061007a011c0228093011a027c055805300ae014402684cf26be1ef400e904e80af01640498061050e011c013800901320a8473b87970cfe015a046c059008e1a9403082870106090a038c063004e0164030803d008e14c414386a5007a00ac041808700db01dc8d3404f8c420162013c02700e20022013c0410c320232010c0ab1c51007e5118d9a801f01cc010800f018e2b8a007c027017a01b4030804503c20024020858d0c2a01d4039801f0ca21a8c045822f009a1d5437887990f8a1dbc027804914ee12c40338215028a0d041a1821b10ce1e141b8844d019613fc907894d001d013e0308027008a078400480410c2a01d43518271009d00860698145008201cc00f81e1001229dc10a8021019e016430a80a88043009c05e80730dca087c0f080090d46034c0a280270116010430a801f14ee08542c68867014e102403a821b083e08bc026808b00421bc43b7854f008a018403680670f0a05e4791826b0169029e2358467014e014a069c0ff00e7009c05e81e100e6009c045807500121a8c02d807f1c25033e01380bd808a0cdc030409f8056027a053c04b008d00be15a87f1005e0814821409f8026012c0208063013e186401e409f812201d40238045007a018482784c880d7010403a806a8097430c025402f805e0b040e681cb1f8e410a04eccd9008102360f0803c80f30cbc03040718c2a010202ec91900c500ae56880278376078400486e500e201e40798059004e007c01580410b1a01742588159056a077c53b809d042a04bc04680e90f12014a02ec02701ae03fa013c0f300f21b94013809f019a017405e80db08320ad476a405d813e0334013805d192a001202ec07101a6033c02e409f804e03cc02d8041013e0a14030409f80b20784004858d056a018c19680a7042a211c41a808c804f035c0a280f300b2016c02681e1001201040138059008e0264073407981f203dc06680d7013e0784004841f01fe016c020807901ea045420180ed013103fe00f84b081ef010407b80f980b203ce0b880f281ef01340f08009083e101c07a801f01ee009e025802700a503de04f804708ce107c04c861509620514437894c81eb002404f858b00b601e430340d981b2410a079c5770026485c38640b3829202ca078c059008a024c01e40ed8076036a074c04d0a9a014a032c5230a4e0192073c467068900461fe801081cb0ffc00840e189aa004206fc4db0021037627e8560800b146400240db8a3a001206bc15d0009034e23d8004819f11f400240cd8a7a0012063c537000902f623a800481771b8c00240b98032033205bc01901bd02ce3708574815f002c07d40a98a4e08ca027c179009e09a2052c10504b9022e054808b008a14a405240a9808a14cc023408b809a14bc0224067809a01841348044803f007c9888066803f019c009801f034218ac15a830106c63e240bf808a803f007c0d080130381019e03381a1002607047ea80130342019c7d881c0803f1b9400f4067a55218ac0f891c4804f010400883af00ce0014237815d004d02960b48004801300246ee40a38012036a04fc0091bbd026e004823c81330024164409780120b1204ac0090459024600480e6811f0024113408980120262043c0090369020e00489048103002412d407f8012206203ec00910c901e6004841a80ef00247c0407580123cca039c009047d01c600489a480db00244cf4065801234e2031c009158d01860048cc080b700246f340598012353a02ac00918c1014e0048da0809b00246e7404980122fba023c0091b0d01160048a62808300246f2403d80122dca01dc46f000900e62e88004806b145c002403389a20042018c10503b6094200ec01d1c7100b6084818316fa06c200fc62b2389006e1d88010802b02ac7134011802a00b40088703061e13e436a86b51a150046005801318e200c401686b506a600e401a8d090d46006c5498ba906ce00c401686b500223454149861b006641fc60786e5056a0df40ef81af19ca213c0228cd30a92028c00f81e880672a4c01a8d091a2a0a4c351801b06ce00b43cd8b1905560cd4019837d004a095201ac01b06ce00b43cd8019011e078468a802519ca2c6406986a5066a399412a87b4803734041b38031005a1e6c510801b1a1200640f080cd1a2a2c640698079061e3aba00dc01b0a5e2a4c01686b50f3600d476287c5016500e601d8024806b0d4c68a4031802a342a00dc337007100562d9800b15262ea40f7800b010200b2008c02d0dea1bf40088d151d32005400d8cd2802b0054685803100223454016809700323424009879b008201345c54031802234543158b1880372a4c01a802d0a6214d401e801b00610106549802d0022345400c8d09125600e2018c015006200b466e837d143100f60088d15005a025c0188b9b06fa274201ac02d002234540188013012e03fa00ac02d00220d6c68a40118062004c37c86f5005a194400582b503a2005435a80350bce01047e186d50022014c03d869f007a29da01ac02d006a0056549801318e2002c5d48d0b002a3442020c30f005900462cd85050021) (ReplayFast.packedGroup 6 0x20c3c0058001004200141048003000e003c9548013001244a49ca802315790026002800f0b6608240018007001a0fd4004900c801b001c9548013000a16cc1048003001e00348959129002217bc00e906d004500461c98000801b00042d983930c99002600785b30cc244a2002c005000f004c003835c800b004c00891c90002003c0088005224e009c1a68701003500160008e430d361a4434e8009019a02ec00780110a9600d400280e3223e003400780fd202e010c2a5816d002a393481b905501a203ac92b91210ea6076200ac0011c861a4434e84f11c2e1302004c001018a02fc007801101ba005400c8017224e007c00486b709e2449401480fd1c860d442608069004900a600880132391007e00c803e802f004c00b401980420002006c00d08c1002600481ef003d0056000801523fe1adc02580c500220374007833909e2005c892801901fa0d442608829004b4aa488f80e51ec50066000801123fe472200bc0170001005600080c5002203740078015224e004c00bc35d1f860ad4422921701b1003e009800e802b3c1c5f0400f8016000419e800714f60054954800f0d6a0c7405c81e10bce164c37c81dd03c602146da85b10abe2b0c1ca85d8801f000400a801920da000400880070352005c7208a7b2552037c00784cb0002000c337820d09e209e41fa90fe801f00540f08001002a00640038a7b0556431c0078f5a802b0004003801517d20086006801b8022118200ac0010b6600542f78701069a000400390c90022005c61d81a901c2162c0128e410036119424385a50ff1005600080072192005c19c8e4104f2006c89e8b2f226500460008011002a004c00382fb1876005c27c837f1c821ad4019827907ea44e2008c0010026005417d84f906fe1ad400392a906ba004200ec111157900467b19125002203948908b2f223d00568038000801f0a2c4b740099552153455b400780020c3c0048007056a004c0058f891c922002004d2170001001e00080070d9e04d47e1400780020ad4009800b242e001c0f085ab001247240fc400980021b942c08e0c800f001c2c080010dca0c3c14b80c2800f000415a830f2426040490b80170026002c28286e52392300c0e580c10eee099c00386d501aa24c437d870106d61162003c001056a484c282800b0026485c8e48c030396099c080807b002e1b2c4868007087204ea003c0010d6a1adc1fa80370301000600381e1000e000400e804b0012003c028803d00c2014c0318045009a0a1c0708124801f007400380ad001e023c00082ab01020024048808b00b200f402d804501260054709400f80020aac040800901e20082004c01d000e00042a380b7174a0f945ef8081055606ec0a085af0c0a11a2003c001005a003c00e8007005600a4032805d001200bc064805500820ea41978496805b00740258007005603a401480650dbe000402380090d4601f4005802d0146024438e80530fbe11ac01884ae805700ac00e8001001e00a44108038805f020c0038057005200243518001009e019a015c0070052015c02a809700ba00a400486a300b218840354007805e00a400e853f00560004005835d000e012c02b84f51ff606dc347869d0242014c86b8152805f00a401d8707003a14fc015800100160d740038909005a012c02b8047005e11c412691d7212a041405590231fba05bc022402f9ff60072015c01d00520004007802b1042093c0178039820a00e201dc01d000200ec00780291042029201dc03b005206ec036403b80ae020c01480890002017400486a3005a021c040808b236500c6070804c80530004014808b001200c40078091013900c600486a30052000404180310082185402b80668063012422b803b0c620004007801d0a8a012c02f815705b602840184049800200ec007804880bf011c02b85f522b900ee01480010122022c00e8009020a09741d48497008100a60dd801d0052017c01d810900de0f9202fc02b00ae007402580e900be0004015800b04560d7403b90ea805300a400e404980160d72023c071007a011c00e80c900e600ac000805700160d7403a80291b7a116403c80490a8e0a5a03cc01d009202c406481db00520f5c02081fd15ce03bc4d04075808e007475281db14961552039c01d0096026a038c01d0096026c00e8047021208bc1f2854707ae002c0378695021a0a5c2fa406f803a04fc0c1402d803a0f94752802b027e00b2036c05d0002003c00080950112022c00e806d180a03ea036c00101060024351807f236501760008060808f011c01e8047008201d4004858d00020244045806e80af000405740498a06077c8dd40478002003c04a808b013a0022000c0010039009e0628562803b004c00e805b00c2012402280270092011c02b80410dba1a940458063015e124202bc0470d4a009c02086dd0092022c00e80730122017401e40498b6a0124015805480930184024831306ba03ec00e802700ae009c03581e1064101ae19786e105cd015e04082ab032d01260dd8024803b007400780550016015c00e81e10642003c01380fb00d6022c04a804901660112035c01d03c20c840dd8061004a009c00780fb01060cbc1734057803a078400480470036007402b8025004e01e4035405781761c1c0638908803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34918 : (runProg 6 (evenMask 217) (s34918,get4 s34918 0) p34918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h94 h100 h103 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s34918 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7100,(R u1 Z5 1)⟩,⟨Z961,Z4985,Z961,Z961⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5520 u63 63) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2732,Z5988,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,Z7337,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R (R Z5111 u84 84) u117 117),Z1177,Z1177⟩,⟨Z2141,Z5608,Z2141,Z2141⟩,⟨(R u57 Z2943 57),Z6404,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4424 u100 100),(R Z7691 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5240,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2299,(R (R (R Z5692 u63 63) u100 100) u127 127),Z2299,Z2299⟩,⟨(R u126 Z3301 126),Z6672,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z683,(R (R Z4671 u63 63) u127 127),(R Z7849 u52 52),Z683⟩,⟨(R u80 Z1651 80),Z5424,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z5784 u117 117),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3515,Z6863,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R (R Z7135 u28 28) u52 52),(R u65 Z24 65)⟩,⟨Z1051,(R (R (R Z5001 u63 63) u100 100) u127 127),Z1051,Z1051⟩,⟨Z1931,Z5542,Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z6053,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R (R (R Z4187 u63 63) u84 84) u127 127),Z7567,Z292⟩,⟨Z1217,(R Z5154 u84 84),Z1217,Z1217⟩,⟨Z2189,(R (R Z5631 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6464,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z545,(R Z4488 u100 100),(R Z7734 u28 28),Z545⟩,⟨Z1484,Z5261,Z1484,Z1484⟩,⟨Z2348,Z5715,Z2348,Z2348⟩,⟨Z3335,Z6742,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4730 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5447 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),(R (R Z5816 u63 63) u127 127),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R Z7168 u52 52),(R u1 Z42 1)⟩,⟨(R Z1101 u18 18),(R (R Z5020 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u104 Z1966 104),(R Z5562 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2850 u63 63),Z6104,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4250 u63 63) u127 127),Z7599,(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R (R Z5652 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3071,Z6520,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),Z4562,(R Z7755 u28 28),(R u76 Z592 76)⟩,⟨Z1558,Z5279,Z1558,Z1558⟩,⟨(R u126 Z2388 126),Z5741,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z6772,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z4931,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1746,Z5470,Z1746,Z1746⟩,⟨Z2642,(R (R Z5842 u63 63) u127 127),Z2642,Z2642⟩,⟨Z3617,Z6968,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R (R Z7255 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5055 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R (R Z5586 u63 63) u127 127),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R u104 Z2914 104),Z6224,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4359,(R Z7646 u28 28),(R u65 Z428 65)⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨Z2259,(R Z5669 u100 100),Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6588,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,Z4614,(R Z7785 u52 52),Z644⟩,⟨(R Z1603 u127 127),(R Z5299 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2451 u103 103) u127 127),Z5762,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3445,Z6835,Z3445,Z3445⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4966,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1782,(R (R Z5493 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2664,(R Z5869 u117 117),Z2664,Z2664⟩,⟨Z3665,Z7016,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7110,(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z4989,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1885,(R (R Z5528 u100 100) u117 117),Z1885,Z1885⟩,⟨Z2741,Z6004,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u117 117),(R Z7353 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1194,(R Z5119 u84 84),Z1194,Z1194⟩,⟨Z2159,(R Z5613 u117 117),Z2159,Z2159⟩,⟨(R u57 Z2948 57),(R Z6412 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4434,Z7699,(R u90 Z485 90)⟩,⟨(R u76 Z1430 76),Z5244,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,(R (R (R Z5697 u63 63) u100 100) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3305 126),(R Z6712 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4691 u63 63) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1663 1),(R (R Z5430 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5790,Z2507,Z2507⟩,⟨Z3522,Z6870,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7148,(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),Z5005,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1948 u40 40),(R Z5547 u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2812 126),Z6059,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4208 u100 100),(R Z7578 u28 28),(R Z296 u72 72)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2202,(R (R Z5637 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4506 u100 100),(R (R Z7739 u28 28) u52 52),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1496 u94 94),Z5265,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2358 62),Z5719,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3351,Z6747,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4907 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1712,Z1712⟩,⟨(R u82 Z2596 82),(R (R Z5822 u63 63) u127 127),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3595,Z6897,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3828,(R Z7217 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1108 82),(R (R Z5028 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1990 7),(R Z5568 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6128,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4316,Z7608,(R u7 Z335 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5208,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2240,(R Z5656 u100 100),Z2240,Z2240⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6536 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z609,Z4578,(R (R Z7764 u28 28) u52 52),Z609⟩,⟨Z1574,(R (R Z5284 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u126 Z2394 126),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,(R Z6808 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4935,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1758,Z5474,Z1758,Z1758⟩,⟨Z2647,(R Z5848 u117 117),Z2647,Z2647⟩,⟨Z3632,Z6978,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7262,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z5591 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u104 Z2921 104),Z6245,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z440,(R (R Z4368 u63 63) u127 127),Z7654,Z440⟩,⟨Z1375,Z5228,Z1375,Z1375⟩,⟨Z2271,(R Z5674 u100 100),Z2271,Z2271⟩,⟨(R u62 Z3182 62),Z6608,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z650,Z4624,Z7799,Z650⟩,⟨Z1608,(R Z5307 u117 117),Z1608,Z1608⟩,⟨(R (R Z2475 u40 40) u64 64),Z5768,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3452,(R Z6842 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z918,Z4971,Z918,Z918⟩,⟨Z1790,(R (R Z5502 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2697,Z5878,Z2697,Z2697⟩,⟨Z3672,Z7024,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7120,(R u1 Z16 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4993 u100 100),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1895,Z5532,Z1895,Z1895⟩,⟨Z2772,Z6016,Z2772,Z2772⟩⟩,⟨⟨Z261,(R Z4132 u84 84),(R (R Z7360 u28 28) u52 52),Z261⟩,⟨Z1199,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1199,Z1199⟩,⟨Z2175,Z5619,Z2175,Z2175⟩,⟨(R u121 Z2957 121),Z6428,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4459,Z7712,(R Z517 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5252 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2320,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z2320,Z2320⟩,⟨Z3318,Z6725,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4706 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),Z5434,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2521 57),(R Z5798 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,Z6878,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7154,(R u65 Z32 65)⟩,⟨Z1078,(R (R Z5011 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u104 Z1952 104),Z5551,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2818 126),Z6068,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4218,(R Z7588 u28 28),(R u7 Z305 7)⟩,⟨(R u57 Z1251 57),(R (R Z5174 u84 84) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,(R (R Z5642 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u57 Z3033 57),(R Z6496 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4516,(R Z7745 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u62 Z1509 62),Z5269,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2365 62),(R Z5728 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z6756,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4923,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1726,Z5457,Z1726,Z1726⟩,⟨(R Z2607 u122 122),(R (R Z5831 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3608,Z6910,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,Z7232,(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5035 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5573 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6184,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4332,Z7619,(R u1 Z389 1)⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨Z2244,(R Z5661 u100 100),Z2244,Z2244⟩,⟨(R Z3118 u122 122),(R Z6548 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z621,(R (R Z4588 u63 63) u127 127),Z7769,Z621⟩,⟨Z1580,Z5289,Z1580,Z1580⟩,⟨Z2412,Z5753,Z2412,Z2412⟩,⟨Z3422,Z6817,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R Z4954 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R (R Z5480 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,Z5855,Z2655,Z2655⟩,⟨Z3644,(R Z6992 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R Z7276 u52 52),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2926,Z6260,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z467 76),Z4392,Z7674,(R u76 Z467 76)⟩,⟨Z1385,Z5232,Z1385,Z1385⟩,⟨(R u76 Z2278 76),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6628,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z658,(R (R Z4647 u63 63) u127 127),(R Z7813 u52 52),Z658⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5311 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R Z5773 u63 63) u127 127),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3498,(R Z6847 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z932,Z4977,Z932,Z932⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5509 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2716 u84 84) u100 100),Z5930,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3684,Z7045,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7129 u28 28),(R u65 Z20 65)⟩,⟨Z1044,(R Z4997 u100 100),Z1044,Z1044⟩,⟨(R (R Z1920 u103 103) u117 117),Z5536,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u62 Z2781 62),Z6032,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R Z4171 u84 84),Z7377,Z270⟩,⟨Z1205,(R Z5148 u84 84),Z1205,Z1205⟩,⟨(R Z2185 u122 122),Z5625,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4470 u100 100),Z7719,(R u76 Z525 76)⟩,⟨Z1461,(R (R (R Z5257 u63 63) u100 100) u127 127),Z1461,Z1461⟩,⟨Z2344,Z5709,Z2344,Z2344⟩,⟨Z3323,Z6737,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5443 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z6888,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,Z7160,(R u1 Z36 1)⟩,⟨Z1090,Z5015,Z1090,Z1090⟩,⟨(R u104 Z1961 104),Z5557,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2831,Z6087,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z316 7),(R Z4240 u117 117),(R Z7593 u28 28),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5179 u84 84) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2223,(R Z5648 u117 117),Z2223,Z2223⟩,⟨(R u121 Z3048 121),Z6508,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4548,(R Z7750 u28 28),(R u76 Z588 76)⟩,⟨(R u62 Z1520 62),Z5274,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),Z5736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z6761,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4927,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨Z2632,(R (R Z5836 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3613,Z6923,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7250 u28 28),Z88⟩,⟨(R u7 Z1132 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5580 u63 63) u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6200,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4343,(R Z7628 u52 52),(R u65 Z418 65)⟩,⟨Z1360,Z5219,Z1360,Z1360⟩,⟨Z2250,(R Z5665 u100 100),Z2250,Z2250⟩,⟨(R Z3123 u122 122),(R Z6568 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z631,Z4602,Z7778,Z631⟩,⟨Z1591,Z5293,Z1591,Z1591⟩,⟨Z2428,Z5758,Z2428,Z2428⟩,⟨Z3428,Z6823,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z856 65),Z4958,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,Z5488,Z1766,Z1766⟩,⟨Z2660,Z5860,Z2660,Z2660⟩,⟨Z3651,(R Z6998 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4056,Z7325,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5096 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2938 57),Z6280,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z473,Z4416,(R Z7683 u52 52),Z473⟩,⟨Z1391,Z5236,Z1391,Z1391⟩,⟨(R u76 Z2287 76),(R Z5685 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),Z6652,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4660 u117 117),Z7827,(R Z675 u16 16)⟩,⟨Z1641,Z5420,Z1641,Z1641⟩,⟨(R u104 Z2488 104),(R (R Z5778 u63 63) u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3505,(R Z6854 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z943,Z4981,Z943,Z943⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨Z2723,Z5964,Z2723,Z2723⟩,⟨Z3712,Z7060,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7101,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z4986,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z5523 u100 100),Z1871,Z1871⟩,⟨Z2735,(R Z5992 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4086,Z7339,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5113 u84 84),Z1182,Z1182⟩,⟨Z2147,Z5610,Z2147,Z2147⟩,⟨(R u57 Z2945 57),Z6408,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4428,(R Z7693 u28 28),(R u76 Z481 76)⟩,⟨(R u90 Z1424 90),Z5241,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,(R (R Z5694 u100 100) u117 117),Z2304,Z2304⟩,⟨(R u126 Z3302 126),Z6692,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z685,(R (R Z4672 u63 63) u127 127),(R Z7851 u52 52),Z685⟩,⟨(R u80 Z1652 80),Z5425,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u104 Z2497 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3517,Z6865,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7138,(R u65 Z25 65)⟩,⟨Z1054,Z5002,Z1054,Z1054⟩,⟨Z1934,Z5543,Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z6055,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,Z4200,(R Z7568 u28 28),Z293⟩,⟨Z1223,(R Z5155 u84 84),Z1223,Z1223⟩,⟨Z2194,Z5632,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6468,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4494 u100 100),(R Z7735 u28 28),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1485,Z5262,Z1485,Z1485⟩,⟨(R u62 Z2351 62),(R (R Z5716 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z6744,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4731 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5448 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u18 18) u52 52),Z5817,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R Z7170 u52 52),(R u1 Z44 1)⟩,⟨(R Z1102 u18 18),Z5021,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1968,Z5564,Z1968,Z1968⟩,⟨(R Z2851 u63 63),Z6108,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4251 u63 63) u127 127),(R Z7603 u52 52),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5190 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,(R Z5653 u100 100),Z2237,Z2237⟩,⟨(R (R Z3092 u52 52) u64 64),Z6524,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4564,(R Z7756 u28 28),(R u76 Z596 76)⟩,⟨Z1559,(R Z5281 u117 117),Z1559,Z1559⟩,⟨(R u126 Z2390 126),(R (R Z5742 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z6773,Z3385,Z3385⟩⟩,⟨⟨Z811,Z4932,Z811,Z811⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨Z2643,(R Z5843 u117 117),Z2643,Z2643⟩,⟨Z3618,(R Z6972 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z7258,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5587 u100 100),Z2083,Z2083⟩,⟨(R u104 Z2916 104),(R Z6228 u52 52),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R Z7648 u28 28),(R u65 Z430 65)⟩,⟨Z1372,Z5225,Z1372,Z1372⟩,⟨(R Z2264 u12 12),(R Z5670 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6592,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z646,(R (R Z4618 u63 63) u127 127),Z7791,Z646⟩,⟨(R Z1604 u127 127),Z5300,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z5764 u117 117),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3446,(R Z6839 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4967 u100 100),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨Z2665,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2665,Z2665⟩,⟨Z3668,Z7018,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,Z7112,(R u1 Z13 1)⟩,⟨Z969,(R (R Z4990 u63 63) u127 127),Z969,Z969⟩,⟨Z1888,(R Z5529 u100 100),Z1888,Z1888⟩,⟨Z2743,Z6005,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4111,(R Z7356 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,(R Z5120 u84 84),Z1195,Z1195⟩,⟨Z2164,Z5614,Z2164,Z2164⟩,⟨(R u121 Z2954 121),Z6416,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4440,(R Z7703 u52 52),Z493⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5245,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2313,(R (R (R Z5701 u63 63) u100 100) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3306 126),Z6713,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z696,(R (R Z4692 u63 63) u127 127),Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5431 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z5792 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z6871,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,(R Z7150 u52 52),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z5006,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1949,Z5548,Z1949,Z1949⟩,⟨(R u126 Z2813 126),Z6060,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z297 u72 72),Z4212,Z7582,(R Z297 u72 72)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5165 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2207,Z5638,Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z6488 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7740 u28 28),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1497 u94 94),Z5266,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2360 62),(R (R Z5724 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z4908 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1713,Z5454,Z1713,Z1713⟩,⟨(R u82 Z2599 82),(R Z5824 u117 117),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3596,Z6898,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,Z7220,(R u65 Z65 65)⟩,⟨(R u82 Z1109 82),Z5029,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1992 7),Z5569,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6136,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4319,Z7614,(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5209,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2241,(R Z5657 u100 100),Z2241,Z2241⟩,⟨Z3102,(R Z6544 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z615,Z4582,(R Z7765 u28 28),Z615⟩,⟨(R Z1577 u63 63),Z5285,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,Z5750,Z2401,Z2401⟩,⟨Z3412,Z6811,Z3412,Z3412⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4936 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1759 u100 100),Z5475,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2648,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2648,Z2648⟩,⟨Z3633,Z6979,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7265,Z141⟩,⟨(R u7 Z1149 7),(R Z5066 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5592 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2922,Z6248,Z2922,Z2922⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4372,Z7657,(R (R Z461 u12 12) u26 26)⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨(R u76 Z2272 76),(R (R Z5676 u100 100) u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3191 62),Z6616,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z651,Z4632,Z7800,Z651⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5308 u117 117),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5770 u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3454,(R Z6844 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z919,Z4972,Z919,Z919⟩,⟨Z1791,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1791,Z1791⟩,⟨Z2703,Z5890,Z2703,Z2703⟩,⟨Z3674,(R Z7025 u52 52),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7121,(R u1 Z17 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z4994 u100 100),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1897,Z5533,Z1897,Z1897⟩,⟨(R u62 Z2774 62),Z6020,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z267,(R Z4154 u84 84),(R Z7361 u28 28),Z267⟩,⟨Z1200,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z1200,Z1200⟩,⟨Z2177,(R Z5621 u117 117),Z2177,Z2177⟩,⟨(R u121 Z2958 121),Z6436,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4464,Z7714,(R Z518 u12 12)⟩,⟨Z1447,(R (R Z5254 u100 100) u117 117),Z1447,Z1447⟩,⟨Z2334,(R Z5705 u100 100),Z2334,Z2334⟩,⟨Z3319,Z6727,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4707 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),Z5436,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z5799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z6879 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7155,(R u65 Z33 65)⟩,⟨Z1079,Z5012,Z1079,Z1079⟩,⟨(R u104 Z1953 104),Z5553,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2825,Z6076,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4223,(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2217,(R Z5643 u117 117),Z2217,Z2217⟩,⟨(R u57 Z3034 57),Z6497,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4524,(R (R Z7746 u28 28) u52 52),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u62 Z1510 62),Z5270,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),(R (R Z5731 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z6757,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z787 80),Z4924,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1729,Z5458,Z1729,Z1729⟩,⟨Z2613,(R Z5832 u117 117),Z2613,Z2613⟩,⟨Z3609,Z6911,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3835,Z7242,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1121 82),Z5036,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1997 7),Z5575,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2882,Z6188,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z392 1),Z4334,Z7620,(R u1 Z392 1)⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨Z2245,(R (R (R Z5662 u63 63) u100 100) u127 127),Z2245,Z2245⟩,⟨(R Z3119 u122 122),(R Z6556 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z623,Z4590,Z7770,Z623⟩,⟨Z1581,Z5290,Z1581,Z1581⟩,⟨Z2423,Z5754,Z2423,Z2423⟩,⟨Z3424,(R Z6819 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),Z4955,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5481,Z1763,Z1763⟩,⟨Z2657,(R Z5857 u117 117),Z2657,Z2657⟩,⟨Z3645,(R Z6994 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,Z3878,(R Z7288 u52 52),Z164⟩,⟨(R u71 Z1165 71),(R Z5071 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5598,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2935 57),Z6264,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4400,Z7675,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨Z2280,(R Z5681 u100 100),Z2280,Z2280⟩,⟨(R u126 Z3195 126),Z6632,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z659,(R (R Z4648 u63 63) u127 127),Z7814,Z659⟩,⟨Z1637,(R (R Z5312 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u104 Z2482 104),Z5774,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3500,Z6849,Z3500,Z3500⟩⟩,⟨⟨Z938,(R (R Z4978 u63 63) u127 127),Z938,Z938⟩,⟨(R Z1815 u100 100),Z5510,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5942,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3707,Z7046,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7130 u28 28),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z4998 u100 100) u117 117),Z1046,Z1046⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5538 u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u62 Z2783 62),Z6036,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z271,(R (R Z4176 u84 84) u117 117),Z7384,Z271⟩,⟨Z1207,(R Z5149 u84 84),Z1207,Z1207⟩,⟨(R Z2186 u122 122),Z5626,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4478 u100 100),(R Z7721 u52 52),(R u76 Z526 76)⟩,⟨Z1469,Z5258,Z1469,Z1469⟩,⟨Z2345,Z5710,Z2345,Z2345⟩,⟨Z3324,(R Z6738 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5444 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z6889,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R Z7161 u52 52),(R u1 Z37 1)⟩,⟨(R Z1097 u18 18),(R Z5017 u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u104 Z1962 104),(R (R Z5558 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2837,Z6092,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),Z4244,(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2224,Z2224⟩,⟨(R u121 Z3058 121),Z6512,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4551 u63 63) u127 127),(R Z7751 u28 28),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1521 u26 26),Z5275,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u126 Z2382 126),(R (R Z5737 u63 63) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,(R Z6762 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4928,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1736,Z5466,Z1736,Z1736⟩,⟨(R Z2634 u52 52),(R (R Z5837 u63 63) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R Z7251 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5043 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R Z5582 u117 117),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u104 Z2910 104),Z6204,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4344,(R Z7633 u28 28),(R u65 Z421 65)⟩,⟨Z1361,(R (R Z5221 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2253,(R Z5666 u100 100),Z2253,Z2253⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨Z632,Z4603,Z7779,Z632⟩,⟨Z1600,(R Z5294 u117 117),Z1600,Z1600⟩,⟨Z2440,Z5759,Z2440,Z2440⟩,⟨Z3430,(R Z6829 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4959,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨Z2661,(R (R Z5861 u63 63) u127 127),Z2661,Z2661⟩,⟨Z3656,(R (R Z6999 u28 28) u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z4064,Z7326,Z194⟩,⟨(R u71 Z1172 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5604 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z6284,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4418 u63 63) u127 127),(R Z7688 u28 28),(R u90 Z476 90)⟩,⟨Z1392,Z5237,Z1392,Z1392⟩,⟨(R Z2289 u100 100),(R (R (R Z5686 u63 63) u100 100) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3202 126),Z6660,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z676 u16 16),Z4663,(R Z7828 u52 52),(R Z676 u16 16)⟩,⟨(R u80 Z1642 80),Z5421,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u104 (R u80 Z2489 80) 104),(R Z5779 u117 117),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3506,Z6856,Z3506,Z3506⟩⟩,⟨⟨Z954,Z4982,Z954,Z954⟩,⟨Z1822,(R Z5517 u117 117),Z1822,Z1822⟩,⟨Z2726,Z5968,Z2726,Z2726⟩,⟨Z3713,Z7062,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7104,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z4987 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,(R Z5524 u100 100),Z1876,Z1876⟩,⟨Z2738,Z5996,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4088,(R Z7343 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1189,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1189,Z1189⟩,⟨Z2151,Z5611,Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z6409 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4430,(R (R Z7695 u28 28) u52 52),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u76 Z1426 76),Z5242,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2306,(R Z5695 u100 100),Z2306,Z2306⟩,⟨(R u126 Z3303 126),(R Z6704 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z687,Z4674,Z687,Z687⟩,⟨(R Z1654 u94 94),Z5426,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u104 (R u80 Z2498 80) 104),(R (R Z5787 u63 63) u127 127),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3519,Z6866,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7139,(R u65 Z26 65)⟩,⟨Z1060,Z5003,Z1060,Z1060⟩,⟨Z1943,Z5544,Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z6056,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4204,Z7572,(R Z294 u72 72)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2196,(R Z5634 u117 117),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6472,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4498 u100 100) u117 117),(R Z7737 u28 28),(R u76 Z574 76)⟩,⟨Z1487,Z5263,Z1487,Z1487⟩,⟨(R u62 Z2354 62),Z5717,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,Z6745,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4732 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5451 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z5819 u117 117),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R Z7172 u52 52),(R u65 Z62 65)⟩,⟨(R u82 Z1103 82),Z5023,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1969,(R (R Z5565 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2858,Z6120,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4252 u63 63) u127 127),Z7605,(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2238,(R Z5654 u100 100),Z2238,Z2238⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6528 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4570,(R (R Z7757 u28 28) u52 52),Z599⟩,⟨Z1564,Z5282,Z1564,Z1564⟩,⟨(R u126 Z2391 126),(R (R Z5746 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z6775,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R Z4933 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R Z5472 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2645,(R (R Z5846 u63 63) u127 127),Z2645,Z2645⟩,⟨Z3619,Z6974,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7259,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5059 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5588 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2917,Z6232,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R Z7649 u28 28),(R u65 Z431 65)⟩,⟨Z1373,Z5226,Z1373,Z1373⟩,⟨(R Z2266 u12 12),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6596 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4619 u63 63) u127 127),(R Z7792 u52 52),Z647⟩,⟨(R Z1605 u127 127),Z5301,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2453 u103 103) u127 127),Z5766,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3447,(R Z6840 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4969,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1788,(R Z5495 u117 117),Z1788,Z1788⟩,⟨Z2693,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2693,Z2693⟩,⟨Z3670,(R Z7020 u52 52),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,Z7114,(R u1 Z14 1)⟩,⟨Z976,(R Z4991 u100 100),Z976,Z976⟩,⟨Z1893,(R Z5530 u100 100),Z1893,Z1893⟩,⟨Z2744,Z6007,Z2744,Z2744⟩⟩,⟨⟨Z247,(R (R Z4119 u63 63) u127 127),(R Z7358 u28 28),Z247⟩,⟨Z1196,(R Z5125 u84 84),Z1196,Z1196⟩,⟨Z2171,(R (R Z5616 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z6420,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4444,Z7705,(R Z514 u12 12)⟩,⟨(R u90 Z1433 90),(R (R Z5246 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2316,(R (R Z5702 u100 100) u117 117),Z2316,Z2316⟩,⟨(R Z3315 u127 127),(R Z6721 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4696 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1668 1),Z5432,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R (R Z5795 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z6872 u52 52),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7151,(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),(R Z5008 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1950 u40 40),Z5549,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2815 126),(R Z6063 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,Z4214,Z7585,Z298⟩,⟨(R u57 Z1248 57),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z5639 u117 117),Z2208,Z2208⟩,⟨(R u57 Z3022 57),Z6492,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R Z4511 u63 63) u100 100) u127 127),(R Z7741 u28 28),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1498 u94 94),(R (R Z5267 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2362 62),Z5725,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z6751,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4917 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5455,Z1723,Z1723⟩,⟨(R u82 Z2602 82),(R (R Z5827 u63 63) u127 127),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3603,(R Z6899 u52 52),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7221,(R u65 Z66 65)⟩,⟨(R u82 Z1114 82),Z5030,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1993 7),Z5570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6148,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4324 u100 100),Z7615,(R u7 Z340 7)⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨Z2242,(R (R Z5659 u100 100) u117 117),Z2242,Z2242⟩,⟨Z3105,(R Z6545 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z618,Z4584,(R Z7767 u28 28),Z618⟩,⟨(R Z1578 u63 63),Z5286,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2402,(R (R Z5751 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3413,Z6812,Z3413,Z3413⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4952,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1760 u100 100),(R Z5477 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,(R (R Z5851 u63 63) u127 127),Z2649,Z2649⟩,⟨Z3641,(R Z6982 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z7268,Z160⟩,⟨(R u71 Z1158 71),(R Z5067 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R (R Z5594 u100 100) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2923 104),Z6252,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4374 u100 100),(R Z7658 u52 52),(R Z462 u12 12)⟩,⟨Z1378,Z5230,Z1378,Z1378⟩,⟨Z2274,(R Z5677 u100 100),Z2274,Z2274⟩,⟨(R u62 Z3192 62),Z6620,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z652,(R Z4636 u117 117),(R Z7801 u52 52),Z652⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z5771,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3456,(R Z6845 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z922,Z4973,Z922,Z922⟩,⟨Z1805,(R (R Z5507 u63 63) u127 127),Z1805,Z1805⟩,⟨(R Z2713 u100 100),Z5906,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3675,(R Z7032 u52 52),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7122,(R u1 Z18 1)⟩,⟨Z1023,(R Z4995 u100 100),Z1023,Z1023⟩,⟨Z1902,Z5534,Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z6024 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,(R Z4162 u84 84),Z7363,Z268⟩,⟨Z1201,(R (R Z5144 u84 84) u117 117),Z1201,Z1201⟩,⟨Z2180,Z5623,Z2180,Z2180⟩,⟨(R u121 Z2959 121),Z6440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z519,(R (R Z4467 u63 63) u127 127),Z7715,Z519⟩,⟨Z1450,(R Z5255 u100 100),Z1450,Z1450⟩,⟨Z2336,(R (R (R Z5706 u63 63) u100 100) u127 127),Z2336,Z2336⟩,⟨Z3321,Z6731,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),(R Z4712 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5437,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5800,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z6884,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7156 u52 52),(R u65 Z34 65)⟩,⟨Z1080,Z5013,Z1080,Z1080⟩,⟨(R u104 Z1954 104),(R Z5555 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2826,Z6079,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),Z4228,(R Z7590 u28 28),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2220,(R (R Z5646 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4528,(R Z7747 u28 28),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 Z1515 62),Z5271,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2368 62),Z5732,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z6758,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4925 u100 100),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1732,Z5461,Z1732,Z1732⟩,⟨Z2626,(R Z5833 u117 117),Z2626,Z2626⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7248 u28 28),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z5038 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1998 u40 40),(R (R Z5576 u63 63) u127 127),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6192,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4336,(R Z7621 u52 52),(R u1 Z398 1)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2247,(R Z5663 u100 100),Z2247,Z2247⟩,⟨(R Z3120 u122 122),(R Z6560 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z625,Z4594,Z7772,Z625⟩,⟨Z1582,(R (R Z5291 u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2425 u63 63),Z5755,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3425,Z6821,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z853 65),Z4956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),Z5482,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2658,(R Z5858 u117 117),Z2658,Z2658⟩,⟨Z3647,(R Z6995 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,(R Z7322 u28 28),(R Z165 u12 12)⟩,⟨(R u71 Z1167 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z5600,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2936 57),Z6268,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4408 u117 117),(R Z7676 u52 52),(R u76 Z470 76)⟩,⟨Z1389,(R (R Z5234 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u76 Z2281 76),(R (R Z5683 u100 100) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z660,Z4652,(R Z7815 u52 52),Z660⟩,⟨(R u80 Z1638 80),Z5418,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u104 Z2485 104),(R Z5775 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,Z6850,Z3501,Z3501⟩⟩,⟨⟨Z940,(R Z4979 u100 100),Z940,Z940⟩,⟨(R (R Z1816 u100 100) u103 103),Z5511,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R Z2718 u84 84) u100 100),Z5956,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3708,Z7047,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7131 u28 28),(R u65 Z22 65)⟩,⟨Z1047,(R Z4999 u100 100),Z1047,Z1047⟩,⟨(R (R Z1923 u103 103) u117 117),Z5540,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 Z2786 62),Z6040,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z272,(R Z4182 u84 84),(R Z7386 u52 52),Z272⟩,⟨Z1210,(R Z5150 u84 84),Z1210,Z1210⟩,⟨(R Z2187 u122 122),(R Z5628 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4482 u100 100),Z7727,(R u76 Z529 76)⟩,⟨Z1470,Z5259,Z1470,Z1470⟩,⟨Z2346,Z5711,Z2346,Z2346⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4727 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1698 65),(R Z5445 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z5812 u117 117),Z2560,Z2560⟩,⟨Z3547,Z6890,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z7162,(R u1 Z39 1)⟩,⟨(R Z1098 u18 18),Z5018,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u104 Z1963 104),Z5559,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2838,(R Z6095 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R (R Z7595 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z5650,Z2230,Z2230⟩,⟨(R u121 Z3059 121),Z6517,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4554,(R (R Z7752 u28 28) u52 52),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1553,(R (R Z5276 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R Z5739 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z6766,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z800 80),Z4929,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1743,Z5467,Z1743,Z1743⟩,⟨(R Z2635 u52 52),Z5838,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7253 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5046 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨Z2911,Z6208,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),Z4347,Z7637,(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5222,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z5667 u100 100),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6576,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z635,(R Z4608 u117 117),(R Z7780 u52 52),Z635⟩,⟨(R Z1601 u127 127),Z5295,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z5760 u63 63) u127 127),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3441,Z6832,Z3441,Z3441⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4960,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1777,Z5491,Z1777,Z1777⟩,⟨Z2662,(R (R Z5862 u63 63) u127 127),Z2662,Z2662⟩,⟨Z3661,Z7002,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4072,Z7329,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5102 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5605,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),(R Z6288 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4419 u63 63) u127 127),(R Z7689 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1393,Z5238,Z1393,Z1393⟩,⟨Z2295,(R (R Z5689 u100 100) u117 117),Z2295,Z2295⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4666,(R Z7830 u52 52),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),Z5422,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2490 80),(R (R Z5782 u63 63) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3510,Z6857,Z3510,Z3510⟩⟩,⟨⟨Z956,Z4983,Z956,Z956⟩,⟨Z1827,Z5518,Z1827,Z1827⟩,⟨Z2729,Z5980,Z2729,Z2729⟩,⟨Z3716,(R Z7097 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R Z7105 u52 52),(R u1 Z10 1)⟩,⟨(R Z967 u84 84),Z4988,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,(R Z5526 u100 100),Z1879,Z1879⟩,⟨Z2740,Z6000,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,Z7347,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R Z5117 u84 84),Z1193,Z1193⟩,⟨Z2157,Z5612,Z2157,Z2157⟩,⟨(R u57 Z2947 57),(R Z6411 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4432,(R Z7696 u28 28),(R u90 Z483 90)⟩,⟨Z1427,(R Z5243 u117 117),Z1427,Z1427⟩,⟨Z2308,(R Z5696 u100 100),Z2308,Z2308⟩,⟨(R u126 Z3304 126),Z6708,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4680 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1659,(R Z5427 u117 117),Z1659,Z1659⟩,⟨(R u104 (R u80 Z2500 80) 104),(R (R Z5788 u63 63) u127 127),(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3521,(R Z6867 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,Z7146,(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),Z5004,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1945 u40 40),Z5545,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2809 126),Z6057,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4206 u100 100),Z7575,(R Z295 u72 72)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5158 u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2198,Z5635,Z2198,Z2198⟩,⟨Z3018,Z6480,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4500 u100 100) u117 117),(R Z7738 u28 28),(R u76 Z576 76)⟩,⟨(R Z1495 u94 94),(R Z5264 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2356 62),Z5718,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6746 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z4904 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5452 u100 100),Z1706,Z1706⟩,⟨(R (R Z2586 u18 18) u52 52),Z5821,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,Z7182,(R u65 Z63 65)⟩,⟨Z1105,(R Z5025 u117 117),Z1105,Z1105⟩,⟨Z1975,Z5566,Z1975,Z1975⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6124,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4313,Z7606,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2239,(R Z5655 u100 100),Z2239,Z2239⟩,⟨(R (R Z3094 u28 28) u64 64),Z6532,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R Z4576 u117 117),(R Z7763 u28 28),Z606⟩,⟨Z1565,Z5283,Z1565,Z1565⟩,⟨(R u126 Z2393 126),(R Z5747 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z6806,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z827 1),Z4934,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,Z5473,Z1757,Z1757⟩,⟨Z2646,(R Z5847 u117 117),Z2646,Z2646⟩,⟨Z3620,Z6976,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7261,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5060 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5589 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2920 104),Z6244,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z436,(R (R Z4367 u63 63) u127 127),(R (R Z7650 u28 28) u52 52),Z436⟩,⟨Z1374,Z5227,Z1374,Z1374⟩,⟨Z2269,(R Z5673 u100 100),Z2269,Z2269⟩,⟨(R u62 Z3181 62),Z6600,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z649,(R (R Z4620 u63 63) u127 127),(R Z7796 u52 52),Z649⟩,⟨Z1606,(R (R Z5302 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2454,(R (R Z5767 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3451,(R Z6841 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z917,Z4970,Z917,Z917⟩,⟨Z1789,(R (R Z5498 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2694,(R (R Z5872 u63 63) u127 127),Z2694,Z2694⟩,⟨Z3671,Z7023,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R Z7118 u28 28),(R u1 Z15 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4992 u100 100),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1894,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1894,Z1894⟩,⟨Z2745,Z6008,Z2745,Z2745⟩⟩,⟨⟨Z259,(R (R Z4120 u63 63) u127 127),(R Z7359 u28 28),Z259⟩,⟨Z1197,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1197,Z1197⟩,⟨Z2173,Z5618,Z2173,Z2173⟩,⟨(R u121 Z2956 121),Z6424,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4456 u117 117),Z7708,(R Z515 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5247 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2318,(R (R Z5703 u100 100) u117 117),Z2318,Z2318⟩,⟨Z3317,Z6724,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z5796,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z6873,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7152,(R u65 Z31 65)⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨(R u104 Z1951 104),(R (R Z5550 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2816 126),(R Z6064 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4216,Z7587,(R u7 Z304 7)⟩,⟨(R u57 Z1250 57),(R Z5172 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2210,Z5640,Z2210,Z2210⟩,⟨(R u57 Z3032 57),(R Z6493 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4512 u63 63) u100 100) u127 127),(R Z7744 u28 28),(R u76 Z582 76)⟩,⟨(R u62 Z1504 62),Z5268,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2364 62),Z5726,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,(R Z6754 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),Z4922,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5456,Z1724,Z1724⟩,⟨(R u82 Z2605 82),(R Z5828 u117 117),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3606,Z6900,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3832,(R Z7228 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1115 82),(R Z5032 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1995 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6172,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4328,(R Z7616 u52 52),Z387⟩,⟨Z1352,Z5212,Z1352,Z1352⟩,⟨Z2243,(R Z5660 u100 100),Z2243,Z2243⟩,⟨Z3117,(R Z6547 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z620,(R (R Z4587 u63 63) u127 127),(R (R Z7768 u28 28) u52 52),Z620⟩,⟨(R Z1579 u63 63),(R Z5288 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,(R (R Z5752 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3415,Z6814,Z3415,Z3415⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4953,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1761 u100 100),Z5479,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2652,(R (R Z5852 u63 63) u127 127),Z2652,Z2652⟩,⟨Z3642,Z6986,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,Z7274,(R Z162 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5068 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z5596 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2924 104),(R Z6256 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4376 u100 100),Z7669,(R (R Z464 u12 12) u26 26)⟩,⟨Z1384,(R Z5231 u117 117),Z1384,Z1384⟩,⟨(R u76 Z2275 76),(R Z5678 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3193 62),(R Z6624 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z657,(R (R Z4646 u63 63) u127 127),Z7812,Z657⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5310,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z5772,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3458,(R (R Z6846 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z4975 u117 117),Z926,Z926⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5508 u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2715 u84 84) u100 100),Z5918,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3677,(R Z7043 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7128 u28 28),(R u65 Z19 65)⟩,⟨Z1032,(R Z4996 u100 100),Z1032,Z1032⟩,⟨(R Z1919 u103 103),Z5535,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 Z2780 62),Z6028,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,(R Z4167 u84 84),Z7364,Z269⟩,⟨Z1203,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1203,Z1203⟩,⟨(R Z2183 u122 122),(R (R Z5624 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2960 121),(R Z6444 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4468 u63 63) u127 127),(R Z7716 u52 52),(R u76 Z523 76)⟩,⟨Z1459,(R Z5256 u100 100),Z1459,Z1459⟩,⟨Z2342,(R (R (R Z5707 u63 63) u100 100) u127 127),Z2342,Z2342⟩,⟨Z3322,Z6735,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z6885,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7159,Z35⟩,⟨Z1086,Z5014,Z1086,Z1086⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,⟨Z2828,Z6080,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z4230,(R Z7591 u28 28),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2222,(R Z5647 u117 117),Z2222,Z2222⟩,⟨(R u121 Z3047 121),Z6504,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4540 u117 117),(R Z7748 u28 28),(R u76 Z587 76)⟩,⟨(R u62 Z1516 62),(R Z5273 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2377 126),(R Z5734 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z6760,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4926,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1734,(R (R Z5463 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2631,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2631,Z2631⟩,⟨Z3611,(R Z6922 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3858,(R Z7249 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z5039,Z1129,Z1129⟩,⟨(R u104 Z2070 104),(R Z5577 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6196 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,Z7622,(R u65 Z415 65)⟩,⟨Z1359,(R Z5218 u117 117),Z1359,Z1359⟩,⟨Z2248,(R Z5664 u100 100),Z2248,Z2248⟩,⟨(R Z3121 u122 122),(R (R Z6564 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z628,Z4600,Z7776,Z628⟩,⟨Z1590,Z5292,Z1590,Z1590⟩,⟨(R Z2427 u63 63),(R Z5757 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3427,Z6822,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),Z4957,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R Z5487 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2659,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2659,Z2659⟩,⟨Z3649,(R Z6997 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,Z7324,(R Z166 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5088 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z5601,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2937 57),Z6272,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4411,Z7677,(R u90 Z472 90)⟩,⟨Z1390,(R Z5235 u100 100),Z1390,Z1390⟩,⟨(R u76 Z2284 76),(R Z5684 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3198 126),(R Z6648 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z669,Z4654,(R Z7821 u52 52),Z669⟩,⟨(R u80 Z1640 80),(R Z5419 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2487 80),Z5777,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3503,Z6852,Z3503,Z3503⟩⟩,⟨⟨Z942,Z4980,Z942,Z942⟩,⟨(R Z1817 u103 103),Z5514,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2722,Z5960,Z2722,Z2722⟩,⟨Z3710,Z7049,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7133 u28 28),(R u65 Z23 65)⟩,⟨Z1049,(R Z5000 u100 100),Z1049,Z1049⟩,⟨Z1924,(R (R Z5541 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2787 62),Z6052,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z290,(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7393 u52 52),Z290⟩,⟨Z1212,(R (R Z5153 u84 84) u117 117),Z1212,Z1212⟩,⟨(R Z2188 u122 122),Z5630,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6460,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z535,(R Z4486 u100 100),(R Z7733 u28 28),Z535⟩,⟨Z1472,Z5260,Z1472,Z1472⟩,⟨Z2347,(R Z5713 u117 117),Z2347,Z2347⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4729 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1700 65),(R Z5446 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2566,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2566,Z2566⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7167,(R u1 Z40 1)⟩,⟨Z1100,Z5019,Z1100,Z1100⟩,⟨(R u104 Z1965 104),Z5560,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2848,Z6100,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4249 u63 63) u127 127),(R Z7596 u28 28),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R Z5187 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R (R Z5651 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u121 Z3060 121),Z6519,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4560,(R Z7753 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1554,Z5278,Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z5740,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z6769 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4930,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1744,Z5468,Z1744,Z1744⟩,⟨(R Z2637 u52 52),(R Z5839 u117 117),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,Z6965,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R Z7254 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R (R Z5585 u63 63) u127 127),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u104 Z2912 104),Z6212,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4356 u117 117),(R Z7644 u28 28),(R u65 Z424 65)⟩,⟨Z1368,(R Z5223 u100 100),Z1368,Z1368⟩,⟨Z2256,(R (R Z5668 u100 100) u117 117),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6580,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,Z4610,Z7783,Z641⟩,⟨(R Z1602 u127 127),(R (R Z5297 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2449 u103 103),Z5761,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3443,Z6833,Z3443,Z3443⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4965 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1779,Z5492,Z1779,Z1779⟩,⟨Z2663,(R (R Z5868 u63 63) u127 127),Z2663,Z2663⟩,⟨Z3663,Z7003,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,(R Z7333 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5107 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R (R Z5607 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u57 Z2942 57),Z6292,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4420 u63 63) u127 127),(R Z7690 u28 28),(R u76 Z479 76)⟩,⟨(R u90 Z1421 90),Z5239,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2297,(R Z5691 u100 100),Z2297,Z2297⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6668 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4670 u63 63) u127 127),(R Z7838 u52 52),(R u80 Z680 80)⟩,⟨Z1650,Z5423,Z1650,Z1650⟩,⟨(R u104 Z2491 104),(R Z5783 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3512,Z6862,Z3512,Z3512⟩⟩,⟨⟨Z958,Z4984,Z958,Z958⟩,⟨Z1833,Z5519,Z1833,Z1833⟩,⟨Z2731,Z5984,Z2731,Z2731⟩,⟨Z3719,Z7099,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34918 ok34918)
