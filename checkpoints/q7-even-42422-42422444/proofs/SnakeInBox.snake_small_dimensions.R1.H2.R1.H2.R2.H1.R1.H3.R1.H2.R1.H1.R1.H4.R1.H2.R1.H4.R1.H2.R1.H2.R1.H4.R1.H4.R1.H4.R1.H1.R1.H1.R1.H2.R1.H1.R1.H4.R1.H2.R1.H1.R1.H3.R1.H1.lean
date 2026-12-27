import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457347) (lf 1044957173300052048) (lf 57349)) (node (lf 10805829789) (lf 8412490002516081475612) (lf 10805829789) (lf 10805829789)) (node (lf 118211393151171) (lf 8634058116775067467840) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 7305577262904345001996) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 15772016811) (lf 12214255656) (lf 15772016811) (lf 15772016811)) (node (lf 123159329751184) (lf 123159932829786) (lf 123159329751184) (lf 123159329751184)) (node (lf 110620845065368920025317422) (lf 8191237155624174780436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 117656804573224) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 8043645201829859950636) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986667575) (lf 7674701306558673305632) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 15033491552) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 1116992771199664182) (lf 12819292319) (lf 12819292319)) (node (lf 15101321437) (lf 6272640657369000624136) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 7305793455477668479024) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 8043645193033766928412) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500754599946) (lf 15301640264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355549880548) (lf 7305658327697637818380) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218155) (lf 116553870278696) (lf 15906218155) (lf 15906218155)) (node (lf 14430134467) (lf 131956831289446) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171728) (lf 7305703369191469744150) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10537312403) (lf 100064618414134) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 117659287601196) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253801626) (lf 936856482484977732) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 893021) (lf 828759099599880230) (lf 893021) (lf 893021))) (node (node (lf 85835946946058649289785356) (lf 981901276059746388) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197744801) (lf 9150548930943806783542) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 8781415865796572561416) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546787) (lf 125354795368476) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449747535) (lf 1008926169741606984) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458690218) (lf 7305766414088694906892) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 9060024331) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1035944469373550632) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 9150611997831264501844) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 1044949472826228758) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832447049751) (lf 954868679756480523) (lf 47832447049751) (lf 47832447049751)) (node (lf 855785096552431766) (lf 8486466138791496826924) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1008927827197329564) (lf 7231790284410349322248) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018049) (lf 8191237165519779430438) (lf 17249018049) (lf 17249018049))) (node (node (lf 990878240020267148) (lf 1053962166686400523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 981890277923422272) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7305766411889671651336) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 130857454469230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 8412724189696705167388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 1080992560946430024) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 7674566191972782178324) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 954848888546885643) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 1117024657037197352) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068487) (lf 9150639020528540401750) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 7231871362397781671968) (lf 2023635) (lf 2023635))) (node (node (lf 1319063) (lf 119855827861576) (lf 1319063) (lf 1319063)) (node (lf 1392794) (lf 8855491092258906521644) (lf 1392794) (lf 1392794)) (node (lf 123710025162959) (lf 7231817306008113594376) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 891813892698193962) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 864776894657396764) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 1044946173351772168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178801) (lf 8191291225207982391364) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 9150359765465805717532) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 1044916486805815308) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 33538393350187) (lf 1008906378532012072) (lf 33538393350187) (lf 33538393350187)) (node (lf 131956429430928) (lf 131956025983066) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192058063) (lf 1044943975133790228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5570224147) (lf 131950455947304) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 8633941012189639344172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765561280206010400794) (lf 9150639028225121796196) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16577781975) (lf 1044942876427452448) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 15301640203) (lf 14698127515) (lf 14698127515)) (node (lf 35738356260897) (lf 125356540198966) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101321377) (lf 7231871349203642138632) (lf 15101321377) (lf 15101321377)) (node (lf 3195157) (lf 7674737344151785357360) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8633941003393546321948) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 16643981384) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355938164705535475786) (lf 7305676342096147333132) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (node (lf 15906218125) (lf 128649974579240) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 136355548954736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107185) (lf 891813891356016662) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670547) (lf 981884780365135883) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 126455380754476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 828739306377019400) (lf 6510321755) (lf 6510321755)) (node (lf 2105581) (lf 855785095410728998) (lf 2105581) (lf 2105581))) (node (node (lf 88521223397525) (lf 1053958868151468043) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231119024) (lf 8855419040162426601526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024067) (lf 7674638242969750470664) (lf 6913024067) (lf 6913024067)) (node (lf 3391773) (lf 127556503666756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 136349911810076) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 1080983764853276744) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 7453376395475658784780) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 1105931) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1053959967663112232) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 8265123247394833252438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445818464107209818288) (lf 8191075029336124031002) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256777044239291965446) (lf 1008911876090232843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220062870) (lf 8412697176895033917484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690001999) (lf 1044916486537379848) (lf 53332690001999) (lf 53332690001999)) (node (lf 1157561459784024256) (lf 8191246172719034187814) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2214846487) (lf 1035951068658057312) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1053947873035092032) (lf 14161600707) (lf 14161600707)) (node (lf 1603345246266892356) (lf 7305793433487435923464) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3457321) (lf 1044942878440718398) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508168) (lf 8855464061865049227292) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 62127843434569) (lf 119860995244116) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929895) (lf 1044926382947483668) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 1008892087498440732) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 7822239236948668891180) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101255893) (lf 8634085152666482901082) (lf 15101255893) (lf 15101255893)) (node (lf 958565) (lf 828759099197227040) (lf 958565) (lf 958565))) (node (node (lf 12416458901) (lf 126452897726536) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973774) (lf 1044919785072312328) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227913) (lf 8781541985277836836906) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 1008892084880736284) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 8634031095177303195712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 1044957168468213768) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408183) (lf 7674755370644922777670) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 8043600157037493141532) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 9150611986836148224064) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 7453178237092054122508) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 954868679756480552) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 128657893703776) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796814) (lf 828747003898052630) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403111059) (lf 94567060275244) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 954857684640268332) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510733439131) (lf 9150666050922397696102) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 8191246169420499304480) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 15704342535) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047702560) (lf 8043735279319965663286) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305041) (lf 8191102041038283653128) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 1044946176036126768) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 15369347235) (lf 981870486714122268) (lf 15369347235) (lf 15369347235)) (node (lf 1053955576127045770) (lf 1080980466318344264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164155175485482) (lf 7305703363693911605260) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 15033172008) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 8412697198885266473044) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363537) (lf 1071957876451164182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295474325) (lf 1035927978913873974) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 7674476113383164837896) (lf 6510321693) (lf 6510321693)) (node (lf 7449862207) (lf 936849888703545382) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506572230805) (lf 1008923973335646294) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 882806691161735176) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 999907981276201030) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 8855392004271011168284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 1080987063388209224) (lf 14027448519) (lf 14027448519)) (node (lf 7584194661) (lf 1044946173620207628) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 136348502523915) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1080983764853276712) (lf 12819226791) (lf 12819226791)) (node (lf 14967038151) (lf 8486511197877514797142) (lf 14967038151) (lf 14967038151)) (node (lf 958547) (lf 891813891624452122) (lf 958547) (lf 958547))) (node (node (lf 14429905047) (lf 589831) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 9150566939844758159404) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 7231799291609604079624) (lf 6510338079) (lf 6510338079)) (node (lf 3227907) (lf 8191291208715307974694) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 119859653066816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1044942874816839688) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244331) (lf 1044946176975650878) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3539307) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 864785690750451752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843385361) (lf 128657088397396) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211047) (lf 7305703368091958116372) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456905) (lf 1080949679992307723) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446953) (lf 8412535047308448284716) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843415) (lf 8634103167064992415834) (lf 1843415) (lf 1843415)) (node (lf 8121147495) (lf 1044931881311010848) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458889) (lf 131948912115723) (lf 12416458889) (lf 12416458889)) (node (lf 4362592287) (lf 9150449851752004452406) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926440472734) (lf 7010483398720960593928) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178765) (lf 882806693846089776) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 6715389547731715719196) (lf 35736342749213) (lf 35736342749213)) (node (lf 47834058006599) (lf 8265105220901695832128) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 8191291226307494019142) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 864776895194464284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477224663142154308) (lf 14227767368) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1117024664621465828) (lf 7305631306099873546252) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 1026926274868150312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14698586323) (lf 128658162139236) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317645164718) (lf 8781370837496880168982) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190509587) (lf 981879282806915079) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515669) (lf 1035922479140896812) (lf 1515669) (lf 1515669)) (node (lf 122610245001371) (lf 891789699885613068) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130793) (lf 1044949473497317408) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888236557) (lf 16107044875) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 9150539923744552026166) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101206689) (lf 7305676339897124077576) (lf 15101206689) (lf 15101206689)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347205) (lf 1080949679992668188) (lf 15369347205) (lf 15369347205)) (node (lf 1695823) (lf 1026938369496236104) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 891813890684928012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 16107044904) (lf 4228243499) (lf 4228243499)) (node (lf 14832804037) (lf 9150566961834990714964) (lf 14832804037) (lf 14832804037)) (node (lf 132507057660081) (lf 7674737329858134196246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10537312389) (lf 105557948629003) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 5903624711100845686792) (lf 14832853149) (lf 14832853149)) (node (lf 210014103650366) (lf 7674701309857208188966) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572181645) (lf 1053959967663112203) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570617411) (lf 9150666024534118629430) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 999913478834339920) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 8486484144393913319452) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1117018059967332424) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 7305604288900155785236) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 1117015860944044072) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430036119) (lf 8634103164865969160278) (lf 14430036119) (lf 14430036119)) (node (lf 811091) (lf 7453376403172240179226) (lf 811091) (lf 811091))) (node (node (lf 10805764245) (lf 116557561364552) (lf 10805764245) (lf 10805764245)) (node (lf 12819194011) (lf 8634103141776224976940) (lf 12819194011) (lf 12819194011)) (node (lf 6376054863) (lf 1044917586049024008) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 1071984265803972646) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 1080990363466727526) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 128655746220096) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040516) (lf 1044943974328483848) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440941) (lf 8191246189211708604484) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205152083120300038) (lf 3285391) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611234467) (lf 1008900880973791272) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461298454544) (lf 125358687682646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449960527) (lf 936849887495585812) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027202705) (lf 9060286504) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491191824) (lf 864785691287486508) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 2040021) (lf 9150666044325327929434) (lf 2040021) (lf 2040021)) (node (lf 974935) (lf 999900283084193824) (lf 974935) (lf 974935))) (node (node (lf 828750302433935496) (lf 14362402902) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575607) (lf 981884780365283382) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 7674566185375712411656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326221) (lf 999900284157935664) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293649) (lf 7822194192156302082076) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 9150548936441364922432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473729) (lf 8781650087062056714310) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 8486276978811053899804) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023044291) (lf 8855419045659984740416) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 7453151215494289850380) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 3441009) (lf 352267) (lf 352267)) (node (lf 15771984035) (lf 954863182198259752) (lf 15771984035) (lf 15771984035)) (node (lf 131955422773392) (lf 125358956118106) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192090855) (lf 1044942875622146068) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3422724115) (lf 123154362794024) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607917) (lf 8265006130714777223212) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765570287955625001034) (lf 8855491120846208843872) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16712130791) (lf 1044939577892519968) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671595675) (lf 15033171979) (lf 10671595675) (lf 10671595675)) (node (lf 864796144030826654) (lf 116560447045686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212113) (lf 6494001586253917896712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293455) (lf 7674728336952530599984) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 8265006121918684200988) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 15435874376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 7453232280287582666764) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523466) (lf 3375485) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739125901) (lf 117653516124200) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 136354877866086) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171696) (lf 1044931880639922198) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220755) (lf 954863185621057590) (lf 1220755) (lf 1220755)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 5460866824533992112136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 892989) (lf 7305703377987562766374) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280084) (lf 1008922873824018516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288670369) (lf 8265123229802647207990) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 828759097586614280) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 909834889216999492) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 126454307012636) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214727) (lf 1026940568519524424) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458493610) (lf 7305793435686459179020) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 100064618266635) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1080980466318344232) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8855491114249139077204) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014928) (lf 8781587010278994346006) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256632915856606773254) (lf 963875879145439243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974287311014) (lf 8855401020266358947884) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 1044942876830105638) (lf 17248952545) (lf 17248952545))) (node (node (lf 990879889489035404) (lf 1117012562409111559) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 1008911876090298432) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 7674701293364533772296) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309863) (lf 7305793463174249873470) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 8634085118581622439964) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 1117021358502264904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 828753600833699860) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 963856091224653852) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 7084369473998944649260) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 9150666042126304673878) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7305658338692754096160) (lf 1859795) (lf 1859795))) (node (node (lf 1237129) (lf 123154362794056) (lf 1237129) (lf 1237129)) (node (lf 4362575917) (lf 9150638997438796218412) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 7305604282303086018568) (lf 123710025162911) (lf 123710025162911)) (node (lf 3383707) (lf 127555698245674) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 10469310492) (lf 10671579287) (lf 10671579287)) (node (lf 125358554259650) (lf 8265096213702441074752) (lf 125358554259650) (lf 125358554259650)) (node (lf 13208400238163494748198) (lf 8191291192222633558024) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244337) (lf 1044949475913236548) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 7084369465202851627036) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 8634085138372831739968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 136354072559706) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 8191291198819703324692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 136348502523944) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 8855301941074556616748) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765570287405265141786) (lf 9150666049822886068324) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16577781943) (lf 8781532972581023940640) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 15301959780) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 128655075131446) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 7305658325498614562824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227925) (lf 8191246178216592326704) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8855301932278463594524) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 1008922871206674504) (lf 129207314800843) (lf 129207314800843)) (node (lf 13355938164705535475754) (lf 7453250294686092181516) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 136347495497768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 8412679184486756958292) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 936849887629803542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408787) (lf 1008906381149601846) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 128654404042796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 7231754255613330292744) (lf 6241869909) (lf 6241869909)) (node (lf 2105565) (lf 882806693175001126) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397517) (lf 1080980467862077524) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231119008) (lf 9150566945342316298294) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913024035) (lf 8191147077034557440008) (lf 6913024035) (lf 6913024035)) (node (lf 3473693) (lf 1071964475802632260) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 8043735265026314502172) (lf 56628003266595) (lf 56628003266595)) (node (lf 7449731143) (lf 1117012562409111624) (lf 7449731143) (lf 7449731143)) (node (lf 7584194667) (lf 7674737324360576057356) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695903) (lf 117656804573195) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1008926169741606952) (lf 11745452199) (lf 11745452199)) (node (lf 14967038163) (lf 8412697199984778100822) (lf 14967038163) (lf 14967038163)) (node (lf 9445818464106941382832) (lf 828753601236353050) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84023517546408279781031942) (lf 1026926274868150283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8486484153190006341676) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 8781316786604770230280) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 1044943976341749798) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 1080987064931844192) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1080969471201968192) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 7453367386077380771848) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522857) (lf 7674737351848366751806) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 162730942472200) (lf 9150638988642703196188) (lf 162730942472200) (lf 162730942472200)) (node (lf 62128917192783) (lf 123159530176596) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211051) (lf 8781397857995132813332) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456909) (lf 1008892084880637963) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 7896026213243641315372) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711868629) (lf 8855446081551400173658) (lf 16711868629) (lf 16711868629)) (node (lf 958549) (lf 7231916398394055458848) (lf 958549) (lf 958549))) (node (node (lf 1319061) (lf 128652189450312) (lf 1319061) (lf 1319061)) (node (lf 35738356211759) (lf 8043645207327418089526) (lf 35738356211759) (lf 35738356211759)) (node (lf 8265145767599913156766) (lf 6125039683181291503624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260681) (lf 1044946175633473578) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1026906483658653724) (lf 14966579351) (lf 14966579351)) (node (lf 125358554259588) (lf 8855392024062220468288) (lf 125358554259588) (lf 125358554259588)) (node (lf 128108608643239) (lf 8781650052977196253192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424567) (lf 8191264204709729747014) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 8264961085922410414108) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 8634112159970596012096) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 7674539165976971395084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068316686594672508940) (lf 963875879145439272) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839151171) (lf 131956428636256) (lf 5839151171) (lf 5839151171)) (node (lf 1080995317913796782) (lf 7305631311597431685142) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161240211) (lf 11543085063) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564863632) (lf 981879282807144492) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510733373595) (lf 9150666053121420951658) (lf 121510733373595) (lf 121510733373595)) (node (lf 206716307161204) (lf 1044943975939096608) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043492070650799079562) (lf 15704342539) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 8265096208204882935862) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101304993) (lf 1044926382142177288) (lf 15101304993) (lf 15101304993)) (node (lf 3227927) (lf 1044949474571059248) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 1876131) (lf 1026906483658915868) (lf 1876131) (lf 1876131)) (node (lf 1053962173398212746) (lf 1117009263874179144) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407546245347) (lf 7674638245168773726220) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 15301640232) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726246480931749908) (lf 8486484175180238897236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507191877809) (lf 7305793441184017317910) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220741) (lf 1080963975187660854) (lf 1220741) (lf 1220741)) (node (lf 105015777091735) (lf 8412670155297269645356) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 1044912088490803208) (lf 6241820701) (lf 6241820701)) (node (lf 210014640652382) (lf 999900283486847014) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230797) (lf 1008923970718318603) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 891813890416492552) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 127556637884486) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 8412679153700431380508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989007) (lf 1035953265466703944) (lf 14966989007) (lf 14966989007)) (node (lf 7584194605) (lf 1044949472155140108) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140957193) (lf 774704900767711243) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 1117012562409111592) (lf 16040452263) (lf 16040452263)) (node (lf 16577716439) (lf 8634085150467459645526) (lf 16577716439) (lf 16577716439)) (node (lf 974947) (lf 999900282681540634) (lf 974947) (lf 974947))) (node (node (lf 118208171532435) (lf 1105992) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581241) (lf 8412724198492798189612) (lf 1581241) (lf 1581241)) (node (lf 6376087639) (lf 7305586267904576503816) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 1044949473899970598) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 1035953267681312868) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 7453376393276635529224) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 1044949475510583358) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783114616842) (lf 11543085096) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396644407632502259728) (lf 131955623329876) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584211023) (lf 1044931880505704468) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 14026940553) (lf 14026940553)) (node (lf 62125695639569) (lf 8486322023603420708908) (lf 62125695639569) (lf 62125695639569)) (node (lf 2040023) (lf 9150612001129799385178) (lf 2040023) (lf 2040023)) (node (lf 8121147479) (lf 882806692772347936) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319049) (lf 136348502523976) (lf 1319049) (lf 1319049)) (node (lf 4228309039) (lf 12214403126) (lf 4228309039) (lf 4228309039)) (node (lf 1004422578034032798) (lf 7231844327605877866504) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793629) (lf 7084324429206577840156) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630151028807) (lf 8412679173491640680512) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 5903624713299868942348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 1044949476047454278) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 105563585773596) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 14362001480) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 7674566187574735667212) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865974057410572) (lf 1035933474257109032) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295916739) (lf 131956697071716) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 828753600967917590) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1243008891726479364) (lf 1008900880973791243) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1507476) (lf 1053936877918814252) (lf 1507476) (lf 1507476)) (node (lf 120410684874907) (lf 101166881873968) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018089) (lf 1044957170078826528) (lf 17249018089) (lf 17249018089))) (node (node (lf 15944730714125) (lf 16644104312) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 8043744286519220420662) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821409) (lf 7674611221371986198536) (lf 17248821409) (lf 17248821409)) (node (lf 3162395) (lf 936853188446388286) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1876101) (lf 116558702215196) (lf 1876101) (lf 1876101)) (node (lf 5436465227) (lf 1035945568885194824) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 936849886958714892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 16643981352) (lf 7449468971) (lf 7449468971)) (node (lf 14832803989) (lf 8634085149367948017748) (lf 14832803989) (lf 14832803989)) (node (lf 141303419314385) (lf 8191246163922941165590) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108525670533) (lf 105562444988480) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 8043744281021662281772) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 6124985639985762959368) (lf 15101305045) (lf 15101305045)) (node (lf 1720439936224313406) (lf 1044939578295173158) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 720662262378037388) (lf 1080981567373705302) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 12885491776) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 127555697967112) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 127557308973136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 8634058096983858167836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 1053968763756265544) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 7674539170375017906196) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 85770967253020) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 1080989262411497512) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577650839) (lf 8634112172065223917654) (lf 16577650839) (lf 16577650839)) (node (lf 811059) (lf 7674737332057157451802) (lf 811059) (lf 811059))) (node (node (lf 10134659209) (lf 117653516124167) (lf 10134659209) (lf 10134659209)) (node (lf 1556650) (lf 8855464070661142249516) (lf 1556650) (lf 1556650)) (node (lf 105784551419033653416149022) (lf 5903651732698609958920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 1080992560946429963) (lf 10805829787) (lf 10805829787)) (node (lf 11953940559313576148996) (lf 131954281152576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 1044943978355015748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79174032212100) (lf 3309935) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 1026915279751708712) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 128657222615126) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960495) (lf 127555698065428) (lf 7449960495) (lf 7449960495))) (node (node (lf 7674638256168252833928) (lf 1105960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494649641645491159056) (lf 105564659515436) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 2040033) (lf 8634103170363527299168) (lf 2040033) (lf 2040033)) (node (lf 974903) (lf 127555698163744) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 14362001419) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 1008906378532159542) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 8191075019440519381000) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 127555698294832) (lf 3162383) (lf 3162383))) (node (node (lf 10625612834976808796176) (lf 7895981168451274506268) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 8265123235300205346880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 8191291228506517274698) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 8633850931400998748188) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023109831) (lf 9150566950839874437184) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 7674512144379207122956) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 963870381587218472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670224) (lf 126458467762266) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090831) (lf 7674737328758622568468) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 123151745089547) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8412580083304722071596) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765570287955625000986) (lf 9150639026026098540640) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16712130775) (lf 7305793446681575456800) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 15033524320) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 119858981978166) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 828753600028393480) (lf 15101321425) (lf 15101321425)) (node (lf 3326223) (lf 8191237171017337569328) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 8412580074508629049372) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 15704342600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 7674593209172499939340) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879686285) (lf 119852807815208) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 131957099724906) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792527724592) (lf 8781442895090918227990) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14295408787) (lf 963870384875814966) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 123156845821996) (lf 65424633159703) (lf 65424633159703)) (node (lf 999919527894007962) (lf 5682227753418909384712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 761917) (lf 7674638259462424887334) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 1026937272333533268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197695665) (lf 8412697182392592056374) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 7231916385199915925512) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 936856486981271620) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 128653330300956) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989323) (lf 1035947767908483144) (lf 6375989323) (lf 6375989323)) (node (lf 1062978719843958954) (lf 7674728317161321299980) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 105562176487435) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1117009263874179112) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 9150639019429028773972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445818464107210014896) (lf 7305631313796454940698) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777031044682629126) (lf 981890277923356683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287310998) (lf 9150548925446248644652) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53332690034775) (lf 7674512142180183867400) (lf 53332690034775) (lf 53332690034775)) (node (lf 17248952513) (lf 7453376409769309945894) (lf 17248952513) (lf 17248952513))) (node (node (lf 1302559) (lf 1026943867054456839) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1026926274868215872) (lf 15235326147) (lf 15235326147)) (node (lf 1603345246266892386) (lf 8191210127429340741640) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3326247) (lf 7674728344649111994430) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 162730942472230) (lf 9150593952646429409308) (lf 162730942472230) (lf 162730942472230)) (node (lf 1712209) (lf 1117024657037197384) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 7231871355800711905300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219409) (lf 963856087935844363) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 819749695013699628) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804653068439) (lf 8412724223781565628506) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510632146) (lf 1044926383752790048) (lf 16510632146) (lf 16510632146))) (node (node (lf 1515671) (lf 123154631229512) (lf 1515671) (lf 1515671)) (node (lf 4362575901) (lf 9150666019036560490540) (lf 4362575901) (lf 4362575901)) (node (lf 122610245099727) (lf 7674539163777948139528) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178761) (lf 7674737340853250474026) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 954848888546983964) (lf 12819095707) (lf 12819095707)) (node (lf 116561454579844) (lf 8412670166292385923136) (lf 116561454579844) (lf 116561454579844)) (node (lf 13208400242012120989734) (lf 1044949471886704648) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3309873) (lf 8781587035567761784900) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 15100813469) (lf 819740898920677404) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442438) (lf 9150593972437638709312) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870067985174806694) (lf 7305586270103599759372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 3473779) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 105557948629032) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 125359358771296) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 1044949472692011028) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403094675) (lf 819749693805658119) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 9150449846254446313516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350219) (lf 8855491124144743727206) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577650871) (lf 7453376406470775062560) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738221944865) (lf 131953610063926) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025113761) (lf 7453232278088559411208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277077) (lf 1044943977012838448) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 1026937269984591944) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164705535279146) (lf 828759097855049740) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647199) (lf 3506557) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 14227767336) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 8634040113371674230868) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074449) (lf 999900282413105174) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312389) (lf 1008906378532012043) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 131952938975276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 7305541231908302716936) (lf 6241869853) (lf 6241869853)) (node (lf 1941725) (lf 891813892429758502) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682651) (lf 1080980466318344203) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027620231053472) (lf 8412724203990356328502) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181459523) (lf 1044931879700398088) (lf 7181459523) (lf 7181459523)) (node (lf 3490077) (lf 909835988728627270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 8412670146501176623132) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 1026943867054456904) (lf 7449862223) (lf 7449862223)) (node (lf 7315742821) (lf 8191246158425383026700) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695919) (lf 123154362793995) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1026940568519524392) (lf 12819226795) (lf 12819226795)) (node (lf 14430134471) (lf 8486484176279750525014) (lf 14430134471) (lf 14430134471)) (node (lf 9445818463007429755056) (lf 828759098794573850) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429642899) (lf 1035933476472012864) (lf 14429642899) (lf 14429642899)) (node (lf 1515703) (lf 8634058105779951190060) (lf 1515703) (lf 1515703)) (node (lf 53332690001951) (lf 6124994647185017716744) (lf 53332690001951) (lf 53332690001951)) (node (lf 3187075) (lf 8781541983078813581350) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 1080987063388209163) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 116561118134336) (lf 14161633475) (lf 14161633475)) (node (lf 15638241507) (lf 7674728314962298044424) (lf 15638241507) (lf 15638241507)) (node (lf 3162411) (lf 8191246185913173721150) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 9150666010240467468316) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 125358553464916) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 828759098391920660) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940557) (lf 1026906483658555403) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 8043600165833586163756) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761493) (lf 9150593986731289870426) (lf 1761493) (lf 1761493)) (node (lf 2023543) (lf 7305703374689027883040) (lf 2023543) (lf 2023543))) (node (node (lf 1220745) (lf 131948912115719) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708973726) (lf 6493974564656153624584) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293449) (lf 1071984266072408106) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 1080949679992406044) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 1071984263790706696) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522871) (lf 1044946177512521798) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 8486322014807327686684) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453641) (lf 9150639008433912496192) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 828750301761896460) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532865974057410602) (lf 981890277923356712) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5839151123) (lf 136354475212896) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 8191075027137100775446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 945840594210685075) (lf 11543085067) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3691405347) (lf 1008900880974020652) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066955) (lf 891787500862357512) (lf 122610245066955) (lf 122610245066955)) (node (lf 206716307161204) (lf 8781541979780278698016) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1286173) (lf 15704612970) (lf 1286173) (lf 1286173)) (node (lf 1441187618913386528) (lf 8412670160794827784246) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709890896033) (lf 8781397851398063046664) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 1044957171152568368) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 1417349) (lf 1035913683047874588) (lf 1417349) (lf 1417349)) (node (lf 1053962173196812426) (lf 981902372551442504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407546245323) (lf 1044931879968833548) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 15435874344) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509764628) (lf 8634058127770183745620) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057856721) (lf 7674728322658879438870) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 1080963973643681803) (lf 14295408773) (lf 14295408773)) (node (lf 135802505339063) (lf 8634031084182186917932) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305051) (lf 5534689829625983565832) (lf 15101305051) (lf 15101305051)) (node (lf 210014640652350) (lf 127555698212902) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223348365) (lf 1026938371845161046) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8855491097756464660534) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 909828288926007304) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 1071965575314260038) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 8486466129995403804700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 1053967664244621384) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 828744804740546580) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 1026943867054456872) (lf 16040583343) (lf 16040583343)) (node (lf 14967038103) (lf 9150593984532266614870) (lf 14967038103) (lf 14967038103)) (node (lf 974931) (lf 7305793443383040573466) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 589835) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 8486511174787770613804) (lf 16711688377) (lf 16711688377)) (node (lf 6376087631) (lf 7674521149379438624776) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 8781587019075087368230) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 1080989262411497479) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692867) (lf 125357211287616) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638241477) (lf 7674737322161552801800) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 1044957172092092478) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736874783047434250) (lf 963864884028997672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716465226540187664) (lf 136353669906516) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210991) (lf 8781442893991406600212) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 94560953106443) (lf 11879587985) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 8855256905078282829868) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950549) (lf 9150621008329054142554) (lf 16711950549) (lf 16711950549)) (node (lf 8121147447) (lf 891813892027105312) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515681) (lf 14228185172) (lf 1515681) (lf 1515681)) (node (lf 4228309023) (lf 954863182198407222) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 909828291610361904) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 774704902646890524) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 8634040102376557953088) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 8781587036667273412678) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 58829174300739) (lf 14630469704) (lf 58829174300739) (lf 58829174300739)) (node (lf 136355080093924) (lf 828753600296828940) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686315) (lf 1116998268757737512) (lf 11879686315) (lf 11879686315)) (node (lf 14295916691) (lf 136354743648356) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 7305658333195195957270) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 1080958476085461003) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1080958476085690412) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 855780694075883568) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16712016057) (lf 828755801064947750) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888187405) (lf 16643981323) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 8412679167994082541622) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 8191120055436793167880) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195163) (lf 999903583229689918) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 125355869618308) (lf 119857237147676) (lf 125355869618308) (lf 125355869618308)) (node (lf 5436465223) (lf 1053959967663112264) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 999900281742016524) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 3539327) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 963886874261880872) (lf 4228243495) (lf 4228243495)) (node (lf 14295802005) (lf 9150593983432754987092) (lf 14295802005) (lf 14295802005)) (node (lf 141303419314353) (lf 1044943975268007958) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295474325) (lf 12885426183) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 8265105209906579554348) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 6493920521460625080328) (lf 15101304989) (lf 15101304989)) (node (lf 17249018097) (lf 7305793449980110340134) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084564) (lf 1008926169741606923) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97322144410151951708749891) (lf 954868679756546112) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442819) (lf 1071957875511640072) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 127558248497246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 8855419025868775440412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 1080990361923141704) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 828750302298767380) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 10469212171) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 1080992560946429992) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 9150621006130030886998) (lf 122609976631495) (lf 122609976631495)) (node (lf 13651122103079349665842) (lf 1044943975536443418) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237141) (lf 117656804573256) (lf 1237141) (lf 1237141)) (node (lf 1556634) (lf 9150611975841031946284) (lf 1556634) (lf 1556634)) (node (lf 123710025195735) (lf 6125012661583527231496) (lf 123710025195735) (lf 123710025195735)) (node (lf 3482023) (lf 7305703380186586021930) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 1117024658312331376) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 136352327729216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 7674755336560062316552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506477) (lf 8781541999571487998020) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 1035922479140667432) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353681) (lf 131955757547606) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 7305793440084505690132) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 327691) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 7822284272944942678060) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354475983060) (lf 9150612004428334268512) (lf 136354475983060) (lf 136354475983060)) (node (lf 7986798679) (lf 7231979448788838760480) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404098780955983101962) (lf 14630469643) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575583) (lf 1035927976699035702) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348640) (lf 1044923083607244808) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211535) (lf 7305766433879904206896) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164884652048) (lf 8043555121041219354652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768226848774) (lf 8412697187890150195264) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 1044949476315889738) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 8855211860285916020764) (lf 12953329823) (lf 12953329823)) (node (lf 963883583311200390) (lf 8412724209487914467392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 981884780365135912) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 128657491050586) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090799) (lf 8191246162823429537812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 125351036780555) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607889) (lf 8486367059599694495788) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765570287955624935450) (lf 8855491123045232099428) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16712130743) (lf 7674728328156437577760) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407060603027) (lf 15301927012) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356260913) (lf 123157516910646) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248821471) (lf 7010510420318724866056) (lf 17248821471) (lf 17248821471)) (node (lf 3178773) (lf 1044942877501194288) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 8486367050803601473564) (lf 1859747) (lf 1859747)) (node (lf 120410416439491) (lf 16107044936) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 1044926382410612748) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 125351037042728) (lf 15906250925) (lf 15906250925)) (node (lf 14698569875) (lf 136355146301546) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107241) (lf 882806692101259286) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312403) (lf 981884780365135879) (lf 10537312403) (lf 10537312403)) (node (lf 11437260579116744491030) (lf 125355869110316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 5903588682303826657288) (lf 1810525) (lf 1810525)) (node (lf 1711431637323710524) (lf 1044931881713664038) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127663780156267462668) (lf 1035944471588290644) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 869299194036617376) (lf 8634058111277509328950) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 7305703361494888349704) (lf 7181492323) (lf 7181492323)) (node (lf 3375389) (lf 999906881764573252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 131951865233436) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 1053962166686400584) (lf 7449731147) (lf 7449731147)) (node (lf 1071985919098699946) (lf 1044942875085275148) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 9060286475) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1035945568885194792) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 9150666041026793046100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8892402629997261095088) (lf 7674566195271317061658) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044238822162438) (lf 1008911878707740736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107986675685179542) (lf 8265123224305089069100) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510338139) (lf 8191020976244990836744) (lf 6510338139) (lf 6510338139)) (node (lf 17248821441) (lf 7674737338654227218470) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 1026943869403299936) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1035933474257174592) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105732) (lf 1044939576281907208) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424553) (lf 8191237178713918963774) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 162730472685576) (lf 8486529180390187106332) (lf 162730472685576) (lf 162730472685576)) (node (lf 53331750412361) (lf 117661971955796) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7305658332095684329492) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 981870486713761803) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672361) (lf 100067101294636) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 8486511200076538052698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 7305676353091263610912) (lf 991349) (lf 991349))) (node (node (lf 10805747849) (lf 125353386082376) (lf 10805747849) (lf 10805747849)) (node (lf 4094009373) (lf 864791188845625398) (lf 4094009373) (lf 4094009373)) (node (lf 122610245099679) (lf 8191047997842755108872) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211529) (lf 1044943976610185258) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 981870486713860124) (lf 14966579355) (lf 14966579355)) (node (lf 125357547602052) (lf 8486457142587358347328) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407277777123) (lf 8781587002582412951560) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359031) (lf 1044957172494745668) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 100066027552796) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466157489704943750) (lf 8855464081656258527296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 7305604284502109274124) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 12885426216) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 126458870415456) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 1044957169273520148) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 11543314476) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610379350171) (lf 9150639029324633423974) (lf 122610379350171) (lf 122610379350171)) (node (lf 1117028512710705334) (lf 7674737335355692335136) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14698143899) (lf 15435874315) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047702576) (lf 136351656640566) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490593) (lf 7674593206973476683784) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 8781541988576371720240) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 1417379) (lf 10469572636) (lf 1417379) (lf 1417379)) (node (lf 981897982089117834) (lf 1053958868151468104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355929156955920744490) (lf 7231916387398939181068) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 14630469672) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879316) (lf 9150548947436481200212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074417) (lf 127555698081814) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286293) (lf 1026920777309929483) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503480342) (lf 136350985551916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 7453115184498247565320) (lf 6510321749) (lf 6510321749)) (node (lf 17181802716) (lf 909828290939273254) (lf 17181802716) (lf 17181802716))) (node (node (lf 86322065875085) (lf 1008923970718318599) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 9150593966940080570422) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 855785093397463048) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 936857586492899398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 8634031075386093895708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 1053965465221333064) (lf 14027448523) (lf 14027448523)) (node (lf 7315742765) (lf 1044943974596919308) (lf 7315742765) (lf 7315742765))) (node (node (lf 7600842271574581133446) (lf 131950455947275) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1035947767908483112) (lf 16040452267) (lf 16040452267)) (node (lf 14430134423) (lf 8412724221582542372950) (lf 14430134423) (lf 14430134423)) (node (lf 958563) (lf 882806692369694746) (lf 958563) (lf 958563))) (node (node (lf 12282224791) (lf 1053947873035026443) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 8855419034664868462636) (lf 16711622839) (lf 16711622839)) (node (lf 6510338127) (lf 828744803935240200) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 1044946175365038118) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 117660629778496) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 8191237149027105013768) (lf 15369789637) (lf 15369789637)) (node (lf 3195179) (lf 1044943977952362558) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134925950981) (lf 3506539) (lf 40134925950981) (lf 40134925950981)) (node (lf 10994466657705893576714) (lf 819749693805658152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750363153) (lf 126458065109076) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 7231916391796985692180) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 1053928081825431563) (lf 10805715081) (lf 10805715081)) (node (lf 35737416572945) (lf 8264961094718503436332) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711950551) (lf 8486529214475047567450) (lf 16711950551) (lf 16711950551)) (node (lf 991351) (lf 7674638256163890004000) (lf 991351) (lf 991351))) (node (node (lf 1515669) (lf 131950455947336) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 8486367065097252634678) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 828750301493461000) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326217) (lf 855785096081817648) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1116978477548240924) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 8043744292016778559552) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777095) (lf 5534689831825006821388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244351) (lf 8781560015069509140550) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 15101075617) (lf 9150404801462079504412) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465828) (lf 7010483400919983849484) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652997286160605194) (lf 3449251) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90673421238059478307651596) (lf 1008911876090232872) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 126459138850916) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913600174) (lf 1044923084546768918) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1220629) (lf 963864887317676076) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 1026915279751938092) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066907) (lf 666609718516678668) (lf 122610245066907) (lf 122610245066907)) (node (lf 206716307161204) (lf 1044946174962384928) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888236565) (lf 16107233392) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 8634031089679745056822) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821457) (lf 7231889363602151653384) (lf 17248821457) (lf 17248821457)) (node (lf 3293463) (lf 882809992917844030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 1876141) (lf 1053928081825792028) (lf 1876141) (lf 1876141)) (node (lf 8634058124478159274122) (lf 1008923970718318664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 882806691430170636) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 15704342568) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 8855419056655101018196) (lf 14295916741) (lf 14295916741)) (node (lf 132507057856689) (lf 1044942875756363798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1745045) (lf 105562176553024) (lf 1745045) (lf 1745045)) (node (lf 101717107859607) (lf 8855392013067104190508) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 5682263782215928414216) (lf 14832853205) (lf 14832853205)) (node (lf 210014640521278) (lf 1071957877524906022) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682637) (lf 1035945571099918422) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 936849886690279432) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 127556906319946) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 8412697168098940895260) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1080989262411497544) (lf 13893198023) (lf 13893198023)) (node (lf 13429734148749317144620) (lf 7231799298206673846292) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3288473613) (lf 819740897712504843) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1035951066443415592) (lf 1450033) (lf 1450033)) (node (lf 16577650887) (lf 8486529212276024311894) (lf 16577650887) (lf 16577650887)) (node (lf 974899) (lf 7674728324857902694426) (lf 974899) (lf 974899))) (node (node (lf 7896026205551422750854) (lf 116557292929096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2039993) (lf 9150593961442522431532) (lf 2039993) (lf 2039993)) (node (lf 6376087583) (lf 8191029983444245594120) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 1044957170481479718) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1080989262411497483) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 126456722931776) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676933) (lf 8191246156226359771144) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 7453376426261984362564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 981879282806915112) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078771728) (lf 123159664394326) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960551) (lf 891813891221798932) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027071633) (lf 100059182333963) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 9150404810258172526636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1843413) (lf 9150639022727563657306) (lf 1843413) (lf 1843413)) (node (lf 974951) (lf 936849888300892192) (lf 974951) (lf 974951))) (node (node (lf 1515657) (lf 14227767307) (lf 1515657) (lf 1515657)) (node (lf 11732417495893667069982) (lf 963870381587365942) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690051105) (lf 7453205256490795139080) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293453) (lf 936849889374634032) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687883331) (lf 8855401031261475225664) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 1044957172628963398) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 7896071240443822080028) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 15033172040) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 7231871351402665394188) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234445) (lf 589864) (lf 11611234445) (lf 11611234445)) (node (lf 14698602707) (lf 128658296356966) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 1044926383081701398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243039678052057092) (lf 864791188308672523) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638307680279) (lf 116559775957036) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867162) (lf 1071953476190060592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153058410315186360) (lf 1044928583178731558) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129505521677) (lf 963886877550231636) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744817) (lf 8634040096878999814198) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005126304) (lf 1044928581165465608) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244315) (lf 127556101013566) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1080981565829988424) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690250) (lf 127555697999884) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 85770966892555) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 981901273039798312) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 8634103163766457532500) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506789224625) (lf 1044946174291296278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 12885426187) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8412679162496524402732) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 828743704423596040) (lf 14832803997) (lf 14832803997)) (node (lf 17249018081) (lf 7674728331454972461094) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889489084556) (lf 1026940568519524363) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 963875879145504832) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7231979435594699227144) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 1071978769453793374) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 9150566931048665137180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1117019159478976584) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 7305631310497920057364) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 954848891969896476) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 1117021358502264872) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 8855491115348650704982) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 12416458903) (lf 117657073008712) (lf 12416458903) (lf 12416458903)) (node (lf 12752076954) (lf 8634112148975479734316) (lf 12752076954) (lf 12752076954)) (node (lf 123710025195727) (lf 828747002958528520) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 882806693443436586) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 774704900767809564) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 7896161332227578953792) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 8191264170624869285896) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522861) (lf 7674755369545411149892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 1116987273641295912) (lf 11745452195) (lf 11745452195)) (node (lf 131956429430990) (lf 136353804124246) (lf 131956429430990) (lf 131956429430990)) (node (lf 7449927727) (lf 7674728321559367811092) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 116553870016523) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 7896071249239915102252) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 8634112177562782056544) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 7305766425083811184672) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 14630871130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 1053942375476953142) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323032608) (lf 8781370829800298774536) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244303) (lf 1044939578966261808) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516225552) (lf 8264916049926136627228) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 8486484164185122619456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 1044957172897398858) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3643c878ca2db1a7c23a516b8106438a8b4c8090ec91d6602e80850eb245228b3c79d101510ce0468432a2cb13042b951638d3a120a3bec0b110321df289dc3b7227542f685e80b0a12b0adc84a516181f245728afc80b1033228440c515d81160b0c06750bf860a033a406c05d22b91dfe05890bf02891dee058877b0efe227c4478765101a457603a800907f110de0468436a2b701a416280cea2b3105c239515383a202048a9513f80ba44fa8abc8b50e65455622985728f870c8c3e15153820a454619190e2a29f02ec1884433889e10ca8a2d145086d453601e8094a29310ec02e83b72291452e02e9149882a0fea8a1d1430161451e4108474a28b00ac06751438efe1da403b51418b32120289fc00900e91e163c280b0a27b01740a2513b8c4e1092891c579224544e63b48824a26f1dec0585099a132094289ac13d097d222e453888b0db944ce35f83108fc71da43f15091a12201e2898c0db04c60ac43e1512f869a0d12863c38b05f5429e2bc84788f87017486388450f86093c00a8007214d431e02e876d0f2e431a85ed0bd04a544b635f830ca15b02c485681fea2570a1c18451298f261e7a859c01b016242cc3a747d3908a1f4a893c2c90d35201e447880690271fcc40947bb8f7602c2892c77d016140ce058903308e5448e0588479206740cc3bd512185921b0a3c4c7890235447e8828394a23b03ac18447a184461e8288dc7690ee944660828142a22f14a424885450a094236034908c84df020c1375115a1fa0994889c7c9113143f637390fca2230d8c1718394a21f0d3418d506da0da1f1a886c05d01b607240fd81430f261ed2885c8270fe61de2884c7d3108a1dda883c0eb054a0c2286bc08701d60a9486b5105912a1fda3abc757104d440e162825a8e2b1c54880c7271126229c45247c9910e1f2287fc35306351d7e3af8830a11b0b1484650fd8dde1c5287dc6110c0943e645a883b914e20ea87bc2f1071d43d63c987d0912b225c44a47838f0602c2415c8a7105543ce097831aa1e3155487150ef8df2152c39b48b1916622c484047898f1222843b350ed88aa033a875c4610add43a603087810f8202c433e82548f9f02c485987ce8f9b227c3e650e7843a177412a47bf911e1efa872c7b50ed3223c3b450dd80c2098c86e50e380be02c485f814aa1c317742618cdaa1bf023421950dd807e01ca3b9c8a10ee5424e84982f6a0371b74393901b1111436e39b8727203622c23b1c8530ec622c439b50d9a01a214a86bc0510139432e0418061043a432c13887bd21ab22843e750bda17a1efa869c061219542ee05880930f771dec44f87708eb3204c3abc0b10eb21e123a6c7bb0f861d343ab8765102242ea868c77f016142ee85d8076a19f02c41fd877f219b223c40650cb843a0942864c3b709860ffa863c073000a050a862c04b00f50be617c80b0a187023422780cea18342fc05847558eaa02c23c9c88f0f2542fe3c990bd911e1dfa3aac7550f010be63c182f90fcb1d5c3f250bb80120fea3c7c89f0f1d42e60399091816242443b247a185a201a4198825a8f2b21e43d047558eaa1e540a150b7839e050a85ac89f0f751e76450879c9013227c40450b391421df2858c7b103f942be07081fb016242b684887b0a15702dc18450a98f2a21e43e050a7828601cc852c78f113e1d92851c1fb2143046c3d9909f91421e2284ec7570f85426e45a8869914e21a284cc7c301621d5c3c150978eea1d4e3a9878b0235425610e824ea12702c43f09091913e1dea847c06905a24236111825aa1170d3c38f508980d20b44111825ca10f22e4442c6a30ebb1d74442500f8dde1cd48078712809b013481347ed88da12223b0c7610fd9421611586e48ebf1d7c44d508382a20d1a840c6ef0e6d1d6e44a875b0fee0e3a83fc6fd07ea131283ed041007141ee2be86eb091a213441684aea0f30bc45ad5077844a014411e50758df61cda839c12f20dd1f9e45987e6a0e3045c837c357063541b63ad87f6a0d70d4c834c137063520b644b882ca0cf015411e4839916620e2832c0f50611418e4148833916620ca830c3070602033a116c22d059e0a12244c7130af6225444b884c88ff11fc05d8488a0bf1bec1b68328a0bb1bac24684aca0b7008401a83e4a0b308941b0505786ba0d8482ac08b044a0b34142459d878e1672829c08d08ae0f1c21b50518e7e1d0c310504f80d610243848406a09b203c825c8790f29412620490478bd217cc37250458182031c01c50438e4e215c44b88a8a083089c372503f80d6115c203503d88c2033a81dc1e10ad50f161e183c50dc940e605a80c3043101ee032807aa06f0194078807aa06b03d41d18310a067227c4105031824608bc01c502f85921a622cec08d08ae10ba2cac59d0b2a1cba2c5c58b205b160c397502b816e15ba811c08d0782408a814c4510adb01ac1df84088ad315b40658568a04f0194079807aa04b07842c684530add408e227842ea0431284251901ca03f1c9c1c788a5114e1fd280ec23b046600e280dc8b31145406637387150b8a405e4498855914e215280ac2950e4e1f6c44388aaa0271b840f181e5068940462948504a01f2244806c8b31161402e08981928e2f1b9c37a8716a013126c24e8038a00f0bac3298294a00b091c13247138dce1c4a801c46d1929) (ReplayFast.packedGroup 6 0x18d631a872ea4ab09f4320525384fa0d6a928c225050948fe0428083247d493e44a886aa49b020403f924b86ca07dc0d25249a22e491e921883ca48b07bc1d55243912a1c4a920c45308fa033a91fc5a50c5d48f63a3872ea477123c284523980c22044866909d246f43440088250a46b02142238850a467021c07480cea4630efc20351cb83f6472c048522f80a6027a8f1c0f723c545a61fd916900ed145e22e81db09ba485c28b82110ad548b60f080f722e1413602f84c3114241340a5522b833a0242914c2b307160dda913c5b70c7d4896159838b0f061fc41bb522381ae011485352218a7a070a90fc04108260fec90ed16900e9486e1638397226548662b2849f0a39485e28b900aa42b16dc34b52138122472c0fe521183aa0c8c0a151c98cb64722907c30d019a120a906c5970e5d482e0f68570a32716fc8c94ffb9ff610fc2248fe89ff73fec21e8feaa41317e42fe86e4a40f021c0e052058a7e1cba901c3cb07921b923e7c08305721f3a0dbc1b7013d48061e283e4a3ff114420443a5874a1cba87ad0f504e947f62a281fca3b303ac8ec513381f244ca8fdc19903f547e621f8850a3ef00f420b80752236024a8fac76f104e11e28f9c6bd0e5d47c635e871b0c4147be02780a0a1631e3c85851ed8b6217628f5c2c9061147a616486af061945e60339178a3cf1afc24146c18d821ae439751e5819a12028f1c58d0431476602891d8a3c3007404f51df809e027a3a9c7530f3d47761be80cea3b70b1c0f69172a3b30a94050503d83da40f28ebc6990d2e47562db8644a3a70ecc1fc51d18d0a033a8e7c10b02ad47360fe809323971dcc3d951a1878a0fa236ec46123410cfe19f86e4877b0ef436e503d85aa40f28e4c5b10c89471e3c58774a38b196432251c3a27211ca8e0c5cd0dc9469e8d3811a82fb04140be51bf8d3a186a8dec03d00e546ee2288406a37305148548254a36b46cc8da51b788a212028dac0e9090546ce35d86b50e5d46c6154872ea35f03b40dc809ea35b0efc1f251ab806e0f9a8d4d0410479456610e82af22b1469e3c78786a34b130c0a551a390a242c28a3c851228d468616a8698a14342840fe519f828a44a40bf519d877e103a8bfc4c10bb6103a8acd159232145d63b48076a2df117c2b651598eca1f3413a515387660fea8a6c3bf07d1452e4108472a27b03a4050513b8baa0fa289bc76900f144c607680a0a1e31c9c3fe8390a1d3014415480a0a1cf074c42850cb85aa0e0a864c195013d431e07b8480a17b076487850a780fe45ba84cc0612131412603090bca0630afc874500780d641223acc4430eb11d36031874c916704cc81848af81be4562456c43f214d22ae15990c69153021489d48a7857a454a452c06321cd228622290c8913f07248bf489780d645d2447c1c9227922360e49130910f10f48a5487d80fe453243dc2b7219501de02e807680e70174039407580ba01d203cc05d00f1171e37485c682fb02040be424f80c2093a04ac07f012909c6041827082ff02040bf4181810206021fdc06307f5024603f80908847021421143f980c60fe21ffc06307fd0ff603183fc84ab018412a425180c20942129c06104a5052e02f814a828b017c0a2414780be051a0a4c05f0291050e02f814288430214210409380fe024a04bc07f012d12c637584b0896b1bac25a44b38dd612ca257c6eb095d09d60418274884b021421244ad8dd612b2139c08304e521d61b190068b931ba42e445c38dd2170a2e2c6e90b89218e44b88628fd7225c3f547c7912e1f1a42bc89710ad21b6453888c8faf229c3eb47a9914e1ea200dc88f00351e2e447878a90a3227c89b474b913e1d2a40bc89f10e91ffe44f88168ffb1ffc3fe47df8ffe1f7a3e5c7ff0f951ebe3ff87ae909f2144427484190a2210241bc851106d20c642888308f5b21443d643bd910e0ef2433c88710d921964438864902b221c40a4859910e21623a8c8b30ea1217e45988668fe722cc42f46578fe6195a43cc7f310f9211e3f98846904f1fcc4134845908a21ea3dbc8790f6d1d3e450874e900b22844024727915e1c9a451c8ad0e4d223645287269113228c393487391561c9a400c8a90e4d1b7644686dc8ea3222436e465790e6195a1dec8010779006e3a8801a8e9f1d3c00d474b8e96006a8cdc1d105720dda84ac061212942de082805f216d46560e39194a20701a4881422d811608b2217c08d085d029604380a48143021c050425b80d2096a218c08d086110d6046843484bf01a412f425d80d20972130c06904c10a160458284881301ac204415780ce055a04fc087013d0276043809c8147021c051500b8112402a0c9c0890325102e035840a881b01ac206440780d6101a81fc3c7207d40de0259036a33303cc86251978f6a07ea8cac0810202065c0be51938b7a00e286ec03f01ba1e2486e47db910e1f6a8c8c0dd21b9463e05c8698a23307440308323223146362ea83e6a1e3154c878518b8b32121a207c06b081d46262b78571230f127c29151858cba0aaa3f8c8450fe1460e39583a89677152c59d481f8fe6207a8c0c7710f37227c3cd517f81fe050a8bec08903ce45ca8bdc0870416027a8bcc1dd019d45de111823c8f9f1f3c13a4781859e1a6a058c781016145d607c8451019d45ce07c917188a6033a8b7c7bb0129)) (q (ReplayFast.packedGroup 6 0x31c279857109f2031493089a107063e744a693e90dfe0fd44cf53e986da24da4a6c36d1299485606380c500d601a4381871f0c12182c39e92149343030c06384f30ae2498427c93850e0626843a083ab136f05ac837499f8186031c2b88069136226dc4cf852f0af6212480687330bba3d5a4d0c0c3018e15c41b493e927d60fd44d089b0a7d726844e453e99342258a930c06b1f61268637686e10e6e22ec427857b0a4e14bc29485311342498446f53e780d2019c3838346a7cb0db483a93e3871e4f863fe88bca7bf14e40c481bca7bb14fc1f253db853a0c229ecc23706114f46490824712d124960348067068d248e490892b124a4f4449153d780d601a49eac5af0c114f4e03580651b66098c7b953d18a5e123483f857b106621229bec0c7016a4df29e7c0c70056144c21753cd8046096a406c76b101e10544065229839648a28c0c2b121311d363a68250820303640e9819b0a02024c8c08100a7970afc12853c988e645d68ba8824a78f201c40d53c5a08a10229e1c45f08114f062fb933ea77f3bc41318ee4a77b02ec05c869aa7770f0421741018202066c0bf53b9856a035c868481d88461a04422881ca76f14040c053b5810602046cd93b386b235929d8c1cf020a052a9d7c05f03ae1e0a9d6c4a127570f3c37253a98a321672365c2b704a91b1e36387290d95467e0ea814a90f7073c0828197233d0bce073807a85cb0214313821d05ca4264128887b0f8a0bb443c868085cb0b9413887d521aa21e489282f30d010b9617382e526cb4d9434053a7a4b243f231bc45b0c6e0f3c21853a580d2097401780cea74721542e153a1892e4e7e38686e4a73b0f64988539b8a7a167a9ccc6510a5e0f6494752c38a5e4b0a8f7c72d037e47bc0de529d8bb2016494e53978a52151c28153958caa0d8c171829aa7270db498a51d5811a022c8ea53919f5636f42098fb4a71f361479584131e594e3633b85e0a717215c4415389848e3cd29c3c703270b1d0438f428d851a38fa9c1c6e70a621c529c0c08d011214e4290537f8e061c7a9bec6ad090d4dee017825aa6f34bdc2be5377842e0eba9bac21707554dce41884aca6e3197c397536f8c8a191c32c8698a6db199c39a536b8d061b129abc08701160c0c9ab53698e5a0aaa9b3c087011214fc09e81c0a6cb21143c153638e4e1ebc0d35361818202f40468089230e15c4290535f8b4a17129aec48f095d4d6e04680890a6e126429153598bce1b929abc661055522164428872a3af091c78f4761a3ae190a195c6f506561c4c3b0889ca6ab40dc1d753538a8e14128c3c08d0112461a9a8c03d00ea446c43e475f8ebe12ba709c19d032e384a9a7c0bf01660c329a6c75d10e5499e9338800a5374a6c256534b8dce1c529a4c2cb045209729a3c2c5267d4d1602980a0a6871b4c36c84c4a683020c1578782a67f088c12e533d8ae202dc242533b88860edc1ff915f08494ce62c48570a66f111c1db85dd07fd4cd62ee83fca66704143bf5331810a1114428532f857a0764868532d8c460a12995c6f70e694ca607a932783be033a992c0f503c2033a991c45f08194c8632c863ea63f1afc98ec45109054c6e32892cc916322c444853198b4a406298bc5c9202f405c389531586c60e42989c49f24c14c462d285c2a61f01648d0530da5ea033c0448360930f254c1ec8986a6171b9c880c71706c64402984c36305d6407a983c6a3260b1d7444c521da43a0fe2981d0f90a091b5e2178646865f03dc0748e04864f0c9c36b832e9cd70ac415a8e6aa60300f404952ff8a02108297ec8790fa94bee1459222a2130874048910904dd05f60e7817ca5f30b1c1c152f7909e228a97ac08b059a033a979c2d104b54bc607f81051be11dfe02f877ea5df0a2c976c21d04dd4bae02c8038a5d316e4973c70b0dc94b9605d80b90d2d4b8e34f82faa5c3078c0888156a5bf134496ec45d08194a9e22b92a6a18307248608148a5b718ac96cc369062709b41ad430b862602e418552d786f20d6a2aac5550cf21cca96ac461205d4b4e33886a2a5a3403439952458e4a152c96192d106d24912968c72520f54b3e42c92cd8b461712965c48d095d4b262f092c78fe6214a961c48d25854b1642788baa58743bc257882d116d4b061ab83aaa57f1d0439752bd8a761cba95dc7070c2a4ae639e871ea56f127c28f52b58cd61cd2959c8430f5e4ac683881a6a55f0b341c152ad8cb21cba955c4610d314aa638286e4a54f0f1c20452a58cc61cba951c85710d54a8632f86cc87d71cf439743e387c600941f5529f80a64a761e083e4a53720c445152998e7e1cba94bc5470a5215f294ac89321f948fe326923ea52709f4948c18906c14a3e41588550b861b64256450b8aa6142a316c64b0c594a3624c84bea51706240e0528982a21c3427352878e1a0d12942c87310ce18ba941c6e30bb201641e183e4a5031c340a88344a4ff200493ec89521f949ee13e8360a4db49b4257462d8cd618b293cc5b10c7d49de1b4927583120d72939c82b0a96212c2bd52718a8e141a426d243109949be377926d906249ae44d8712a4d320f4933c82d095d49961b4835ca4c714e4930c1890a3d497e3a2872ea4bb16d42d98038a49b14c492650bf85fe42fa91dc52b2475496e3899259a20a0e42108c211040a033a92bc2eb052d) (q (ReplayFast.packedGroup 6 0x65c7074d958982353420b88c908de01ac034806700560074014816f09da36541f48d411d663cf40ba80ff1e0a223c3c8904b0ee61dac8c88f811b5608f26cacd95082e01ac7ec8fdb09a6132c8e04dab850e0a9443e8e429b2b17547fb84d30996173c3724d7b918221426b4c4cb0dc9359e307870927ad356e37787329aaf0c8c15e90c09a9b2324032806b1bae3534233846f018e030c0b781751a8635d46ab84c10ae1355e032806b00ce354c0e480ff00d2362c06380c30efe0adc15e8d991b8215bc27f835910f6358a6a6c06500d6031c06180850102374c6b189978a3215ba464c46d1192265a484c4ed0ae1232620a8467018e030c03288c91fee36ec9fa84c1121215ba4a6c02b003a197c1f34909882a01940b78d49124a3fdc4848175122d24260e484ff01fe21ec0a28d690f22146440c8dc51bc12326208841508ce11bc06380c300ce019402d89090e8a1aac35e8d671b9635346ad85711b72355c6d5816f02ea351c6bd80ff039223244a68deb056a1d524a6c0c501860c741c1894c9ab7377c6ad4d4d89fe01a4033806500b636146c88d4d1b2a360c28c82b51b1a02141db8421103e1e140e481751ad5356e208841508ce082c0328db11ab6373a6e5c46f08ce105420889090e561aac35e8d670416031c06180651b9615c46ef8db11ab713b46ad4ddf89da349a6e5cdcf0a3e4adc6cec4b709f9359e06380c300d2019c032805b0ade36e46c88dcf1aae37ac6d582bf1b3a359c04081cf224a1e740b781751a8e46546bd4d9d80ca01a406380c30ade36446f585dd057e019c6ab805b02de05d46a38d7b277603fc0e48ddf010a0b943aa8d9d06b22532484c411082a119c10580c7018601944848db11b9e356c6e5856ea0c714fc89a4dcb893214dc0b784be9ab701942088067082a354427e817502de13046b98d41039203fc0a287911032356c27f887b1ac214646e58dc5876e10826adc0c7018615ba69bc1cf2665349e015801d07c92426015801d12120f924e9c5370e5d242648489d89247248c69c8d23033234da491c9231a4e066c6ad4923833a065c6924909805600742e883e691b7024c8e3811c91971dfc27688ca918f0afc1588dbd0d5e368a105c9230416236c38e88c713a613e448449d989721cba484c0c5016a01ac0348065005600744ec8db31e5a4fac1f4861512120c449e949d980ca00ac00e8415082244ec6d849d38e3a01ac032802b003a13e427989b113b2184c30a89d293b3240c4a380c5016a01ac03289cb06220bc46d184151ee5274e4e483e907ea26d69f58db2935701946dd49a580ca35224c6c82b109625be297857c92d30064003916892cf15c46bd492580ce01946ac491780ca35f246dc923118e3fdc06380c309e615c2463c20b018e0314061835727ce0e0c490893706da13cc2b88f9c8e9707bc0bc420b86aa13e43a0820b0e3e48547de43d78cbe1762126c04100ea0f6c40287668417082c08b83d712c6255c279895d118e1d2c12648c780d2019c1a0836925851d2e49184f3018e030c034893327e10f5e12686150c22082c08b892309e60f5c3a589a308da26aa3a5c9230e9611b446343d79246105c9f6424d849a0f5c309899687af13cc1058117049a236c48b896713a626d41eb89a4922f082c0b584f3022e1d0412688db122e255c4b7895d12d214bc47c848d095e24444178655259d245e105816b09e6045c3a0824d11b600740148917135623e411e49178e821d2c29783d9096a20bc4148859106623e44c685a30b86195448b848d20fd23e618183ae91b7258c4d189c7139613cc1ec8613118f26c44e4848d20fe418c258424d80560074491820b07d2045c032824d12c6268c4e384f307b219444d8848d096220bc41488591066170c9a184151b6109363a0811708da255c4b384f30dd614bc328895d259620b492288008417082c491802b003a09346a083e90c22185427988c708da1d2c4d548c780d626c44e483f51ced1d2e4e589d913760f5e297848d20fe418c965424d8416019c032896312ae13cc0bc852f12ba07bc83d420b9b8a00fc032806702f2082c0f7892301be01ac02d802b003a4fcc12686130c220fa49f588c712c6255c03a88db11f225bc4b3852f0ece0464328857d124a212c490928f04820f5c3a7424d9b8a00fc9f9806709e6248c06f806b00b64fd47d88ead082a03fc463807512ba25a43b283f70e9609344928920a7eb031c0618570a7e713cc06380c300d24fc62b88f32a7df07244284dc5818e030c03284f31b894fb6491806b00ca10446d94d4180d6350420a84171cf9350603580651a8610446a053eb882a105c7d049339266242448153d1805600742e883e8a6f319449bc4ff780d601947fb84151bd1242630a88f908da2422492c707069e2492930c2f1072924ce308861527a249842368933048e276290fc3b3243d4f4630893d0a7d31f8c17b52619256091c4e45215818e030c38285709b8b15c46dc49a7818e268605a8480933f098c7bc494d80ce01946ab83231b89248e27989230e3a031c06180690ae23ccc491894d0186031c2b8871d00d63ee49be8fb10bba3efa4a6c9230e3a031c06184f909e615c406380b5005600747dc84870c2618544b489a713a60fa41ec8fa692470d5c27984f927ce48544a689231261253690a93e70186) (ReplayFast.packedGroup 6 0x1aec39785971a8305bc0328d411a893a16394872d1392167a741c16f1a91356635686989343019c0328d51082235544d08d589cfb1aec3a5806b00d201946c58d890822363c6c989a18b22165c4e4872e8d7739f435d89a11ccb165c2c8872e9343031c4d086bb9cca105c35d806b1f5e05bc7424e818646223273fc70909cd39f673284170d7639f40b7806b1d0a27247444e7d9cca105c3a580c7016a01ac72689c720f539be2cc89a69ccb1aec3a5806b1f4205bc73e4e578b5e176235dc3bb0e96104c20a8e830d7605bc73246bb80ce395c26186ba9ccb3994741841508261d2c1dd80c7016a01ac03480671c9a3a9c79584831d021afc7b84e659d061054209874b0776031c05a806b09821aec0b784f10902393235dc449018e02d4034806700b639fc72b8e65134e120c35d81d70b221afc4e58e6f1bfe01fc7434e8d8b2246ca741c4130e9601ac83d816f1d051d2e06380b5005600743a583e5097a35348ca84151d1a13dc240519580ca00ac00e83e5097a35228b4c06900ca363c0718d6aa2771d743fe86a30e460e3a7e3d1351cf70e948f98d469cf305d40e147578eae11da3a5c74b00d635347444e77872e39b63578d468e9705bc3a54e5d8ce20db49954e55934e164472a474b805600743a583e49cab372c906474b9cf201941dd80c7016a01ac0348067097a34fc73b8e551cc639ec3a58e5d0b32121c35f84ed1d0239b23a5c06700ca1d2a73cc06b00ca349c25e8d3f1cee105473c4f8580560074747c4b907c93a2e06280c30e8e0e0a743c0dd04c60ac4428877f0eca00140394e818986098c4804e6b843a4262733c2b721a5372e06380b5129a120a6c0c0c7016a120a458c8b121f9359e2c191b293970074898860b8cc21cba25dc06900ca0ac41578d80877712ec1dd80650c16272c2c2816f1b71351e06280b50621272e1dd84bb0c16272c0328d47082205bc27b8d271b61351e305806522760eea4bac98712e9272e3058d4707752336295935c8c1712ec1dd88cd0c15272606380b5138f1ad424148cd8826105c1e9806b138e161446649c780d6372a305c4bb077601ac305858502de13dc69393eb1f49268e77b84151de9240e78284151e0d182e035860b119b05bc7d8460b882a182c2c884f71199236e7e3921b1f09233606380b51a4e3f9c8d984828c1705bc7dc45cb9f4a16147d344bb8776182c10589cf11b612ec4e483f50de226c438988931056172c20984ed134612d4299812f11d1172e1dd816f0c16082c4e784bb13921bc43898891201a236c03480651b0a177439944bb91b6182c10589cf119a0eec06380b500d601a4033806500b600ac00e89031ace12ec0b784bd232a353c27e816b07d213043848d6f0c1e172c24389cb0c1a36dc2388667087a355c80744bb8c160eec46d8d671206031c05a80651cce36c42088db7090e183c4e383d90976268a733c16f0775359e481806502de36ea481c20b018e02d4035802b003a1054481816f20f63eec25e848709fa359c1f44903920612f46ca49038826105406380b500d6240c2438dcb82de3932481c06b00d2240c0b78e4d1e561afc6e549a58e264b4444848db87762694035806502de36cc9f588da86931c341a44d4780d601948e349a587762694035816f1b2a3eca4d2c137077524261918fca877701ac015801d077624247428d41231a3a22484c06b07763a1c2c2860b07762424032806b1a8601a473380c7016a121c35f8d3d1ce124260358e888777031c05a83bb082a24247468e8f0b0a1202484c3bb082a26944d389091d1534f613189029213104c20a8e7f018e030c4848d94934b0eec2098415134a161473f84f71b292696740875180560074265c4f707c90eee0328d4900ca351c4d284f11a7e00ac00e83bb1a8a350427683e90996134c2e586e4877713040328d3b1a79087e110821f0ea10ee62ee82bf21a243341ff801707760ee487183250642352e3898751112134f60ba8d38934b01946a38d3d0b0216142c384f71a8a35044d293d10e5d34f603293f51a8d182e06380b500ca15d4464860b22d212046a24d3b80ce019469a81c9018e02d424380691a7601ac6a1805b0d7e4df469e8d4b1cd6038422585dd242a0ffc00980170efd485640790cd209643440078144a2d315d48b451c782de36ca8e0c5a50c9a17128cac06900ca05bc6c244bb897646ca8b4c60b134e0194464913b82de36da89ac0c5016a1adc31086630619430640c87bc9bd70af43e1460b8c160c646f5460b9192031c05a90c109023a32303c60b0dbe181a860c8c9018e02d403590c109023a12860c8c90056007420989a7231a39fa83fcdf3039237ba7fbc03d217137ae46480c7016a37ac2408e789bd737ac10584fd097a3fda83dcfa908263eca7fbc06b1192269c726cfaf1c1f104c7d24deb919213b446d8413134e3e946ca8fba9b97098c7b84d958056007489d48db80d6269c7d748c991b601ac46480651b664fac0358fb31a9b00ac00e918c91b72324035806711b6372c75d48db9b2a23240b780c7018601ac46d85711d0d236e6ca820b08de23246a684fd095605d405a806b003a00fc07f8dcb1e22072446d8e4d219201a40358f49007e031408e878b0f1a1ed43b581fb23220e148838f8a91b7067446d4dcb9b2a4fd26d5cdab1d8a066c70c4dab833a)))) (q (q (ReplayFast.packedGroup 6 0x1a486e8ee282070eec080803f00d601a4033821f064a10741de80ab0392072c7548e9d1d723a8420b88bf2322098c7598ebd0eca1d9c38e90b5213e349c255811d002a040c127832b09ee273a1dec101077601ac034806711be3d1c75c8f892322098c15888c10779237e08083bb01b600fc035806900ce105c45f81fd0f6a1da43c588e323223a7479e88df1e95238e03580671f023e3475088df9b2a03fc3a9c4ab023916b6035806927a63cb220ec815083a22fc08084170b5a0c941dd80db007e1d4c07f81c9214122fe2ba8d348ea701ac033802b003a3acc75e871d27ba3f1a20ec325043e04041dd806b00d2019c7d78f471d7203fc20e8385072e2424886441d80d6031405a83111fe601a40358f470d5e3fd415f841c8b5b0c9410f81010776045c035806700ca05e42d688bf1d723b6c0be80ff007e1d4a45fc8bf02020eec06d803f00b6105c4e5857509ee13c427d8d3911be238c47981cd087e123437981fd0e261ed43d888910ed21e4c428883300e6132444f82431a3116b645f81010776036c02d85ad082e346469d89cb0aea34e40e6843f2345346603580691e7a34647a54d3b80d60af415b8d3b06b20e5c20c8e6d1ecd34ee0358fc31f9e34667c288358e3a3f1a2d6c06b00d23d1c20e82bd056e3f2c1ac8f64883b01ac0348f4701b600fc06280b5083a124e1a98308883b0a1c152829d1c9644247b243bd839203fc06d803f00b61d943b3876b0f1e214484f87b7111e04740fe84c1095615d42a4820b09f90c9610f81010776036c05a806b00ce00740ca819d032e0c9475c8e4b1db6072404e828721ae019c0358eb900d23d1c7c48d412322098c3e187651f961f341ac92ed1ec90c961dd819d032a01ac05a8067003a0c9404f8e0c864b06541dd819d00d602d4034801d064a027c710432583920eec07f81950202105c69d819d01b600fc035805b106a346471c8e431c9e1c747c28fc71c6235048c88263111a1f0c3b28767064a0c84720878f06b2223c714808322b21d2c4288493083a16b41de4d4180d60ac415e82b71efa0d647ae4d3b832a01ac05a801d013e36aa69cc4f709e213ec46f88e311e6123437984c5106e49aa4e5cd3511d120561dd811700ce01940bc421f843e0724033806b039a3aec2c289a6843f031c05a821f0901106615f82b71ed1087e69d821f07ab16444e5421f82020eec01f87b30ee6119408b806b00d2016c9108d39117e13dc27884fb11be238c47986eb091a1bcc389889911222054419841909920f5407f86bb0e9e087c7104d3f818a02d41d283089a7715d408080db03fa34e60618195004e01ac1dd8d151b56064c29a819d241a393c2c28e849a2b065441ac0b523c1040603580650776019c6d98d5301fe04040ba8d75039205143c987b51a2a20d46ea85911a76035469c4d3b8b2215d4032806b00ce354c0e481fd033a34e64e58d2c906b15d4032806b00ce354c0e480ff028a1e4c3da80b5003a038c41a81fc9a2b019403580671aa60eec6d9810102ea35d40e480ff028a1e4c3da89a71baa038c69a81fd032a067468a8d2c9a6b15e44644d1580ca01ac05a801d013a0a1c68a88d11b313456032806b00ce354c0e480ff028a1e4486a80691b160adc97646bb833a1aea468c0b5003a0a7c04e474b810608743a746bb81aa024a110c02b003a14ec1f2410180ca01ac3a58dd50d7636cc1dd80c7018602d40158027003a13dc27d817511a208842c085350a7a375c0c983e5085e027c6b18dc91ba634b4023810091a30eec032806b1b661aec3a581751baa35d407180671aa607242ba80ff00d2362c02d8d1503fa1ed43c9889f24220c744684d1580ca01ac1dd80b5003a20d2468ce8b1b8108861dd806500d61aec6ba874b016a00742cf85431a4e37241108835832a067404f8d2c84430eec023806500d61d2c6ea80e300ce354c0e486bb0aea03fc0348d8b1a2a016c0fe87b50f161e4c08e889f091a0f541908325098a20d441b888b1136088487e88d10035231e0ce91cc8e971d2c03580651bb11d2e6c08e8d0d77031c05a848100ca01ac6ea8db302ea35d435d857913011aee03580650982031c06185711bad0eee035806507761aec4638d410e9634d40b78d429a6b34d40328e829a6b019c032817502de34d469c84c31a751d2e06388c7016a350424386bb0e960eec035806900ce019402d801d1a7e36cc6c28d4f1b6211246dd81d709860ecc9be86bf2722368c2ee83ff1026356469491af2365350635d874b00d601946a08db31b6210446db4d418e961aec6a052b780d601946b9cd731af210446ba528f80d601946ec8dd1082237928cac4111b1d39f669884111a5535166d284111b51231e35d874b0776231c6a280651a8216646be8597232a1cbc2a18e849ab301fc15880d70f09351646386bb0e9601ac0328db31b6235bc20885991b6d231e73e86bb0e960eec0358065039a35146d98db1089236ec20883b31b6e16446ac88c7139634a2463c0c7016a019402d807f01aa1e1446384829ab301940358db300ce353c2618449018e031440983ff0bb617746ac8dbc9397165c06380b51396120a6a2c3bb0a8607bc3a586bb232a3514032816f1d0a35228e3c06b00d21c243044975818e02d4241865f12e946562c88d409d13019c0328d511aab10446aa4d458e96) (ReplayFast.packedGroup 6 0x40420983bb020605d407f8f091dd61c748c882630eca1e3c124890a87ab164424043b9823e040420983bb0206016c1dc859b134e036c07f80c5005600742ba858509ee0f541f281c901fe0fbc3c987b503fa07fc0ce83851c8e44cc71743d58aea072406d80b5003a39541ea83ef843e484446d8fe68773072406d811f0202104c1dd80ff00d2269c2c284f707720fbc10f8e551e810fbe2ba80db016a00741eac7930f6a43240fe43b98b0a15d40e483bb01fe04040348d271c3e3d040ce90b1043d092e03f80851c4509062d6811c823f040420a8413077600fc081817501fe031c061806907aa092c1dc80db04820fbc7a98f3f0e3a10740398fc71e4a124c08f84ed0f0e1e3c10f85711ea1107620a841300d23cfc01f80ff08390fbe02d859b082a02d41f790e91f260a9469f459b8392036c07f919104c60ac43b287690f1e42d444783f507e248da1f7c1c901b6104c20a80ff00b61c746a68fc71f06464413182b10eca1da446090d10f1e0fc444742418826105401f80ff00d209047228e251ca6047c38e878d0ed63f1c8c88e3284831054209806904823d4c6a68f3e8483067403f80db007e03fc02d859b00e6469c0e480db007e03fc44f888f048609041f783f1216516b625584fc8b37067401f80ff0f110ee6209841500d6240c6a68f1884970eec080810307aa104c0ba806b005600741258e8f1205092e7c281030202104c20a8fe30e3a01a479f81c901b6149c1dd803f01fe031c02d802b077214e429f842f09fa3f7c260808508860edc447877f0f221e643a7881304960ffa1dcc1030202104c20a8fe30e3a34840348f3f0392036c1dd80b500b6007404f8e4500fe067447488f321fa226c427857b0892130c6ab8e8707723f147c18e771fc90f5620a841302ea031c061802b004e0f5429a82210a7a16040c9842f1e0e3f8476b8fdf0986140443d43d589f613dc209841507aa166c6938fc71fc5166e7c98d951f050f5627b841508260f54249c06904c63d4c6ca8f3e87ab13dc20a841307aa349c7f143d581ba00fc0398767213e1d942788415082605d407f806900b6047c46089011e7e3c1c1f882b127dd092610f92111161040e032810307aa36dc08084111b6235344d541b786d222c200dc04300fe03fc0e486bb01aa1dd43b887930036214412481428207040406380b5082a040c06d81b71f76450477d41b78206036c06e80d3020210542498f771c5a06dc7744493818e02d48f38101082a01ac7268f8509261adc8f9449380d6040420a810301a638ec06d89a3018a02d400e917b0621040e0808415077601ac034801d0052040c2498e4d1e623eec8c88f771b2a175425c823d054e47c439744938776040c0808413018e031405a806b00d2395483d8f2b23223dc41d0d12d0d7e44cc15384870b2248f2081c101082a031c05a81031f76450440a41038eca1e3c3b38101082a0eec0348067020620541ea8eab1e6203fc9088f9b0742162410f8fb887430eec080841500ce3aac07f909f007e00ac00e83e507ce12ac25c85d1023a065481c83a10e5d0f567378814843f075c261814482071d943c78101082a104c1dd80671f4a3a9c07f81030b32172c77984c3111d040e080841300d23cac20a8fa50eda1f943b28817216a031c06280b500d60194014848726fa1a7435f93911ee2112c2ee82b504c60bdc8698681050e4cb47af4101818e02d4035810102060f5410f93eb0925087e03583d5043e3eca249d1411f5d087e1dd806700d60f5475480ff020200fc10f8787023d087e1ea81010776019c0358ea901fe040c7378faf01be124c2c48fb103ae10fc3a9859b0b2616b47b9839d043e1cba2d6c06b00d23cb402d8263056235ea249c10107aa01ac1dd810300ce3aa47378faf01be01a4796805b09263ec40eb843f0eee3dcc2d682b1232235ec3b2477787aa04041dd806700d63aa407f81031cde3ebc06f84931f62075c21f875300d23cb406280c3016a0e7410f8219032a1ddc0a2814309820c743e684b90e5e1af418847cd805600741f4893309f91dde08083d500d60eec01f80671d5203fc3c8909f023a12ac6ca475380ce01ac75480691e5a016c1a08f99057a0c8c461875489270f54035810300ce3aa47378faf00d23cb42a1820b1192273c249875306d20c8c1a0892a8ea701ac7b981ef1f320e744a38393220a43f2249c10100d60f540818e6f1f5e150c46480691a7a3cb220ec767213e02d4015801d013e0f940ca8752823f3654255811e836f031c05a801d036e46d21eac17502050cae175836307290c967ed84171fe5087e06280b5005600744a6830f0cc60f9a081c101077601ac0818ef5043e3bb419282a506550ef61ea8480865702d400e80a0864b01ac01f8e1901a60c94195877501220a1c06280b509250cae192806b00ce3a4c07f80691dc600fc3c58793023a48442558eff1e26365490d8f05082e3c3a192c06b1c32019c74980ff00d23b8c06280b51b560cac77f81d5057a0c8c90887970fe20ddc1c28309050e0a741928ee68657031405a806b072e0d64773912b064b01a40358ee3043a0adc069826f0fa61ddc43e421f877601ac03381031d2603fc0348ee30202464415887650f9a1e3c9088eff043e0c9470c8dab06b24bbc7734325877604040818d15043f01ac0338e9301fe)) (q (ReplayFast.packedGroup 6 0x443a024c04905e525a60f3921692cf013c8d7422d8c7208b24a6d0df086212641e084be928f17743a6493388ba1344918492b83122052492c22304b5245e32a92cc84c30b14130477b8ef6000c009921c9217088c12f49098ca2170a480c6a5260a43f247dc76500e923ce852807491d303b405148e388b60b3c31d86948e9b25a43a648df88c207b42b746cb843a1b2a46dcfb71f82189c7b148d191a2236c3288c9891b73294468c64b0c9a326a467c48d0991232e386870b0815232641e884110ae22ec2e286d30e6d231e20a8324918b19c43358c5a91871c2c2d78602917f0d8414e9056913f0f6454f487ba7161a8a431c29d0baa20d6112823c902b126428f47eb81b2110485347cd8dca0f143c6c5bb00711e2637789a48f0f0efc8dd47778e8a1b223a9c3b508411d462f793c28e9f18ec218474b88b2265a349c73d0d230d5c38f46358612198418845e78a7a172e3a1860a8b5b07a41c1459b8d22033434945978ce21cd445b87eb10c60ca436d85e08997168c98d8671259112ee36f86e3210a12e6162825c895744a40c0446f8b464e8c42541018bba4f2a00dc46f00360404255841500ce031c05a802b003a12041dd918d1d8112ae00d846f0202269c1dd8d4d124911be00d810108de12ac20985910b2e019c06380b50e5e372c4e38eb6895711bc00d81011cca372c4d0446f8202006c3a883bb80ce3a2420984151d6909262088de2823f14ac24784ac823b1c74310410386da22c200dc1010776040c08f801b023a092421e846502ea01a4032846f22d235ac6c68d93117e02147c2871d09563f1c6c144ab80ca01a40ba8d6b039203fc25581450efe1e4c15984bb0f6a361c0fe819706b23572255c06500d2031c06184c1098636443a8857088df006c015801d0996006c6ef846e89271d6c87e446f82020eec081811f00360474124843d02ea03fc03284931aee245c0428f8509562324236846f03ae130c4dd877f129a0ac473d8d6c8957040c0ba811f0202019406380c31362130c4b3449382020eec081811f0036047412488bf1301107697b857e8493395412443f18b0a13fc2b5424982ea01946bc8f85049236a441a8de4849301946ee8443010a01a46c780ff0562027426084c31bc61d449fa411d8036047c0818175077603fc0808117018e02d403480650056007472a83e5085e12ac25c84f709da0fc46c78d79039209246d4811d05620384698809f037a14646f184490986232a124c01d003600ac1f380c708620f9427b84ed07e2196c25c8e55023e040c0628065074a09248838d3087e304044c0897909862322124c01d003600ac1f380c70862196c1f284b9095610bc72a811f020605d408083bb00ca092408e43bd8d06181a08ec04309fe03fc6bc81c9033a04743c3878f0f36087c0bf8de30a323592124c3bb0086047c081817501b239ec48b81c9117e231a02dc5190325006e08f81030776040406380b50492006c240817500b60ef407f858509ee0fc44ba8e6487e3072403480651b1236946e782b101c2130c224877e877b01946be89c9018e02d47328480877316142b8409d839203843bf405b80b6031c05a83bc80b70204042807f018e02d40328d251a5e4f3c69991b313924834243401b8202047c1dc806504923514158810302ea4adc07081c9077603fc02d801b013a37341d980470926166c20e83f103f61d2c0ca819d1b36234473e459b80ca020c04088c51b3635943a283590759124e1dc82b101c201941c58dc3276a01946e68047076607241dc80ff00b60fc484f874b1b3616b408d43f18f220fc4892409d8202047c1dc806504923514158810302ea4adc07081c9077603fc05a801d082222fc04e838b1b7e166c0fe8195033a027c73e409d856203840e4806500b607fc3da841d0f26020c04092111b2e35841ac8dbe8037040408f83b900ca09246a282b1020605d495b80e103920eec07f805b0036027445f81ff083a0d4c462409d87720ac40ba92b701c203fc04e9211064609063cb87f1245102760328dcd008e0ecc9478175256e0ee46e18353039203fc032805b118a10740ff81fb0aea16b42498d9b0e96449200dc065023e040494780c7018a006c225843d0892110c6f38de31bba124c2c385810c6a1a5a00dc065023e09240808d45020605d495b838b003639f41dc82b101c207241dd80b500b600741208411117e36fc2cd81fd032a065c04e8d61050e0d646cb821d04de1f4c9a0459b839203fc032805b083a020c0408d9706b23582120c175256e0e2c1dc82b101c24a3c38e81c901fe019402d8dcd1b860ecc023859b083a44943a58d9b0b5a07f42ba82408b5b01940cb93b28b37233c17888c0848303fc3bf885109821e1c120401b8202047c1dc806504923514158810302ea4adc07081c9251e0eec07f805b00fe067420e81fd0aea22fc6e683b30036124e03280c7018a030c22584491bce378c95585ed0bce35a42b8441d8f6a1ec43c9885107e30fc40a243ef81aa472a1eac3970705092608f810304924a3c38e82d711f6047c4cd90fd11321f2413543b980d201948ca8d888493031c05a83d50d82360208fc3b9023e0404209810302ea01a41248e551dc109261dc811f0202104c0818175018e031405a82491caa3c2438e86bf226644d424385910749092608f8e550772) (q (ReplayFast.packedGroup 6 0x20eca0bd353282b05ec82b5413965e2f741b18889201a26941798b8ea8234fcc5e68c75163e503e37391a6a81b21a4a05d00d25b550263758bd11916469c59151c78b5e1c248e386e5280f128480e488585d62212a02c34f0635500e41c8504a4e749cc82e50fb8df2152c87d540185e229da9ffc05303814ff63358e82a55f0d84957835ca7f70bac35153f9964a0b9c55853f785c64f928abc86d22ad4fd622c8430a2f708949d64c69a2f631a29f9cc710c9e2c7a89ec1bd227a07021a4c15106914fc6011803707c931a6635852918d14fbe2d792e6a7db321c3278b22a6a7123c9a953b99922193c59245b58b6a16cc9dc4e898cd63a229f3c2e70529165e37d8596a7c714bc2958ceca7bb0b8c1c753d799da123c65e53d388b215c29e4c4070c0d481e044802f26250f869e483e107be14fc09e920704664f469dc89538036254a9e7c5290af6383428353c98a7e04f418d84bf240e126c24e823b27914f2e0ef81bca79340740ba80b50142070a9dcc039030a4c4a9dbc0bb0ad5481e0449206a76b033405d830ca76714a45c253ad85860a12116c35b045a1b929d5c3c108612d865b0864f0c962cb296dc5a70cee4b6c9955335a66a193c3258b64a747329c3278b2ea73b4f8c39a539197a63a0c5c3538b8aa6356a9bed30721f94dce30486052687117c203533d83da0d723fbc54b0f110a5e3ec87f7071e0e541b481ef06b6070c136808f052d4ce6224921e879f0f3c2ec53359a26194c5b14ca58a5e14a465a4b6196c232927f0c5311489341e1e0843496c3194c5954b5996c2194c3288b5896c3341c32a8b609bc73f847f884131bc54cce33386c4834714c40d14ec18a8e3b02997c36d21dd4cb6645852919294ca638585bb0dc94c7e679852919f933562a9854719a94b4637186e125a145668ac810d06c14c4e1b0835d059a0a1297bcbad0a522e92977cbd30a522f42976c52913cd4b8e510852914454b4612b860ca593154c66752b787a612fa955c65f0b5e183c2ec52a38e121b928a0c64d22814a6e1bf835aa50b29242988c949d1f0db438b8e8f112215dc8069074a4f332342988a40a4e32f4c2988a1aa4d714dc24c805900aa12fa92cc547107a22dc4e49247a10248de0bd9264a4570db480f521785c6407a314c6770c52426c99550c98cbe4322909c64d18d91d6e3ad87128c6b18d4363520d8cce0b5c36451f78c9a405c98851f38caa21b242dc3d91a5e4dcc42d51f18a7a3c928f1c4c30efd47862958c82a39b0d8c74751cb84b618328dac3d9184943ee39990fb0af546be1ec84aca34f1bbc1b18714a32b0d8c451517b8a5614bc64051698e1a4eb28acc3611e0e064a8a0c64f160944d63f98890a24f168c37890189b9b169c33b8dcca24344843664e33a24e1b3241bc84f106e20c437c848d0a9638ca896c70b068d25be2a5896ea253146c372511f8dd64a6a886c6130e3d442696c8734a20b0da41ad50fb88ca199c36150f18de21c4a874c6670d91437602880a4a1a70f349d550c98e7a185436150b18c1e181c36388c321194136326904c8c53169c33b8628a14b03e418450a186f20d7284fcc990caa2caa826c64f164d40e681c8a3b0a6231aa81cc52f0a6628fa7efc051013d3f1e0fb90f09f370db41c84f7d8c9a2f527bbc64d19193d9e3268c9c9ecb113c22d86c89ebf129c0c8851e9343113c218498d8a9626344d04f51879a10c27a0c3c708ae10c2792c19306c13c1e1c0835a9dff16943268eeba0861712774c7090c193b8637c855321b53b5e0658382909b21342be4ec18a96332a755c86b10ae4c424b9c01b12e524de00d89369d3b07dc747c36d1b293a3637987149d1705ec0df4e8988da1a82742d11f0e253a0e37d836d0e69080610080ce9a97169c3788d4a9cfb20c442d4e7b879e0f042ec4e77a4fa22da737c3451cdb078c08881929caf116c34b4e5582f60d72723c6110b5e391a729c6111cad39361c083449c8f1c0c3014c5d8cd619dc62e4e45840e4b02720c48f272e1bbc9234e33895a1314208857a9c6300e4717c4a30dc933462a98cd09c4b03948a34e238c9a301a706c8391091377e3a1859e9bbb16bc38190fa9b9b0fd42ef46318b4e19dc318496fa1de4b144b74dcb87b241726cdc8c518c1365e0fb8d95a4b21c5a6c8c671265510760fb841c9b1b19443934d878b4a35da6c1d2a30b8936063258d0a9af71bbc9a54d778dde40626b6c2cf0d8d35ae927862c9ad3006c4ab4d658dd235820d1c1f70345358e16786c49ac319342d292849abb344c3288d089ab30b3c34b4d4d81be4f2240ec4471039351602c918c9a83035490947cf83a21f3a3a7c45b0e9d203606f880c9a7f01fc9dc4d3d81ca4b8a69dc061265d34e6229933c9a6b075c826475981be1d62467c6f3119d231e23288c69a63074c9db4d2f8c9a4e72693c44b2669349607c931e9a430b1c9944d1983c24ce268ac0f92259272e021922a8a17124428549c98a5249c24e3c0d923ed26ee15c826e915b038c45648ab81c222aa454c4431151229615d88a49143018c450492b8a6e24aa431c05910c51d4e21d87528e97079c3a549b183ce016a35dc0430d7523e63a288f89357193498849a586da41d24d1c1ed2195268629792ca933714e4989499783c2478a43ec0d310f925d632d9278897717ac25d42f3825e) (ReplayFast.packedGroup 6 0x228a4a6c10307c20ba467d8b530c9e41cc67e86e70b6a0bcc6038bad15aa0d8c171922a85d3040c1f082e915e2253467890731a12415c0bd924909da33624a6c53f09320624495852308b204f44a64af187c241cc08182e91a1232fc9fc93a319e10ba62da8af105d213b408183e127f2508a174c2e909da2bc2174c2e902060f849fc8b330c9e0bcc59f8b4d17292cce59993a316912d3637a934a95e30bcc5784b3f974e50741b193a316652bc6174810307c24fe4578872525ee14a47478bfc95e34fe4174810307c2415c0bd8b9b169a45043278af1167e2d241b6942c969b2e7c6658bf3169a2e72564c54b15912e565ca93a317492e9e5f293a317f92e7e3738e8c973750749248bf306c62cfa174c10320e60f8482b8189263e33cc0bd8b5d0c9e0ba41b18b4d05e62ec25a6c5470df626941b688b521b620ec368901095d71d1483083ae929b14fc4a64adf8e121b943c6c5b90f19228e24888a31dc2210414cc3691caa1412081c103053232424e8d32900710a662d2864d1aee0a624e7c5531591240637a8b348f9b00dc11e4299820641cc68287df0532415c3e6818919da05ec99689008f9b04f429f85a5139e125c25f83d300b2170c429900d10be4b6c68087090f99240614c853f027a41cc6828b570fbe33544e889009593224c448883b201a491c28247e99cee43ba2aac1891336159c957429789324c42081c103053215542da87e8820704f418d8353052e415c0bd8adf2492151c17984ed15922bac0818afe95931bbc5a68ac917ea2e7c5cbc36327ed2d3632a931895bf0a5c82b81890dd20bcc56f8b4d18022e9c32a83631d1e440256fc4ed15be2cd6326931895bf1bcc37a8b9a852f04f418d8353052e151c8398b35182a2d8c56f836305c64f941798bb6966b14a483987df20ae05ec37485a50b8a3bfc4298839166927463748363232a200442088570a0a26ac24592b6852f04f482b818920e6274467b8b51180a1f7c29f8ad305c60a5c42b935e966b445c2768bf906c62d124e8cc0506c62d423f4d3f9274619ec5a68c010caa0d8c9f6467b8c9a361a2aac5b527f250cc14c86ef0dce155465a8be9166a32942a3836321b60db41798b968aab50cc6c38298862b0e0c16a82d10c0d0a6614c907307c23272174c5b518210a662da9073053234142d28b570fbe32f43748c0d06c642ec9f18ced27ae21b444488b510be4b6c17482f3175d0ba61b1886d116a1fa44e886fb06da2694741901b0aaa407c77085570cf60c5418b82e305d246043bf8326a17741cc14c8b57181a0d8c3ef818906ba0d841b4826d15b20b8ca10838e9ac31f5c3fa42998b6a0a625d5c5470a5e403441c923720e9270e25085b925450a263358288853341cc3ef82f305311f7e32a864d16c50a6665e907327f20a645a88b0d15ee0db4a0a9438853341cc65e93f90a5e1ba414c8b71176e2eac8ca8841282d0a6629786e9053230541b6943485334fe429786e9032a50ec1ae835b02f609b437d8bdd06c60db4436872710e6358486d9439116a1f7c42c80850aa2153c4e18e8305320a544d5867b01ae011485d543ba7f214bc374836920ae05eca1c8c0506c63bfaa1cc52f0a8e4d4c87c9074997b16d48398cbd16722fb41b194330dd24fe465c85290a8e21b445a89a505e62e623adc2eb0eb550de3ff87708ebf1d7c87e42898caa1ba41448efea86b30541b1901f05c62b7a144c28928622202755ceab284d50ce32a864d166950c642a935ea85f0f6460f487b8c9a0bc443d935ea85b1be4248855326061cda8a2c08d228950ae0bd81bca85319ac39990d926bd426ea13909b0e71443617182949b071cf4383834f22192d6e17886a28513169435182891b06509a5accb590c96193c3268b5a8f9b0614044813d0f9a12fa59dc5471675509e2d2862aa62314e40c492630a464cf49e95043a0864c42a12c29910bb1f7c42e54238a5e14a465854218fea1f5c14a541f88b215aaa0ecbfd06c62d22a0dc363203d506641c9116a8270f141f3504da09a427aa08c6e91dfd503673e85c8a81302ec2b851958c9e46521f0c3e127f3062482b53ed8dd614bc93f52498de64922982c0cb0901490e17192078e4e407c3ef831386d20c4c14a51c785c640128d3c2f115f143ee1b6900e9d134c14352484b909622d487d4d6985d60b9c54a4c678d462204a06887e920330342dac35321e50f862da8c87120216d41f08c91274631c2480c5b520e6329a2dad1a70b6a24046338c8098ef0b9c3514c67983a50449f690fd11321d747448c88920316d48398c8a91071284372483d85ce24022dad40907c231a42da8c6b27721bbc903848f248620f44358883116e4b6c633905702f606142828c8f0aa6183c8e38c7698cf324c33593f90d4516d6377823b240e0f842a393a327e6415c0bd8d690e2616d44498891107621a48068505222e4b6c2458c67254631baa04d1a720e60f846349409192950463a2865f0e5e504482b540987c231d482b817b26a620ec42594090e8a197c3979411836243faa04c547185215ec2368ca8a46f48dc9a953a38a8e14bc3779243107a22dc9239352a34f0f849d18c6b07c241cc63493a30dd64ee464a8bd3234e2c929d1c3e118d241cca0883e118d241cc9d193ed28114e8e1f08c6920e61bac2a39419112643f49d19412a833))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc024819506b6022c11282c3061202d405d9289025e0bcc1ae831b030a00e481583b1211a0d6c161830901f2034481b85b10c460b5c32f8b3912ea199c34186af2506176437283d3077e1bb438784c10ef635c48088c951e063f4c2bc8fd49ae31c4c3c4900f11262244564882b124e258c1b69194924f403c0ec80850a8e109440f8bab21f60dbc49387848ef73fb47fd8fff1ffa3f446f08f4f00c6076420a877a96730d6c2d8865f0836167494e83c10c760f3430786e50dda1c3c2608165167130561b68b8496730d740bd8c1517ba404464a8b3919160d8c2a393e5171d305638988911136227444a900d109e1ff46f38d711c8230545e991cd170d305692c857f0afa30543988d7f082e3c2a6b8ce171dfa35c44e38f009bcf2244806889310760d740bd8f391bce4e445e98b870e6226926f3c891201a225492c8de71d6a26945c24de783961cc42bc854f1d323fd47f28de71eaa017c209877b857a1dea720ce41223a3e544d24f39a01e22c42268f390af22cc45fd923b17c53ce67e28f391b863a8c7e552898b62197c0128059085e17643578974a50f02ec18451018cbe1a147b289749d870f0401c4e999d8615e474c4b9381fe0512024c5b500912b262228ffa92c72e4c08f8ba29223189c13843c3879a10ba024c0870cbe0f0c024853f027a12fc24584970932126c24e8b3f203a08dc179801b12e624dc488892121fa25744b1896106c63a3c5644aa5a56e0d72024c3c300922a92569d289273d2a9632f8b3f0bb208dc2d88102809308dc32f8b3f07864aac08185b1250e05ec0c481b30e5e46cc35e86ab0c8225d4136934906b2106c9538aa50092023c5ee82f320222ce41b18c9515a61fd445a93dd262a2ecc8808aaa95a70d8c3eb883b052627241718ad2a0232f741b68b8e954b040c4ba92a7083643f444e87fd11261f5c44a88910092023c8088bab25ee22c4598925916460d8c9ee931522022a92598d0fd112620ec9818b4724762cc2981d0fd113a1ff41b193dd15612eae5e98bcd17a22eac5b452f786da44741b1829305c62a02841c36321054ade0ef82f3255d4a2673b9406a50f0d7411d80a124930bcc5d8524786c64f725d9c73720ea2eca578c0b715e12ede37c8bb6821f12a4087831a82a305446a89287246f0b4412e51dd85aa1a6a5a8c45d08112ce659c8af716ae50e45a85141898634da720cafd16063904580510d96d6151c5b651018af236a41c58fc51b86104c7e54da99b523e0c2098f8899db14e467650db89460452676c4a7030e33b49fa852299db14e4676851f0862061c8224ea38bba487a65acf6521bd0f0e1e183df0a7e197c59f8053010e08dc08193450b6202d405b80bb1d4610bc3228283027a40748048cb49d4714fc0c484990a3e4abc9d08570996b061408a816103790f0e32f8b3f253e0f0c65a829f02061a0c4ba4cb58c1e197c94f8b3f00a64724081809904620a941f2928322024ba465a43c3a53e197c59f8237020616c44ba86850d0e19142ea90db0e5643cc883805306320f949a4929f020625d4333805307a60efc1e19345227a2fa405b80d101d20d642b784fd202205942608ea2a03722d445b882b112a43f480d4ea3809233c47518cf5221a3a0c87d88b51056406a751cdc71f2a3a8c1718bdd21fa224c4159141232b2fec08f8be2a283151c5e84f959f2a43f4448911d06da2c0c57e8bab160144765778ae927462bb2678cd0119e13a8e7788f8d1f223a8c7938063088602146ab4f7b8d9a3dec362510d952e151c54a50db89b6436a85dd0bb2039440630786c70902033422886071186096a86dc6cd2242447285dc1270635427e0e4877ea1070b8c149501b95a6047c5625011869213f27cec1270071136e0299130899f136c26786e49a971b9c6a54f9596ae151c5a84f7b88aa120279dc4530901371e7bf8dc704c63cea78dc2d304b90b9615f82e49d0f01847434eff9d5a3ccc7bc8db91f3a3a0477c4eb5912620ec4e48bd09d6736ec7bd8e8d84c63cd273bc70d1c5d34067ca8fd507163c6a67aca870a8e2a2239cc739265633d42a38d009aa31c348414d05a51213f25d9c6f7176533f6031877a99e71c3c3724cf18f122f725cac10f0dc908263778b94840308241004ced8a72147266ec24720bd335638e8fa4997f02640df4cbd894e147a65cc2c9062132d61b0835b0306432a657c37b23b9329629e923c982b2f049c98b78982319ac87d4bf987b2410a5fac7090c092fbe928835a97db3ad46a884151d65244600d891097d306242914bb78dee33725d8c0b9016e0e0a38ac3bf081519ee23d847d26190f861f084f702050f862da83e10cf61c546384bad8a56321a38ad09f16562f643748363175a1bbc38a8c86975b2f641b1818906c209b4377871311262adc3eb910c8cf719ec1f047158a561c525d3c36d071d2e7e247848d17dd0f861f084f10205266e2ae899a9737442c23b48a38df60db45cd487b8cd621ea1f0d04d20e616d41f093f919161ba45978c7f17ba0d8c5cf43e18dd232bc59c8bed06c64fe41f088a319712e86a018888973f14ac451485d90ba0a6a5cec103167f1d0c59f4b9b8cd60bac9ce4b958df21bec5d04b3f8a7a1cba599c6f90aa61244981873295e302ec2b943e1991614ac63a42e987b230a2081c10307c20ba464648a38aa6) (ReplayFast.packedGroup 6 0x14d429d91ed0ae6255c4c38fe6841700ac277820b003625742a98960841700ac32c853507d500ae035802b003a196439e89810416139c3829319134e3e141f3928f064a25e426183ba9f0b47b47c2872e89cf082c2a1898100d6019c00d93190a8e139c24f8960a94714cc63752a3892e4a8aa50c08d011647124c2c743257925fe4c2852912fd527e29a872ea613194c984549d9cca1b32a4dc0c1017a4d6c27a84eb0ad54ae624885049cb31c1c95c4dab9b56396220ec531083952662b885350a454dbe06080bf011a022c9b75497897a0fa28b3c8a122ce34c2943c66b250d4b8e33083ea97c72f8c2988a1c97f74b8c298852d17f552562d8803504fa49548e4836108b606442175493811602348e4549181d6027aa47c31b00aa51f2a46d34909761902a45c3670a6221b2a44c6510d45446e88d887ca077146481d54878732268a98bc651262d52163b2807290072024401548381be4872821c64d2085436695a90d92381520632e947f8b6e1902a3ec27d050608f2a3dc5d900b208cc37283c5094e00e295dc34f257551e6268903ea8ef0f3428a8436a8eb01b4135547384f20d828d5c023235551c61b1838ea8df08dc1854e779cee00e2855c46121554cf60f3933ca8db127c1e14e95839e071c0e98e94a8d70174a354d7981ba03840728d78a8d7017c0318d529ddf037c06d8eeea8d3017406e82af0161356e2a38d5aa8cf1ed40fe54658a6a14f40c953c7876a108c9e383daa26301448985017a02e34baa31c66b0c5544a68948360a8c31184a284e798b6e39e28b6c44122d9517e29f84bea8bb1a0c91349478896251aa2dc0d300ed5166228840c9cbf1bac299886c9cb3380472f81991cb1515e313896aa6f74dec067545584c6389aa29c319075d514616a8696a89f098c8f9544d820a0512a25c4592775512627f8192a88f1c4431054458baa0472a21c2bd10a1510601e8074a87f194c3288b16a87b1bd43798b76a757113c9d5543b804200d41f354359e5a0c8c7cc422984520b2c12d543388ae0f1c2075427a2ee508e1a5942180aa0c6a00cc0130032426289dc6711b220bc445c913b11794dae32d936aa7d303749f48076a82f10ec23a5407a80e00e2a0ad3e11d054ae61a792b88ebf12343af4eb5869a3ad40a8540782460c6aa01c6e926961b4c77553f9827a0c6a7cdc3651f354fde2db86049ecb3d94342863ea7db0da411f8342a7cb219445c53e3885a1472944d2891b214f761a5831aa7af0c0c3a283aca79f01642834151869a0542962d2c521f94f262ee8fb2a7230a0413b8102a2db03948b6514380ba450a8b8c0f300ca07b48b8537988860edc1fc51a583ae46926acc63b1ab14dae2d88640902b14dc40a535f8b6e495224ac0ff092a131a9a2c41b0c7d4cb624684c4a1cb036c0fd90e500e94c7e2098fe2a633152c4ae484d8a5e213298acd850bba36ca982c4c310194c0e1b49252a5ef19843a283030d894b16449882b20b90be606e82f8a56f0d6c1369272a51322d442a931aa50f0b9c329937ca4ab197492a527f8bfe3c6a0d1c365034539163a08e4489971bdc2654d3d856a34f2564c543159139e632c8e7897d314e45f452738c9a509a4e5c0d5139532f629c8cbca4b31ba49bc4d5780c2355a3aac05f0ea948960e59224a42b017c90a524983922e4a90ec417008201d28f9c7c10ed601cc0038250901b203420a904b111e005c002921c9a6f020469b51cd8dd247ca8cac57b258a1cda88ec6e910d93a267448712a2030bc480f50bd80ae0f92855c2c9264940ae0fb85310af938ce71986c2a037329c3258ca8a023151c83a4fff8192032c34b4fe582aa0d1a7eac52f24e53f4e37081149fa316cc1ef85d89d4b3a945e84f95978e19dc5e44bb78dde2eda109c21324413d5624784b29e7330642978c1e9e17113c2404049846e01220ddc1df03753c0601c818506b93bf625083d0829b053408a48838e1a220a761c35d03be4aba75ac2231aa13a962958bcc9d330f7c24d84be9cf31a0c3204e758c9e2f62717c7091c5d3906044808b06c1385e63a852f1929141e0468ec28093141c024812f1cf243ca6f3c185024e07026bfc4530ae133d62978bcc97eb181c5fa903e997b061c65e4cf1893e4e7a5d5cbf527912cc60669286954b0b0c164864092e74a744ba4963848e2ffa283c507035a16d4552494d816e4c1249bd3bd0d89249e9de8f7a8a0f141c879492186d2403a283c2f30a0d1dee02c85d88a0f1cac3bd85270a7a253439c853f0a7216d4024812f037602240bd8183030a141a39cc65f0c1e4daa283d1010ade16c4311865f1216248424080b501a203cc5d8901d0762141c36285d9253a199c1e98cf1126e249c80887391b8e406a493d0fd201e43ec44988911f2a33d441582e312c63e442a789268a0f0d6c13684650d5a25d420d897302ca141a4b9cc951916151c9e74507926e1b9c87e88931122226c3eb883b201a213c4b98e4106da4bdc1b1807f24fe141c1b782910e623a945c28e7501fe42f2283c57b0a0e2e8a4b9d0fd113a1ff44588b310a8e25cc59182e3155d25ce1c78363164524de5ee90fd17562242490d1010cbe1b2433386871242033c0bb80fa924324dc4b9801b201e0db44904d71819242aa59cd3bd23d51dee2da877b058e4924184477b8b6a14e4293853d129a)) (q (ReplayFast.packedGroup 6 0x36c0f18df1010207ac7038e0929aa37d40e280cb016e098c1c5903103fe15d424394d51bea0af403081c50d3a1ab44558e0b1c9e1f82818c3a11bde07746f980db03c637c404081eb1c0e53546fa82bd00c207143d987b121aa2144a7184491c16538470043a1a9aa37d41918e09019602dc0649031216e37cc74083a11bf140c6a6a8df5064638240e280cb01921e5c825909d29da098c6fc8dfb1a2a1afc81a829d1be637dc06d8083043a1b2c81885db205e382aa76d4d51bea0c8c70481c5019237ac84a80dd29d737dc6fc94e9853a3452a73c6b3090d539638484cd0bf21b92a71c0a9015e53546fa81c5089a381c0f581ed067637f2a70c0af29aa37d406584451c060f1c218874f0c4637dc10e8274a9bf038406e81d183a237ca85bc1dd03b642dc6f754dd8bee0972a6dc7311c1553662258e0aa9af02043aa54d58192443c49254d3853a0c32a68c31d04b5426684c948590a2001ca4254cf85660b046fc8e0b01f211548ad54cd828607240ba8df2a997116470354c9a20e382a8bcc0f522f1531e21d83b5084552fe2ed94bf1c0a0b2c6fb8083058a37e41698e0b00be0ab442887b1019a03243988e070ae215d42c68df3071607faa5fc2cb1bee020c1628df905a6382c02f82ad019a032407284410d3e1e1489288790f3a1a0431387311c06381c2b984ff0a3237c497881808807382c34f844101ca176c15680cd0982100c6f7805f03aa53146fa82cb1bee4d0442286810c4e1cc47018e07297e1672a62c1d500be0c8c8dc90d121c61efc00a8254a373003c00891b8a2430b449df8df48807100c89054c3810608748c082632983431469154bf880609b4a5c8e0b0982176c04182ad0172138c2ae85191bde37c402f81cf297a37e479d93f51c0a188c34f80e526c952f615682c5058e37d46fe821d064652ee12a90a92761389634f8e24a973382c06680b90882112c22684471c0a38047038e0308063d042db8e790dae157424342e5888e0b92a5bd0071c1152d61cb89a2a9671304261947aa96317c47045123887e448aa4cc1ed0c7652642b954af8f4237eaa56c01504a1019603280f1019d52ae20a85851c0952a60e582b310a10ae604182b921a1458615882b71bf245846fb43b988aa0ee2975c3c525d5529e05c80bb0d3152960b18deea9370e5c6fd547b82ae37baa3bc5f71c1145c622491711c0d4bf61d18dfa90ef037c03b4817882a07460b98d2280274efc6fa822301ca205c4108877219a21142258063082a11e400985db26924cfc6fb82d1268237f40ea8def04be0cdc6fd4013882a112c443914907fa004c701854d03a2381a138c2bb04e24bf434053db85864f6aa33c45928ed51561988dfaa16f42dc6f84e6b810639aaa25c1c5039a07247038def08a6161426a8570a093094c82490b5000652120b8c1711bf54fde1318d2327af4efc8cc8e04a77f4d449cacd2326b305dc6fd535181ca0afc1318415128d4c66720903ca2e3110c21e8e031c0a02348b852998a32414a947c083010237dc93fc3591be1451e158806121321e0c849821b043a21141438df70d020d6431193128f8717bc704433b8f8637ba0e8c43d03a221dc86683fb07620ecc8a38dfe83a311640468069038a0ad434f80e5087a1a04311927f07f6433441284790aea1d2c6f881d1038e073c6fe8df31bde0b4419d80cf042a16b293fc3b127e9451e6a28e088027004c15a869f01ca10f40319146a4d34d246fb51fd82ca37ea4c3c98723b945d622586371c15057e0af8df2a243101c88cc4e3220f1cc4703508b8bba0ecc22583fe854b0a9426d45ed8bda4d627e7c4d7099a1b927c2c4dd09c2421279cc5a30bc53c4e06d81fa9dbb037c8ba94169d7b117c93f85ff006e103a739c0ff0ea9393e22688509c8b034c9a84e35a82e189c4118819084505fe0e7904b0f2a1edc0a291fd02fd10761b2841c9afb1c0c34193f69a93005c1fc4d3384c208a473c4c2b86c207941ad4b6f9c6a5154699450d8cb200ac2c5850c96234efc6be49a787162dba4c3c63906c1143622984f30a1925e624792690a0525862b79361019d25767398d4904c639a2399c659154a1a1c362450d929a15c21ddd33d0ae100ae32c83bb0055139e0cf939484432c4429989f48057196411091ed00561cf436186830d0a199c2a184f30ae215a40f689d31e72308c37b8733116a20ac2868c2b186e139c82e450d8a1a39145dd450d8dee1ccc45d884f205614324abc707211514368398a2e89cf50bc626432586c60d944fa42218cb21cf4361868522421b3427d84f909e615c405b81ed044239141f193db239100ae99e873d0cb21b0c19284e70d0a00ac4ab895d0e0a14324aec73d0cb21b0c3428571077716041f543258e7a1964361868325be0c941dd84671fc6104c6f24467882a10446e843bb8e7a1964361868325be0c940bb8fbb08223ea2192c6590e7a1b0c341868522421b340158ff30776376419284e7264a13ec27993470ae23d2c0f581ed03ce3af476e805908cd255e27a84eb0ae114361f185b128f61cbc2c090ea89cf007c018949329360fa2233c0df038a3f3c789810501020af419184e722321d54727879308ce0664a3344e7816e441c9eb80a0877705dc7d942218c6e082e94e83e281871434a25402b80361964105802b09de031c06192990442) (q (ReplayFast.packedGroup 6 0x107c8fe8def064608740588df903aa020c02f82c101fa00d40ed87d121a209d431186791c160b243e1869a816347f46f781d50106017c16080fd006a02c46f882e51c06103c6fa8323083e076c3f790d106ee48a421d8445070a37cc7028e07132e061c812440f881e107e22e845f2991103e0588df10226139401a840885cb02c46f88113006a115c1728df509ca1022172c457016237c48fe8def03aa020c02f82c101fa00d410e832303b61f443f790d104ea09bc1bb862305c64a6484a8e070f821564825919e83b71e4c3df814b22fe1b2a058d1fd1bde075402f80fd006a02c40c084ff13761e8c6fa821d05ca380c82986230f9e076c3ca42e581fa47f46f781d501620604160808309fe26ec3d18df50646087402f803505ca103c26090e32762107c87a42e58bb60b9485fc7c31c1526ee22e84571c0e140470147a3810605ec3d1947723fa37bc0ea82c101fa00d4019840f0982438c3f8c31d04bd1e8e8fe803508721e542ff90db081d1e5670584470b3a380a058d1fd1bde0754041805f058200d43ca80b108721e7c6fa947708111e7e3d187f10fa61e7c3df821d064626ec12782e32335348631d83608c0337ec90d8e088bf7009c01681c501a2074406784551c0913962fd86010dc90b061608e0b09ca52c427282ad00660972160c4e5055a00cc12d82c11bfa515427248479a62380a2adc415272913961568027005a00cc0e28df5057e0ac415b8e0b1bf237dca7184e5050a42fc34b44e59bea0adc6fb82bd1bfa0d6401a802d004e0084a7182bf1c1600cc0e286390ab6381c3d284a31c62139408a47a5a932129c2b9455b9bea0adc6fb82bf1c1618ec7018623057a37f41ac8df1056237e401694e3004e34846f991611c0a02bc05580fd006a15e42808d310f4a207c42384250ab60edc26093431c01538e6fa82bf1c16116c701845f1c020edc2308e07056e37dc1588df9057a37f405780fd06b237c42808d310f4a207c2128623117d458615f8e0b038a11548b0422ba9c608ac7e754e3806e102aa5dc1cd22454ca63138df6a5a34b449945269857e130c2ee94ba9d7b110422584471c0a3804701808d112d1e660ea805f03a21e64a7487650ed220243c7814902861304007801729c6382c75e8e01087a221c15c85db24d153a60e8921d1bfe0f1403a84151c02382425d85f71f9e102a3ccc1d500be07440018009000a050c3cc8793268e204c2ed88871c0217fc70594e388820b0486854e180c237dc041876510a237ec0afcdfd03aa37bc0e5815ea9af0b0ca7454d586b237daa52c1c507a94b563988dfc86a30d446fd50ed859243b2908c0db00e934de69b913f83ae07346f781611be534de22582bb0106484489f85dd1a6d44fe04182bb0896018c0e88785102621443b28415227d484603181d10f0a204c4288765082a176c89fd13f110d23ce162830d050e11644798e032292202c86a829d1bee0aec313827292230aec48848f38bb623cc69bd3471be923ce2ed85dd25aa382a1d0d4771be907ae84e86ca838b4e540e283a11c0a07440f58e0129aa37d406584171bfe38242b692311266176c2f784c109b2381c7058def20620afca628d371bfa07946f841e3888210ec7058e03078e076e3a88e08838b0e8470281c50876380c21f8e0703d651e470041c5a72a0e8470281d129aa37d40e280810006003c6f881e303ca37bc6fe88f32421071670481db1be60e8470281d103d63804a6a8df50196529470585ef0ada37fc0e282bd1bfa07b4703921d0af2470a0e2c0cb03d63804a528e0b0bde15b46ff83a11c0a0744a6a8df500c207148688769243952961d08e0503a207ac70094d51bea01840e282bf21a21da490e80751bfe00ec1df918c83bb13646f741db874238140e894d51bea07140ee81db03be535c6f741d181be038c0e85445844a0a7414248a780ea00241fd41eba9aa37d44538def03d237f415e81c503c637c404083a11c0a07746f980e303d6381c03094a51a461054891869d087a434486694450bba5384705544587f60ecc6fd8e09288a37faa70c3a11c0a229c6f781dd1be6038c0f18df101020714a6a8df500c207a46fe82bd03d6381ca528d23082a448c34e80cb0192176c34c54a5914e529281ac41123a5229e1d08e05087a53546fa81c5114e37cc07190350986381c0f681e729af37f46f892f1057a0c8ca6b5035874238144538df3087a038c4069394914f0e84702843d29aa37d40b881db03c2077c6918df11c0e37f406f84c3114d40c622490351c010e861d08e4fa332348a1d0d4d51bea01840e28e09074237f40ef81e903ca07b46f98def1be24bc470380db0102393c70090352062412c4478dfb0982486c3c38df91bfe0ac413190b7808242e2818ce09074237f40f68e0703ca077c6f980db1c9e380481a8df1010253546fa8061038a40c40585035889a111470590351c0540c6a6a8df501920adc15894ea9c9f0e846fe81e51be202040ef8df301b607b470381e91bde3824a6a8df5038a032422484c31d0e45046fc82b729d237da1d0ce0929aa37d40e280cb016e032415e83a11bde078c0f581dd1be2381c6f9808101b6393c6fc86bf206242dc3d881ff0aea121a85bd4d51bea01840e2933110a2380c22684491c16380481ac3c70ea140c61c291329c9f0e846f781dd1be6) (ReplayFast.packedGroup 6 0xdde0588e0123fa37bc07e82c3058e37dc6fe832306ee4692120c1451bf247f46f781d70162380426182c101fa0b242fd877f030f04046f88035030d05168fe8def03ae02c470084c3058203f4a6f81451a4605c46f9877f010609046fb42e58bba4fdc00c4241820237c40588e0123fa37bc07e83591bfa0c8c12091a4828b537c8fe8def03ae02c470084c3020237c4160803504c600642ee8e0b028a061e04180851bee380c22d863b032210da0a2d1fd1bde0b040eb80b11c02130c07e877e803348e400c83fe820302c470091fd1bde0b0404083f11bf2537c0808e0708924502080c3f11bf2537c1d081870202382c0a291fd02f63f4c0588e0105ca110c21e8e031c0a45d430486ad1ab20d82172c02d07e237e41728027038a537c1d080cf23fa37bc0e7808102f6017c16080fd224a1e740c0811509fe18023cfc1771a450fc60808e0b028a37d48fe8def039e02040588e01058203f4013802d038a0b242fd83a1019e03e4702843d1bf645043aa8e07063a0c8ca5a8dfc8743040470591fd1bde073c04080b11c02017c160843908b6118422a87851c06381c702881307e1061e0808e0b23fa37bc0e780810162380402f82c11bf2537c1d087851026061c22d846108aa380c7038e0507e30edc261855b07f1061e0bd836123fa37bc0e2817b1fa604047058df905ca061c0a28df5064637f41f88e07005a009c06794df039e0b04040805f074244943ce80fd277a18ec42343f1805a009c0678035004200cc9de89871c621e941b043a19bf20b940808e0b02f602c47008027005a071421c8443019e380c69093bc830f37e417281451bea02c470091fd1bde009c01681c5030e37f41d08439087a45c4067832f1a4622346f943a19bf2061c6fe94df0202382c8fe8def039e02040588e01058203f4013802d038a438c26084c31c0e118481e83b91a324d6407d418785ca537c0a28df5030e02c470091fd1bde009c01681c5087210f40678e0501e60cbc6918e811be50b96a6f81011c1605146fa91fd1bde073c0588e01058203f40e282d5059e37f46fb83230f3e061c0c08449087a13fc7038e050b0a43aa080c1451bea47f46f781cf0162380416085dd089604041f88df929be4f5c1728d2306460e846fe43f1820203340588e01028a37d42ee91fd1bde073c07e81c505860b1c6fb8dfd043a52f41919269098222941728e070f7a07443ce8e0507e20602080c0b11c0205146fa85dd23fa37bc07e8027005a071408080d103a2033c7028453089e381c8b38e02820302c4700844b028a37d48fe8def039e020402f82c10f0642743e08df927ee4f5c08094851a451f068fe8def028a37d41728dfb064637f43e094a48f87452470142e581620b9470047c18162380422581451bea17748fe8def039e020416080fd063a1d5425cc0b11c0247f46f780fd004e00b40e280d103a2033c7028453089e381c69a8e02828b00cc0a287c129be12e46fc47c182f605143e080330fe2061a3e0c0b11c0247f4013802d038a10e422584491c16381c16980cf022a129c300c4a315e10516019814505a2515412d4145a3fa05ec7e980331c1205140e894df1c0a37e488182c5233244cc1a28d230746036c6f941458bb638242f585f1028a02c47008e0b05cb112c0c3d1fd1bde02040e7814781fa0b043aa414581623804705844b23fa37bc0e7808100be0b0407e80350066071418e81db1bf2537c12d8229224a1e14066879d1026060427f86d7086e380c1db8d3107fe459470340b1a3fa37bc01a80b103ae073c7038df108ba061a058d1fd1bde051c0588df51bf60c8c6fe93591a46051417285db063a0b040e283a10c021e8e1ea8df88c0347f46f793591a460b942ed82c101fa00d4a6f82630c02117c8f9904b0f45180616094df028a0b942ed93591a46098c7358df723fa37bc0a383231bfa382c7048601228e020493f460185ca17cc2f48e0b006a0084013802d00661a7c7028e3123750e8616382cd1bf237dca6f82631cd502c60a3831d0066440c114825b1bf237dc16894df016237f20a2d395028a0b940a391fd1bde38242fb85ef1bea382c1918263088237f46fc86011c09051605480ad08720b942ed91fd1bde0b0407e8035080e13040a2904b23e60e823d1c1450982101a3cad1fd1bde009c01681c50f290b9601a82e508111e568ed80f91bfa456c1918df48cf31a7434f86dd1c15103e0208edd2752380a172d1fd1bde0b0407e843908ba115c2288e071c0638140eb808503a21dfc01a84c10815051e0a3845d1c0e47f46f7843903ae114470281d101fa0b0422b8e03010a1d520a3c021081e38140a390271a45051e1728df929be00d420485db080e0b040a3904b289e0e82172c40f1c0a00d42048407004e00b40e282e501f2225c876915d2971103e01a8407081e15662688e06881f074401a84090bb6101c25184c123fa37bc16080fd03ae10fc87191b909ca37d203bc077000e093a0a3d1fd1bde03f4260814685cb47f46f780fd006a0b9416282c7058637d46fe8df7080e102426085db233e0dde85486ca85cb47f46f782c101fa00d4013802d038a033c06880f51be607243aa80811be2061e08994b68163020c8fe8def058203f401981c503aa02c46fc81871bea0b140ed87551d7a382c2ff825c83b70b1401994d0830f)))) (q (q (ReplayFast.packedGroup 6 0x43420edd4cb1c05061e21e841122a501de7008df50562018c0e884390176009c0e293bf1c16116c2308e031c0e02141db855b227e1e0c42890d1213a1d9486683f929660c7403b94c082e307346f941479c1208aca6e41459bf60c7419b8331067237bc3cc8dfc8203098ca6f9136815f37bc0ea833a803300640798d23015e37e470484550d5a37ec08081451bea098c15894df028e176c2f78e010e3a18840b8874d082617546ff4171a062381c00d8170828f006470484550d5a463a0a2c0b90be21a6200cc4551c1207140a280af1bf20ac470481471bf604046f994df0d5a115438e84870c3e16142ed85ef1c0e380481881cd0032130c0b8c1651bdd052e72080ce828f11540e281131bea098c72741459bea044e16985f12749031616980c4820303dc3568455231503162f8933e81630efc3a840af9c121ab422a80f9090502a60ba8dfa80cb0734998402d81f243b200dcdf31a4600b400d8df90d66031405a8439061a0a9c2c58484805b39040e2802d059245ca00dc0a9015a009c0e2806900d637d4700888d1d02098c221801b063a37f4701807913461dac1c280650f6e4bc46f881ff0aea0402016cdf31a4637e40578df50226161418e8df31a4600b40568439038a15c42b780b1098213fc9788df109560522089cd23005a2492058c439038a15c43a58e03088638042ff8f8504b902be01680a9015a02bc0e2888d1d0237ec18e8dfd13460e141cd80b125e237c40808575248207fc36e87b70bb6513a080c0ad087215c446f84c109fe12ac44740b188720714067802700ca380c2218e01016215c446f84dd09c2143c90486e50e5e18cc9de40b1a482084c36e8969241101963a58213136100b616982d51bea3a046fe4027806a02c470081011be2009c21c8449088609047034027820237c48fe8def058203f4013802d038a0514703814702960194705818708c2033c0898e05065e45f46f9809d1bf1044e08981eb1be5044e089814b028a381c0ed80b11c0205c440b8d2306ee204c3b7807886ef02c4700881700ca382c0a28e07028e11840808df1006a4de4120c2411c05044e0328e0b022637d40a28e07004e00b40f58df302e242ac69182631bf107ae0a580651c16061c0a28e0703b6051c8fe8def058203f484f4065828a381c0a581db028e04046f880b11c0247f46f782c101fa009c01681c503d637e48be8e0506ee37cc0e4880d1a46019422c8e03010a1dfa1bbc14b028a381c01381011be207ac6fc917d1c0a051c8fe8def022637d40ed82c1016238042ee94c51bfa00b4992839d01ea205c22c8b310622349c701869d1022211414e93290d0107ae0588e01022637d42ee81451c0e052c0ed814723fa37bc1608027005a4fdc00c81c91be605c49168d2326a238120a5c147022637d40588e0123fa37bc160837702960e8470585dd298a37f416382cd1bf237dc9fb91211cce38143e28813266e422c70190231bfd052e0668147022637d40a28e07016238048fe8def01fa029c0e894df1c0a37e43ca82c90586052c7058df70f2e17740f543a1828e044c6fa91fd1bde0b0407e82d5059e37f46fb81d5064645aa1bbc147022637d40a28e07020237c48fe8def058203f428c8e03010a0ddc1d08e0b05aa37f40ea915087430ddc0808df1028a381c28c8e0309fe051c0898df5016238048fe8def05821774a62933b1bfa189c1668df686ef03340a381451c0e47f46f780fd014e0744a6f8e051bf21e5416482c30296382c6fb879110320f520a3c1131bea051470380b11c020714260814703a2537c0ed8e051bf203342c2879505920b0c2b58e0b1bee177436590c107a9051e0588e0123fa37bc26081131bea051470381011be203f4013802d028e07240a08df302e216241d08d2306ee382c70185dd076e0fc49168e05110e203c82594cd1bf50fc60668d18828f044c6fa80b11c0210dc6fe8147058e0b3416a8df91bee382c041821d0bba4fdc8c0414789820fc48fe8def022637d40a38dfb063a10dc6fe80b11c02017c16081c521a21da425c85fb0f46098c3cf45fb822637d40808df1058239aca6a44b9848e0fd403c9394828f13040a34437a3fa37bc26081131bea0c8c0a3c14723fa37bc16080fd0eaa0fc60a28e07020237c4013802d038a021470184590a322bc40674147828a381c0808df1038a03340a380851c0614642b94147a3fa051c6f741138226051470382cb1bee0b4c705808305820b146fc94df23fa37bc02f82d11bfa07543c2881f07aa033407e81c522ca1dfa1eac1011be202c470084ff0a3222a47014113820237c4089803304b6097497385eb1c110e862308d1886ef116481d42418a3210ba0edc027005a071406881d1019e114c7024145806605146fa81db05a253440a28df503b60b448fe8def03ae02c470084c3020237c416080fd0482438c04194d4848300cc1bb41db828a37d40198dfd03b60904a6f8df9058a0dde25c85db04b909066fe80b11c0203f48fe8def03b6075c26182c121c6061ca6d41db828a37d40ed8df929be0c748fe8def03ae02c42a181011be2044c019825f04b639fca5f4145a3fa37bc0a28323074237f20a2c1451bf202c470082411c1617741bb91fd1bde075c26182c101fa12e48dc90e2874305146fc80b11c02090470585dd06ee071418e83d51bf5) (ReplayFast.packedGroup 6 0x4122056c5dd0159040608080c38892030c703410180ce381400e80131bea0ac4a6f82e50159030e0338e0508a64d6469180c329561202061c0671c0a00740098df505624d64691826329be251c056407780ce381403b80ad8032382a03bc01d002637d46f780671c0a0ac4a6f81c508960b9426084c31c0e16146bf406787da00740098df505624d64691826329be07149a88077082a10f4705874d0bb638240568df701160b3c06780671bde040446080c2820307540898dfc815b004c6fa93591a46007413182b1087a537c20a874d0bb64d4470583ed00ee08740568dfd23ba040431187d104e9044e01381c5039e075c0e48df11c0e37cc36e86ab0d4e1cbc0d680c78a1e064a061c05d212102b60098df5010610f49ac8d23082a0074158826329be017484881d50675004e00982d105960d6a009c069003a537c9ac8d2300ba07140098e052186380c04280ad1c02110c1db8e09003237ec705933f0f42249419b8339056a176c2f58dfd1bde1b940ea90d1219a0fec1ff88a1082613047038dff29561c746ce40ad8026381403481c508a2052a009ce09003a4d6469181c50186380421e933f0bb617c42fa85eb1c160ad434f8dfb00261e8449283370d0237f46f786230e621b940ea8e070eb2380c22c8515228900766fc8e09003a02b46fa82c5018717dc0a340ad818638146fc801d00d6071408980ad088210ec7058e030592023406740ad9bf637e470480ad1c160d4c19840ad9bf207740638df7056e030c70281d126b2348c02e80ad010643443df86cb063a044c00e806b004e07140ed8e03011a033c1638dfd064637bc88c815683b7031c6fb82b7018638140e893591a46017405680830f061f4c10e815f8c4e09d2056c113018e37dc10e8dfb1bf2007403581dd1c120714056815f058e0e5c067833106220c240468e0b0d3a0a1c701862704e1044e0638df7043a0adc9ac8d231bf6030c70281d11bf200740ee805d019a10e422e845708be381c7018e0b022605940eb8dee8227189c04187850f0621e43e9868112221a74143830c818f4d646918dfb018638140e88df9003a01ac704805d038a457401493db10c6117422b845f0d3a0e8c1cb8dff1c0e380c7058df31bfa105c04282bf0396448a061cdf91c12349400ece09018e479c0638e0103ba4d6469181c51c0a074420a843d003a380c8a490cd104a030c6fb808b22ba456c6fa811305fa1a7423a411380ce37bc9ac8d2302261d6415e8350822707240ea8212818738040ee8e050186044c6fa81db067747f46f74113818609b406381c500d20b1496b937a818709b400e8e031c024d646918e05082a031c70481c5018637d425d811322b6191ca2b8e0a818707749ac8d232292202c86a8e09043a0adc3ac83311bf6382c0af8911058e44aa00ece011c0a10f49ac8d23082a074406381dd1c12017401381c5011a456c6fa801d01860bf46fb8311066237ec1638e0b1bfa057c15c90cd0f7e0ff445284c1063a0c8ca3d42fd838a351c8ae40c3818e0714046915b1bea38040ee80c31c160b2406780671bde076c6ac8df683b710f49ac8d2303a201746fd83971bfa057c19182b90f7e1b2a061c43d26b2348c20a81d103ba017415f8dfb07460e5c6f98dfd039600a46fb94e10572433445340298586534a00ec0c7038a02348ad8df51c02077470486af1bf6030c1819061072e00a400e80671bfa08f46f7832321620d2c49840c39c121abc7058e050d6e1af439793591a464f6c6fb8d371c0e10f40e881dd0186487c6ff40c79c02077470493591a46033417e80c7066244cc1888e0b1c0a1a740ed8e0308b2381c69b93db1bed076e9ac8d23082a07448a490cd104a505a063c33b087207749ac8d2306ee37d497e8df301b6031c70281db1c16118422d83a11c0e380c86680851a760d46a4d8dfc83b74d6469182bf1bf60a741cb8df702be34dc3ac81da818f4d6469192fd1be6036c21c80cd018e030402e8027038a00648b9844f22c2382c7038e03039a021486890cd266e0d44a5943a1a6b2348c00c845b0f8638121bbc33b060638249a385f11c160ddc702908d004e071423f946521410dde9ac8d2311e6381c69b8df7028a08a219dc1dd019a38248f4830d1c161afc7028b3106ee0cec6fa4377a6b2348c15f8dfb07460e5c6f98dfd03961d647018459220d0cee9a3908d0c1e509a17ec0cd1c120cec1868b310d6e0bf219dc2a7019a382439786bd06220bf61d28dfa8583105c76e83b510ee19a43b287ff0845084e1098dfc83bb0b046fa8e0905fa0cc470585dd1c020e8417e93db03a2382417e83311c160b046fa85dd1c02176c9538e03088e021415f93591a4637dc10e833b1bfe0efc2b6840b16a22cc4703828712221f4c9d781dc8677189c2238041082e0ed49e38e350b8246fa198c6af19710bf61608df50bb6382417e86af0602382c2ee8e01038a0cc422e833a85fb0b046fa85db1c120bf48f4830d1c16033416185dd1bee38042b68dff0c36102495391c90762380c1bb83a19a4a38121bbc44726b2348c0e88417118a38d217ec2c11bea0bf42ed8e090c360ddc70085dd1c160a74817859b08b647221bbc5db038a0cc422e833b08be382a19dce0729364b52198c06b019e00c420442c18bb64d1a120d08504b908ae11192ea84270e746f941eb856a)) (q (ReplayFast.packedGroup 6 0x1f946f982f505f6072478981ff0ca62144298836701024d8a003c013002203449ac8d2300e60074001800680cf0e646fd4027802a37e4009800f23fa37bc00893591a464a3c00381cf03ae07246f88e071be60cbc00e8765216a009c70093511c16268c18e909529a9009e00891fd1bde07246f9832f03ae381c0e78df10026003c05d80b501664d6469180270a2e019c0358dff081e1a7c85f867880d701641df80390436410412884e10bb64672033c01123fa37bc0e48df3065e075c70393591a46105c4998dfe803b00448fe8def039237cc19781d71c0e03449ac8d23243a01e46ff881712663802003c0151bf2004c8fe8def0022034405d93591a46017442890d121723a1c3b287bf000e130403c825107ea176c2068e00802b004c007928f23fa37bc00880f51be6072407c8e0501a202ec9ac8d2300ba214485c8765000a010403c877f1bfe105426080148027003c8fe8def0022034405d93591a4601741318df91c1203e407a8e051be60724947885121a21d94866921d002637fc00480050eaa1dfc12384c1110e00569188e008027004406880bb26b2348c90e80751bfe10542ea80591c0245342769230801f47f46f7801101a202ec9ac8d2300ba37f40ea80151bf203e470280131bea0c8c0078e08802b00549ac8d2300ce098c00e82231be9019e00880d126b2348c8fe8def1bfa07540098deb1be9004e00a801280334d6469180410031007600880b926b2348c131825b1be9006600880d126b201cc69140159bfa00546fa8019010237c40428e03010637dc00880bb1c124d242f5870b0dca146c1e14019863a47f46f781d50022034405c93591a46017486890cd003a00646ff8e0927824cfc70085db030d007600880d126b2348c02e8e05065e03e46f992251bf1006600880b50166009c6fd83390455005618e91fd1bde37f40ea801101a202ec9ac8d2300ba37ac1318e091bf203e4702800f801e214486887550eca1efc0028015243a01d412a8dff082a176c2b68e00801f004407c8e0523fa37bc06893591a46020c0078df70286218c8258dff0ed64872009c01101722492008c0671c020044009845d227e381a009c0671c024d64691801d002637d4131801100ee37bc0ea8dfd038a073c6f8808900d6075c703903d1c160064702869f25ea37dc0e480ad0562537c05487650eda42d43f290951a7a0bdc0a08dfb06c636541ab8c7e80ef02b400c8e0500ee019c700806b003a004c6fa82b126b2348c1318027038a055c18e80a90eca42d484a824f04a637dc00385db011650cc8ce80cf1c0637fc16782c11c1502a605680191c0a019c70093591a4600740098df504c602a49188dfe815b00440338e01015a37bc0eb8558815b019c26c8e0080230064702807700ce3804035801d002637d415893591a46098ca6f81c5015a37dc04580c31bfe010420b80a922861d943b68085002242d43f28e03049e115c97a80cf1bfa0b3c705836d1a79030e0568df701160064702807700ce3804035801d002637d415893591a46537c02e81c5077e030c86880851c06115c97a80cf1bfa0b3c0808403207d04060338e01010a380c22b856c818702b46fb808b003238140338e0100d600740e280c308124bd406784071bfa0b3c20140c38f7e4d64691805d003a537c03b80131bea0ac40338e0108ae380c04291250f3a098c22e8e0726621f8400c8e0508be382c34f82fb070a03340568df7038a030c6fe8383063a0d641278df1002a26ec0c040c380ce107c70040ad8032381403b80671c0200740098df505624d64691826329be0174041821d1cd64d0486885db0fa61da40548dff077e4a9c9e18e0302be382a054c041082e21da00cc01900ce380422880a90bb651640618e09090646dc35a80ad1c0e07342ca8df2815b138c2c6907e815302a47018e0b00ce380422881c500d6030c05692f51bee189c0098df500ee007415893591a46098c73387c510f2458c34040c38152380c04280c3003a004c6fa82b129be02a4701808526b2348c02e807700ce380413185db205242dc6ff40c380ee00740098df505624d64691826329be017484c40ad9bfa11440e281d503b2072c6f78e071be6138c2c685708153019c70092a70bb6382c0548dfd00ce380481f8077003a537c0098df505621304a6291191bdd02a60338e01078e114403b806b003a004c6fa94df038a4bd46fb91bb254e176ca6184d928f237bc0eb8e0680ef019c70080771c0a02a40568e0b088e4a9c701407780ee381c00e80131bea0ac4a6f93591a46098c8fe80af1bfa019c700806b088210ec7058e03011a40f2056c1c500ce380403580a91c16111c70190c3087200740098df50562537c9ac8d2304c647f40578dfd25ea52e481f40a980ee381c00e80131bea0ac4a6f93591a46098c8fe80af1bfa019c700806b263101de00e80131bea0ac4a6f93591a46098c8fe80af1bfa019c700806b038a10fc22684451c0a382c70182d52185019e0618027038a01dc033831d015237bc0ab84d502c205c470340a980ee07240548df280cf004c6fa80671c0a02b49ac8d23003a098c1588253216a1d943e2881300ee537c039800928960ffc6f984c102c237bc0eb8e0708a6346203bc0131bea019c70280ad003a0ac49ac8d2304c6537c01381c500ee04042608157063a) (q (ReplayFast.packedGroup 6 0xcf424248a180ce116c92a489f88fa1b22445cbcb147207dc62845878b0e02ec05b84d30ae109ee32e85bf04f6190243bc27d2309218e2b5859e90bb06442538114909b020487348478876038c032914a907b308c63783d9192d006e8c183af042a006a41bc1cd03ae3a5a40ecfc127923cd240bcc750a662922409c4411c49204604182af21a1203e041807f1c51203606d80d31c31202e35e915f26f106ee1b1865505c606ea400cc9d0caa2cba3efc7df16ba193c68447f1859218323f7c6e920851f163e288928fc303bc8624797a4de1e5a20ec46d08391f464f782f114d91f3e06991bc8f8b20ac46647c38a623f1a3e0c0d501291efe0fb8f9a8f4b403499547a397c614cc2978a228f3f388c605479d8922154c262413588da3202092c125026a00e23ccc65327f5100e07b8402872f1bdc1cb43b983da0ee20a4c1c902911e5e29791ae8f2b14ac4bc478b8c96518a3aac6f11e711d3604194688e0319647b24595806616521f0c5c107c11b4e298924a8d7b110c6e2439b81f20e6a35ac43d20691aae14f90768d4f184c6be467981ba3bba334c0d32881189601e945a8c03196c8f645ff8cb251722fdd081176517d6326909a8be31934a144595804233b22c6c653107915ae29a91f08ab7193475545598a564d4a28bcc350a9631020a1c5190285145602a907c8a1f073ca2640c783ce04340d880c6859f0b3c31d92508a0b1b841a34503936a3eba271c6df03c513861df83e689bb152c8ca44c78cc2481225dc70107ea168c12385e2892b1c0c72393d502370b4c4924047891a1bcc2978713109a224c448889b105620cc42792cb20ba131c24a857b008e072408d80e30f16465a25ccf190e3a3bda255c52f106d0f560fb83d4890b4d241ad43298db60ca2238c6eb24cd11769838712886f123c9ae8505022e50aa20fc671201d103e3fe8ba68807115400d43ff86ca44021fdc36510010fc61238f4a87ab26949f08f9a8787126493591a882031d1408043a58ca64f9a015c02b1c650e8e1d18d110cee344a1d1c66b0ce2343a1d0c07f00ba034c7fb439b88aa539a1ccc34d2842501a1cbc5a727190dde29c818922790dd637486eb18590d46322863f059e1a62168c057292d09061a2834705a2090219dc22906b60d8416881e507050cde114908f06b50cc621e8474865f1684369936d0c810c7e8c991c485fb1d1495642f7887a203217ac1c903f90bb63268bf885cb1d0496042cb86ce0d9458142c185822aca164d203080d049e09c81270f190b1602b91a08583227c55642718cd649ca12ec44f085d095622292fe84a706fc02781bc84a3015402881c0849f017413182b1217108ae3c091dd06b5084e97489d083d704340c941e3a406102a0eec4a7094a40720edc743255907562be8e0d0a05074633091ee838b00cc010823c837721742e2414f829e39320c0c7450cc20c0c36641718d0e47420b0c34d2501057e1a68d50829716bc5694147999a152c673414383ce507a089cf1b0c81040618183a881871984241406980d208aa03bc5db0dc21bb438480770226030c0a18100828b199c9b54143850e040c31184910aa643f4458878911262264448814106d20dd41b9883b0eba20cc390835d098a05ec031844b0a1602141db881d0846206c40f90cd0f0a0fec23882ed0d49050624889ce8187044c37087092622030c03b813d28be0f4c87e889310aa05045a38237015a33944d58ce882831b8409e90fd112220cc80688931076517c37389810dda1b7c248855320ea1e242638369063e0d741ad888b02f60614112850b279e189459280671921044e37087092622030c03b85db199204f4a2f83d321fa224c42a8113167a08dc0568ccf1356334a089d0fd113a1ff4448900d136626bc14381030c4616d45f889a51d060d8c9c98ba7089a155c15a80e105d64d92080d3111901030e384870309f902d61b69246815f1b8409e945f07a61722056d35f04fa199c490835a815309f473c40778e162e1a035d33d27a5019e32e827d0c89009e19a839b0705007621f81d910a1006e16a9326803303840f540158e56070a009c1e50375004607191f8801f166c34c845b0c89001e06d9304800b00140038df505620afc15e82b71bf2382c6fe8df71c1237ec1cb86af053a0c2a003c005002202cc9ac8d23038a52bc6fe82b3299e37e47028145211900168fe801101a24d646918007003a003c002832f087e110400d8e071c1637d40578dfb290e37f2007c0271bf24d646918263001e37d2002c00726b2009c00880fb0026380c6f980151c0247f46f78d23001e37d400287650f1e42d481f92a70982176ca56888e802747f46f79359088e111400940059be6003c6fa91fd1bde4d646918027002203ec6fc8007002a38040688073003200146ff90290f0e176c260944f2096223a007c00f000d009e00380151c02004405d80b9038a3af47058e090bde1abc817401d800e0054700831d001e37d40f191fd1bde00449ac8d231c0a0cbc07c8df3111a37e200dc0151c0210fc2208e071c1617fc96f4015a3fa37bc0089359087a112c2248e05065e004e705801b1c0d003e11180110172097470493c10be253647004007801e001ca578df4800f004c00791fd1bde004406893591a46017468b80151bf2009c1c280070eca1dac3b680670f6e) (ReplayFast.packedGroup 6 0x1cb439586c494730de473790a0808f152c0234a35822e443a519c379075525c6299852b14ad04a6094803892db14bc63648959222084a445c8b3221d1f4e741920d174d15de1b28e5e87f7128456f40ad98421bbc05683fb166a31821fdc0ad21fa30843778c2511224034449886904e2088696c92b4823b0da419740ad815a37bc1108d7b023a16d4835827a851b3074517427b9b8a3062110c0ad023a088431083530636523c0998f63161e02941464273885a019a056cc27015a308487e889310aa470461240ada1fa2244806827d015a0d6c1b48d911845097e657835a844316d408ecbbb16e60474519836d21fa403c4588893113a11343fe822114720d947cd81f103ea2e9c445825f09ee30c212fc96d12e20ad43c188450fa6199c2998e5f239a37bc6f8864d212609cc9af827b04fa1a04310825f23ad088687e889d0ffa0db44588543201e199c44a88930dce1944338866b07f61c9429393a7174e15dc17582f1044228d47af8b0f24d639046f984f7189d28d651a89f50a5a2c4a51aca350a5a31149af8c4684431c941108a351cbe2a821fdd30907f627d451aca3526be28da519cc5714660d941b690fd201e227433386710cd61ff46298c55174e4d7c1758b16823b2a9c720811d031239aa08ecc39154e2dcc37a90fd1126215408e8bcb1782194498d9019178e16849518bbf09ee4bbc0a0411da1fa22448068c39027a0c6c5538b73134a30ec624811d098213dc28b4c3ba1fa224480689a506da40442a9811d18a213a461f411da1fa22443f3900d1126215409e86f50ca2397498b80af20320f4c2d086db28be417c08e8497093608fc9b98c3a98732a9c5b98bbb21fa2244806889310aa3904741866718723124618852b238231846168def281e2c72616c235185930e6448900d1d06199c1b6889d0ffa1bd472e92b518723114623935f16260d8c7264c398dea0db4448900d256a19447418667113a1ff444988551c8230e45d38b4d05e214ac5504c3986c62c3c11a8c2d185e46d42e44c2da4f606146f94aa796e62f141b68aa717f2310c45885470aa630e46264aa796e62f141b68c571c8230b45538c43031249d495781ed21f6231c3358c54954f315c373852b26122c5c553900f2276199c3358c5326be3152735d2751cce4abc0f688c707c12fe624c892b17f215549884e67831249d46a381ed255d30de216863e8a2f145c2a38553186d30e62748c389cc308a45fa4e4f8e8e4dda726c2eb174d37be6f7943f18ad37ae6f592269a4f480c80344c7898e14fc6934e31838a415a715c34d20d138a6429885f24e530762968c1c897f28bc2988c1e893b12fc24e849b046a08bc01c47f18dc61fc24c3c1e5279507160e28192814703ac051495392a6261a4ddc953137524c64a989309223254c488488392a6220a4a3c953128d006e4a9801a8a2b254c28a412592a60492201c95308050e664a98398863f254c18f414b92a6052a0eec95303b91e364a9878c95bf254c56f412792a6049a109c953042505c64a981709c4b254c8614e2392a64f3a016c9530059386e4a9925c92c3254c4b04e1992a638c2708c953280d38364a98f008403254c100450792a6141a705c95321752b4e4a98ad2995f254c657467b92a619ea575c95315d538264a9915c9c0f254c9924e0592a64bd2701c953261938064a992328423254c1084dff92a640f26fec95322f937ee4a990609167254c4594df992a640726fbc9532041033e4a980ce8073254c01c4df592a640226f9cd5924a937c6326865118c10c961928a1906ce2be26f7c6550ca22c726f5d03f0c1937963268c249b8b14cc5174d7f8caa193458d4c33a4d604f49498376918f14e44634bf9827a2fe2463c953031235fc9318139118d0ba661982e918b136764a9891127c600e26bfc18904a249ec89e4d7d8dca35664a991929a8f08d469e414584da051269ec9532522498c13c89109a77254c09c8f9c9a6f104c79f4d3586a61d1c9ba4d31848e165a693d2ad0205348e2098f0e92130f642d18dcb1cfa2422690c2f12911345e29a81da9a2714dc9464d0f8ffa491a676c74326e13336588819d16dd32e627f842e990319743974c418dea1c4c207c40f113925be1b6896e986b22743fe87be981705ac18d44378a5610da5fcc58927bd2f8e299875e976714cc9624b518c9a50c259ec20f197d231e488866d85060d8202bc05727fd11a624c900a88cf119c6f2931f1fe5119e46384671bb1066e33684690d41065e7de8fb30892065a003cac91bc23ff47f68f17000e3afa0cbcfb31df63eec75780071b750016002819b03323982002c005032e386a254c5350a7612a2581c45728da40fa578c16d06352b86300947c9007011420883b3030e200c1ed49d193a23e3c15d8f5c93a30abc15a8f68939f01fc0428e1093770224809893103d5211e2bc8846936b3be471e81991da526c617182f116c926be37486eb1981268e21d8473221602524cbc08300fe02147154987a01212fa441c8831ced2606031844b219d25e60b68177063512462488be0928f0234479839892631b94488c4a712212486106853d03792446252803891e70f34974413f827e072474a81d71d91237e11188cda46e1212462c43d088210ec7f748c195c229fc1758a9c915311842b948a788821a7c23c48a58e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c009436b991a0db41b545499c1a261c01c44ab92224c421b5d32f195650e4665407789ee01da0d1d35b12fd01de0cd86f50e26224c41d80770daa12ac09b82371136213c3d48e410476415c19b823302f6169c9a5864f277227dc590891303ee1b4c81581a3274e15fc02180d90a9215341b590a68b4f1c442938e9912a6173c2eb85d50e5e1d244ed868921f6199c5d544ab826e08dc1b2836311aa27ec4ff905702f64b8488b89fd0a6e21743cf407780ee0c560cd83150dea1c4c448900d120249e49a58f77265e31e218ac3650dea1c4c448900d1b0e294c9978f628597491c5a940778dea066c29f9367026e1c4c448900d0206127403b83d323ee333c5fc8ec1134901de37a87131122403429f9367026e12743888faf0e1e4cbc03b425b841a4f7c780419b8dea066c165866f04b613dc3898893046e2c2c18a84ab1f8e397a255cbeb15fa4a1c548431594563fdc4f0425b8d420b2c337865f0e86066c25592ab0c1e3a5411982370d160a1412d8df10bfa0c52255c6f50e2622644328893095608dc2d38aff0c9e233a2d3c6f50e262244419889910ca169c29986e726960c941908b068dcf193c609832115f11a86337865f130a0b2a255c9e1072e289a248cb9f09210b2e0cd86f50dce1c4c44988991122226c43288330d421fb43d18bbd143e0b2c9a5864f161627cc57e8af917660c841e992ab18250b2e7ea82cb09560c925dec2370d41169e5de8be70b4e2a423f6c13724e21fb411b883b0dce287c9a582370596390482b817b222e379429b81910f3f3a646fc46a18dea301c389889310aa1a845df8bf31a5e2f7a350c19b180e1e8c37a8713112220cc449882b0d424d2c326879f178a2f9482e854b265a10442444c078dea066c09b8c07200e3df2603cbfb1a260f4c8fb8c069efb3df49a5500797aa361e3918d869a770d8461581ea83371bd40cd866f09ee04bc10687110092401c69d93df1d4a4d2a803c19b041a1bd438887130cde01240978237200e2fdc57f9287152510de2a98436a00f1c949ef814117a11a863508bd48fdb08dc7f0419b83361b5611b81028337066c5e946a1979a1b545dd419b833606544808be5008e2fca0cdc19b0cde04c429f8e990dea1c44350934b25de4d6c2ca46a1809234ea0cdcbd30e2219bc024819a8cdf24045ea419b8dea1c4c44d884f11321d743928723032a2eec49f8bcf127a2f6c0cd846d0fda1a84352857f0a9a19bc8574ffd8a6a172a7fbd28713e53fce2d792a2939b273492688f096870b8c5a14397848e0e5a2d3c5a7048e0fd42f14987830a261c9574b0b8c9e192c5854fe18c9e2bea69dc64b17b5276e37a89db1a753e162098dba8643123437a83209a97193c57349f986ca0d8c4fc48cf9fc23e12190c5a71a960fd42f18321119d2fc61b2836313e1287e57f8a1f17e2193ca454b5f9a1a0bac5af40ad8e2202b2616ce411859231e9c088c69a8f4e046a3489f8e86227a453c0e5114d1e7637c879c85ef036c17b4ec9a6ce3b227f6c5392515273e04089ce935f1b9c4d74e3580ba42e2127c43b1c69075606e824e82ff14a40ea4105820a05fa409c2b510251256308849495c70384a544011839a004236ac725202e1b5442d4a0b94160d9c57142cb8596288a7f0caff06ce287a7eacafd06ce28727e9ca2914363f1e1b38afa94530d8c1b289f6940b28145848367145128161b1836514091fc637087f0947728ec1b28bcc9f5f08d4a094f699ed2291a7ced187093e2b7a527ccbb0a62293a603ca250a62301a7c2cbdf1cbe287a7b4ceef1eba304478b449189222f7a7b2cfe119212f860a0836924ea2f8269ec53927be4a2c0f7809b0afa150c69e4f6394c20d946034c4398862ab2764c13d28be08ec76449db8cee43ea4ebc9db247e275a7aeca450a6631c2523ca4718e51a5e22a86969e7f07948654f3986b630ac1c14c459d8231120c5d33d255d054e251815303160452780d1e118d933467808c6c828f051c2a38cd092db25b46464a7194e227841b189de960f2c1c5018363144d2c1e1b28367160d16562ca8df89e372e1c2978b829e33283c2988b869e2f2f342998a1a9d1f1c947474f13956214c44f14f018a66290277dc047143d3be61be835a9ddf2e0c2998a0e9dbb07dc8884c139826193c5834ec9846637d275fcb0f0c9e309258bcd7f162e193c62a4ebd8a76172a755c10d255d3a5e0768fde8d1303343448b3104b61b1c2288606963b3a5c630864f16393a5e32586531635291e2998a46862b0d6c82b81e5062929c61b3836514e13a56362908d0d861e1c3034bef81920df45f74e7f8cc20aac2f38fde9cfb1d0ca4f4e778f1a1812575c35306fa32bc10a8aea9cdf1a2420286069cd71d141d483ab040e37ea726c16b02de0eaa0e1c05100aa070a6f8c5af27aa0efc9b94485890a323a649cc730a5e324a461c45108aa230a089d349022535b614282c31ad9379658083671441377e34293ba9b8b1c2c34582590c0934ee64787212706290a62bcfdf0555100e7ea8ac6830308cc1cc4101a5ee0604201810098a30d8c1b28a00890b14bc637434986d212141a44c4d806e009411e4c498d861cb428e4c45a5923392621c52f156130fe05b940898770dfc1c080ce9873033ca32847d1bbd30c669d81c2983b1d0c39685910d852f2e6f28c20954f) (ReplayFast.packedGroup 6 0x20a442c8865201a20cc37c85cb1a5e342c26286671ffe00b4a30873b0b3e154c29a8cf8898b27743a383531c9e34d437c8cc7091a0b1c10b82371466173c1f684c520ae2fbc2a19465112e167a2e7d05717de0cdca3286070ba648f22e5cce30df231946e68d10897313f43a085cb06a612e49c386110e061d048378e4106fa048c099816b0f1a0ebc37288bf0326129428888b30cca4afa2e5ce4d20dd12e63a0835320de3904091813302d605b40ae8e4d075e0df41bd88bf06b2064c2e18741075e12e43a083af0b36236c28992bf054e19922e1c7190c3608cc2e689308b4f4fac2088db085db1ba417644ab863607ac2558e3088e3045c8358cc50a6611c22cbcbd90657329c130d06b09e61d041a98261270e13ec18d811702d605b40ae8e4d075e0da416384b3086e0cac25cc237061a02ec07c8c3f081a065a21bcc3d185e4b0c627432b8e820d4c18d816b075e0b5c726836909f610da130c4f30e820d4c27d832b04c212e46278c3d185e318462a865120e21234922847086d70cac1b58cd3197633fc4848cfa897309841a984b9063516561ec940d1b9512e627d84f30e820d4c08b816b1c9a0ebc1b482d7086e12ce6818cdf2586330a21bc353086e13cc468836a886f32ec21b8cfa86d711b4352888110fe40348778cad27323362130c7190e8218441b5826118c22dfc62d8aa920de091c72683690b2d0dae1a993dd046605747269237068d09865228353063618443a0835302d60ebc130816d09e60dac5da8cdf1a1a2b7412383f50966361479684170e2a3caa1b5c4fb06d612ce3a08e4d06a605ac1d782c702da04cc27986110e3217542e68233046e435c372830d1a2a38ec05980b7017633546db84b9033224c4805840d08263b6a255c2a106c110de1ec847f07c63e941b5c46d19210c86375887310b20f642e186d9223d0c5689a871285370844129413192e232c42968a4c823327a42968aca80ef01dc5c5829b00ee04c418a81190b9e3bba14dc07706d60a6c1908437033e35ea1b5c315023201dc38880491dde1c4408c804900ee10dc0cf836a886f08dc08c43218232173c098431589ee04c214dc64b171904c603b8119062a149c78d8f190536068c0988320862b0c5408c8077046e0dae6a58d7a862b046403b86d5046e067a14dd3b3170d067e5f88a0a823301dc87e889316a22e2203bc119053601dc0cf84f71eb9067e097820d09ee4f7c5d68c70823301dc0cf86f50e2622743fe8119016a2ada08cc07702322caa0cfc07702322c2473a819f140a35ea0cfc19f053701dc14d8f6506290cae527852f0a66298a18ac6f500ee0cac389889d0ffa0a6c08c831527722cac1b58a44862b01dc08c829b06290dae0fb9111156d0cae14d807702322c2473a831486433a642ca4315940a2d320cfc119033d0a6e0818119846e01dc18a829b0dea1c4c1908a45065631c47ae83650c92234464c836b19223ff4643848f086e04643a18991132622743fe88910fce40341b68e83134a3e6c0a08ba70fa6113415a8557033a006404e847d0ed20c9c7ef90c507c646d48c88d2a886f1bd43898893105601dc8da84b286d71bd4255432b853601dc18a8321148a0d947ae8d7a8643291427b86f50e2622743fe87bf19210c5618a84f100ee0c5437a8713112604bc4908189190e20ec415853d041a13dc63d843718e10c5618a8077192213b4638852f132a1bd4389812f1136213c69e93a3190d0c5637a829b0e262244806807719224cbc63d429b80ee2f620cfc20d025e488402885a680ef067c278807684b71c2495585af078a01641198e18833f01dc37a819f0e2e22743fe825b053628a427690392696193c9dc87bf13ed0a6e081825b846e096c0cf8717113a1ff44808a410f7e323212dc23704b601dc276819f0dea0c541908c692696193414d8f768643155403b4315a42631ac7478b4c84b701dc37a8b350e4a04bc38b889b109e096c646898b1a7a0a6e9d18c8284b713b4636419f8dea067c7f0825b24e20daa12dc103033f08dc337419b979a047c5e840778336096c2e58321062a01dc29986f50e2622743fe819f182202d44f6419f9822281a03bc5cb04b60c5419080770dea066c389889d0ffa224c3eb85d70d12067c05a8ac2833f1c84392832b05d6067c14d468998222cda2ebcc1114a10c5619085d7062a1d0c29393708643172c12d819b06422d8434543218bae172c12d807703361bd4389889110662264432889310561a24345864f1d7e2c8482e832107a64aac594468b8dea28a49a54689a7e627e49a545d784b601dc2eb86f5166a33422ebc5cb04b61bd4826836a8b9708dc18a85d70b96096c03b8f688b97149c2e545d784b60c5403b86f503361c4c44985d711a24d2c1b28b51182229a22ebc5d71ffa1bd438988930d1215dc3268c83028231e2344cb351481175e37a921314764d2a12dc31504b6173e106812f244208dc11d85a7814202e49288bb106b5096e18a812f0b4e413403b819b07c2096c9858b268b4f0c5429e86f50336172c59a8c11193512ae61a8712862b066c03b8315095608dc81c86f50e2622448068a292696193c9dc932f164112ae0818237062b01dc37a8315209a040c81c836b9fa64d2a18ac315025e01dc37a819b0e2622448068e41046a08bc59a84ab06d605ec1ae92af06c2)) (q (ReplayFast.packedGroup 6 0x17f499140a5858a20bc720802d06a60c6c02a81231ab200a41cf8233046e196c3008df90daa4724140813f061a175c05280b7239e13f491e83ad8b02065a1cfc2c5005a0d4c18d8029291e0d6c77c836125ae07ac41784fd073e14d41f1872f0cba1a841aac46705cb02b461442c59c8200b41a9831b00aa048c6ac8029270e0b9421b837b027e523c007865d047a00dc205835300524e1c172837b086e00b4720831b00aa048c6ac813f291e003c32e830d09f630fc23f824382ba065a007c00f0c8104fe11b865b0c020c3436a80bb06a100a61a98028820b40fc2f7897480530d5430f82c50ba6173411d82331c8200b4708856b050200a410a8207019e1a34214863e814b0c6c974870b13764282014c02d058a0d5430f823b1c8208cc708856b06361e7c2ed81170ba617342ea82370b8213f40ae85750e8e393c69a923d1cca160429a80a514660eb401483590a4e03442818595020a34a46d88db7100636ca082c3850bb60ec4281831b022e1a2c1e686e50bda0f44376841b0b86090c09f804100ea1d9c3b5880507ba04144da87951461041699c8ed11c723aa477a8199020904fe7538e371f563e8409f807f13010f3634583b10a0651ac24583cd0d4a090c2888ac91ff610ec7dc4511939e09347538ef31c6e04fc28846a58fda2e02345cf2d1e664ce479545c396f22ddc5c081410e250d5618d816b058a184417285c3086d0b1601686210c360d542db87030636523c3728117172a0b141ad8ef906c2064c1b484fb2252129423f86472686140c60c8c1b2586307a124cdcf0492375a2eec6410c8602346ac456ba3924dac255c3cd0bd910de1aa8741075d0eb688192f307590bee14f8360805b00b417d83530e8a1a9217dd0ff02d60bea080d35702010bee016874528a60d4c47c8123086e13ec2b5802d0e8a514c21b82fb06a623e41d585dd00aa3074361859f0cbe07b411e802f1bf6157c255456b8d5215ac82b45fda68617f490145dd8d72399221bc15d005a1d141a983ab06d2514c18388f920aa015408b82fb09fa4e1c2ee868b086e1adc36993231bfe065a369d0c9047a00dc20588db27ea065a35bc6b31e16236a2eec02d0e8a514c1a982fb270e4d1c9c286df0dc20c0486b8307075623e482a85dd03ca07ac35b85cb207e4c8c96e8c488d6f07ac27f8089019e10e43598dfd28b23894a35836b217a0ec435b8dba88072b5c2018ac08d6f189c46d8fb31d5e3f048708fbc8c4f265c7138f571dca3d3c78f8f5901a60734313842505761df21b5c3d720f6364c6e88dd906d637b22eec02d06a623e482b42fb85f60d4c2ee87f28d13516437391ba8bbb0d4c18d802d0d6e0bec09185dd02d615aa337c05520821b9428a85b304791776016830320ad165e06980db1c2916565518aa10ebe2aaa2b5c3530e8a0eac2b584fc89671754259456b83ca519492f451181aa42b21bec2b7057e36821b5c5dd10790bee1b5906e80e7037413182fb0fc601ca1b5c02d0e8a1c6430a836b00aa05ac11e9453044e1adc92f8bef20ae38c428886e486d70d4c01689b711f100b6016835306d640dc727436b805a13f4195c3530da509863378688805b00b4612832b06a60df41b5826109fa393c69a82c7061a02ec07c92310b9512ce3e683e886fb0cac11b83e284c300b4130436b865600b41c285d5288e165a195c353005a0cac1b5871109fa393c69a82c70636045c1be830d01f2169c51b8c3d17c630ba1bec35306d61c4427e8d35042e0c6c0918e4f058e5114153923d1cca16041be447186a6169a1bec74706fa218a1b5c353005a0dac2598a6b19c2331499a8b63091a0d9c238831a89670cac1a9802d0e8213ec9c3906f022e05ac72683af06d20b1c186847f086e02ec206846686d700b411b836b14d6318c6708cc51a123574299859486d708dc1958353005a1d0427d938720de045c0b58e4d075e0da416b8437096623441b5432b86a60cac388856b288d21fe1a993dd284e21760ae83468f3f048c3cf432b805a0caa3d1c5f3059100b601687a306a61c4442cd0370fe520be1a987f39c9e13f23d1c7a3046e0d4c016871109fa393c69a82c7061a085c18d9055024603e43f980b70e8e0d84972886303d6146446d47f38f460d4c01687110ad713f469a831b024608dc72782c7061a02dc82a85d30ad648f23f6c50316ea50f493647a3805a511c1a9871109fa393c69a90d706d20b1c18d80550fe608f41869177006e03e43d183e90816119c3f647f386a61c4427e8e4f288e0a1c15383e31cca36ec71f85a71c891fb662e900e8fc30a748bd47a3847a0c3401b822701764b945d5479f8be61cee164920320891b9e2f992028dab388c1e0823307d11b4e3a086a58fc24d52350c5d70b320eba344c6891b1d1a2e4ac89652586257a344cd890822362a2e1c61b047608dc163830d016613ec2e992bf0b861502337c66f082e105479e466f9a6e3d1a332cda50822369a0ffc0db03fd181e20b84131d71175e07c920e8b4f3eec6dd84171f51140e28185a71c1e36da2e7c4c31f69172e6dd8fbb082a3eca262c125063512e63f98828805b12e401684fb1a6a0da41a98747042e0c6c08b881718ea31fc24684af105240345198209256900b627d8d3506d20d4c7278747042e319453689dd19c6331c18d848d0a66045c09184af105e) (q (ReplayFast.packedGroup 6 0x1f562d8865b0c8a377c9b547c3a5ae42849a487c28f9b1cac28e47c39cda0d023cfcb8d0ca62b9a3cad11b0f9d1e360fb8bba8efb2cc436447778caa2b9a3b1c65514e51a3634688c08ebf0d1c3a3c15d221d1d06a498df88dcf02dc9db46d386ca1f0a35cc5b71bd51a364d88c1713621a3214ac363052a358492346b7824604cc01c46398ca618e2354ce2923811a96989843720151a8614080ce8a5f14bc58f468d85ce2c32345c66101720bfc1668c568cdf29242968c8a80370d4c00d46658dc618fa323c0f9090119061fa83f0891705d40bb848a8c730b9c22e46338bfa2cba212c6530849189e6d48487890e1992304c27d1a75181e6ae864d1b010df63b191c085d30df4174439d873a00e212ec25d0d85180e32086430b7a10ba2fec653195117a60b88640873b24441ce431f807210b418f45d78bba022c6ac8c370071132e94493ed0995170e637852b190916562d185e086a311841a8451185ae4cca267c655164912869de889e892f3d9c65343a98caa2bea187c30f07522c32238cc630cee317a236d313086e07aa1d4c30f0751118e6b9845f9206105c691443781920a14615418b8312062c463442586c62212063d33d018e4aba202d2511e711006953916f0c7d00be0178b650ca22d72172c2e524e10f4699194590d85081e2df8d59040e022c2ee43af819a3b5a1cdc4a1255100b62dc802d0c050c36186839b1a15081e2cd8d590c7218cc05f8206875725e42e543a986ca28221cec42d07a10e6e3288ca886fb0df466083d919390df61ec8c7486d7400c61443558a6a3d7a187c36706c628b2186c65119390c1e371936f1be90c0e32a85a304390b961b68f1884873c5c1b68eee843b1ba47754217819202dc187421583ae3b4a103c5bd0bba411434c41c5838a194c3288b26838b326c32a8b2c82a319240078b58805f194c32a8d0a80530d4c57885b5005e13c4014412ba3aa1442051c5d50c3901c62cd8206805f00a4017837902c100be01484f306a60c6c0388151005e41ac1a9802900aa028c09181c5269e04ac70d8fce838b00a411793c509ae480a051c0550c3e048c0e28237276a40bc10a86d512ea028c1034215838a187c23f8601042907161f1835482a30d4c18d8071005e00a40a885af00aa08cc11b934f07f50546835802f0c420b941f1802f08fe11c2095d3b5189a1022038c35300e20c6a051c61f025501c6720802f20d601c41a981330c3e242c75980a3024611fc0148e1b153e3f3c2e5412b88fe172a051c47f07c60b0421b846d1fc501c60178029024604cc72087090f1a2b7c1fd8df7044618842668608805f00a4279874500520ebc181830700e24f74a11870d01464804017870d1d6a052c43f402f805e08f4955815081471c3424b93a102564104337823d0182197c2e68ff30b62120471940718e8a0d4c051821d01960ebc01483031c820d4c18d805500e2101422b845f0802048c7088df920b218740e283a9243101c61a983af0052390410e80cb06360154186812300e2159410b81eb1ab222fa038c353075e087418d830d073a01c423186af04850c361a983af0052390410e80cb06360154847839d20d601c43a2845908b6048c36a8301061a0d840f5851326e21874121430d860e0c0c82a830d15c10c06384878d0c1908761d783071c820d4c6578e6a842f032c230856503d64c8445f4071875e1d141a98071073a028e726831a80e30ebc18384810872113c35f839b1e761ae42ca91b700520c0c72080a306021d141a984c10756423c18d8e6f00aa41ac0918541042e13fc24f92510cde1b7c267836b217a0ec410e837d28d6189c2e180711f7a3f042128eaf1f6e3ecc41b9215266d170e46d8ab6884b0afc15b8f6c843b16542a084ff04390daea35836b0bae170a1bec6b71849087618384810872113c35f839b0d6e367c6c9837d043a09d43ea881f084a36d22ebc5d70c4e3d0c1da8f4e8baf236c7e093c918b5170e6f0880b1bb10ebe1a9874518160eba2cac6c108fd15ae2f48fce858b15ac1628413082e3f2a2b5cfc51b7e10547e145118b6e0fea245cccd12b90fee71783fb0071121e20b84151f010d5630e847f06a911b6558846d157110de0568aaa805316d4014442988a2121a1e6c04907c500a6835802887531cb43a28aa70d860c044a68896873f1a0c2ff8e611cf10cae1b38d7a858b37042088dc2814b02946c2413f97da181c09f421588ce081e0808fc0827f35546a9410198ba366a016c6e107a100a6014832b06a62162014c029027e43fc091813306a600b432c82c5042a081c080821702e200bca49823c858b00a409f90ff024604cc1a98745005a196447c83ab042e1a141cf82c5011a2baa1cfc08b15d50b168e291c90b7e08f210bc5dd011620d46ac8972827f00b4014813f06a61d1432c839f042a085c103831b00aa048c18683a9058a1874a4985cd02e219043808e04858b196434182c50bfd0c361a9865906061abc2ee808b044a20d4704830d1c210e7e1a987450cb243fc47c83af0756015409186af0bba022c11288351c222bac186c42912e904fe4db813e858b3c2c3bb413f8c2a0d4c32c843721fe23e43578055024620d42ee40a59e5a1054798402980520d4c6054029805239040168353063601540918d59014a04fc30083bf1bf104fe81f948f0c8e) (ReplayFast.packedGroup 6 0x18dc1eb8e7d27750446046865f089e0b042d88601057a4eec1e081110e8611f41058733102a38940c68df88223197c1608601089e4eec15e85b10416257c86384810932205407986e504ba088c711810d0222249419c817884bb197c160844f0c024eec2d8820b0a6e0e1c12e936a870f0e1c32f82c10c0202341e0822507310e1e32f82c10c020f0422785b12776082c24c86e5209e0ef41c384f90e1d0e1e32f82c10b621804276820a858326849d583ce80f3036c03c42bd889e18049dd851906b9097635893708403197c8cc90370d9100ae32f873d0c2a00aa0d6c363242d005600a82f300770be403b40159cf209f4003400b9b6a36e42808d5e800f41cc0248007106a01540288fec800f41cc024883500a241cc0058103009220d402a80070c3a3134a4785b70bfe00a42178b310e0205d400a4007800e002e29e874326e220d410681c2800f08940058d6d000e1a1c16186c6800f08940058d6d000e1cac8398049106a070c3a2808b20ca1b1c34282008017001c3959073009220d40e190c7019a49440ba948e800f41cc0ca81032722131c32c83cd0c022b8462686ab00760154014948f255a3fb4293825d009617fc9a482f3000e11944a690a523fe0e0c95786c51ef606b433390eb01a2002c1c38d0107120af458882c11e110e266e382c11f910af60e6838b1f0e3e447938f8d1b5a13f422282bd0826130467e4387805211bc5b78dc716222f743c481d907de35ec32a8bd4801700a41c3846f12ba2dbc6e38b1117ba1e240ec83ef03f64434851828f0f620dcc00580651f210e1e1c4838d070e3c0a1c4cef107123dfa003c029189a1b3436182d727b6419433393c301a2119c27e81650982001c7848eb71ba23f6c17b8fe2800f51ac17482c121fa403c3c491151132076415e80070f924cc447d826a84bb196431d825c88df00a454b882f0fa62a5454d8a990a8e11bc2bd42a9a2620aa42c5419b9126224441d900d033526562f793229323032c05b91e681af035c408439b972a0e6c6fc4411887622ba198c4110661262e3c78809098611246a4821e854f0a9c18549878a62496214ac2e305292616066914e9303434c2178d17086125fe869842e92e70d6c1638f388fa71f4c54c497181ea0c424b2c43703264c4a4afc0b923c925668648b392541248e1788b42800b248c00284151b55254e02e80631b6524f6226844b1f611a6622a869892433cb42248f3282ab0c6c02a823302aa2b4a489c6110e3d242648482e320f1242653d82eb15b51df6a2c840d26461df2481c8c1063500160028ec7000a384c72d42498492378a0aac6e30b661c340aa80388493092420a84171fb1240614e800e91f31c347f2411586b20452479cd71166215ca12bc2571221236e02c80388b7b194c338934d18ed044e111811284e716f4139860891ab19640b886c291a30de43e1c7c30e1628e2093c127045e24c2460c7071b06057428847e38cd61aa2288c511225d1076328841c8fa72a441ec8a8c8eef4b643544763a1a610d209dcbb70e6d015e29f813b00ae517a23dc6610e861b34362847b08fa30ec929822a86431944190452f8a5e2c921b5c36b19511d6e63f83f5194517a632c85e88eab23cc2ff4511a1120d1a064c0c901961a6a267c0cd05aa101c3064485899612121cfc5b7073d0d461a8863e875314e465e880285f316d40834121830a04840de42159bea35f20e7c1cf042a3a420e7c1cf03a63ab2172c27d1e71066e6ad87e3272d046608c853125d9041e172802900ee1bbc87e8891201a041c08ec11d2031041e014807705ca4c0c807866726be194439190fd11321f24014807705ca4c0c80788b1089a0a1c0cd8551020e0cac547893d127e2da45eb82470cfe099417c8266865707dc9d34107916215443f490fd11221f9c44c87c9201e113450788dd13c6290c50d9005048e19fc66e82ef064e041c3bf419ba1fa22443f3889910ca1f242e0802900ee0b94981900f116211340cd8983156228fc5c38c8f17a64014123867f1b2a33741778755064e07c408391e285cb17040cd832b00523f4c1d494031e320b9493890fd1d1e22746878b24875317047e9819b0caa133c3bb83a91d3a27da195c9e31e2629cc3b1832a838b09f49af868f1e71047632e925304fa04720cdc02900ee07140cd93030eb622c428886511912154c2788c7c8eb707141178235005201dc32e9303201e22c4333854306aa175a0cdc1c5005201dc7fe819b0a231bbc468901884870f6408f419b80ee3ff487e9303112620ac37780770cba26143a1871103361444054861c83372eec5e683d9033507163e981c500523f4ca0186ef09ee3c5c4608a4704861d6a3e9c02900ee1f4c7e98d7b0a4e076a3e9c02900ee19643a18c4d1fa61c441d4877706da1bd487e8891113a144480687fd0fa611ec30e8d17085e17fa468c5a104fa49ec41b8c2b006a064a467c31b291e34ea3d2d2cd0f4a214a288c6490e46224444e900d0ffa1cd4288838e8f8b1f1487e48c78b6e4b9a460cb1f0a6627da459c5c1092d225e0448c38910b02dc73f487f9c82399a431c0e32975093e1da824e9007200c6ce44dd8df2137242cc547164520f64508d59030a49ea41bc067114210ba417c7631565200e044808d0a411fce24c92e682ab055412047ed81b2268a3f1c6672689)))) (q (q (ReplayFast.packedGroup 6 0x398c02d8f2e81db3cd407c80d71e6202ec07e80b1132a17bc79584d909a2149c9538e9b1e6603c407380ef1e5e092c02f8f211c3a3b7c07687710ffe0044a6382af0c461e0478e40fd81f202ec79b80fd1e5615b42b5923081fb03f479980d71e62110406884171b0a03c407380ef1e42387476f869f01da15e45cd40fd81ae3cc422080f901a224cca3c8f2b1e5e105c0428d8502e603c407381631dbe3c8470e8e9b01da0ad402f81c90f7503e606b8043014903de31d94670bda4ef2079c3c1231903b635d816d1cc5010e0738e1d01de3b7c0b681631cc63a6c0ce80430d7603fc84b40d781a203e407680f31e4238746c2803d01fa3cdc06b80750f9e3a3435680f7271e1754358862081ef03f479b80f91e4203cc6c280ed1c3a035c3e78e8d0d5a03dc76f8301017602e4059850f132a17bc3a88f330982136426b92a70d2a187c30d83b107963a6c7978623088a0e6c2118e6310361e4c5c940d781fa3cdc07980f71dbe03b470e80bb01721d943ff80d70772398c3a58f330f2a3cd435685ef0ea24a9c34a83b11e5e188c22284228fa712f41df90bc8f2b4e3c343c4bd0d0e3cd23a5c5851e6a1ab423f450f89a2265479a405b832a0664765810d00b50fe6143828b059e3c7206bc0fd1e6e03dc76f80ed1c3a0c041dc8e6301ae143c79783f90fa5143e0768e1d01ee3b7c07e8f3706020ee473180d7207e539495343f981ee3b7c07e8f370602034407c8f2101da38740798d850ed61edc3b2805d00ca0acc1578f291e3a0fe40fd819908970d6476543f981f23c840798d8501da387416e82db0f290ee63b387730d750c060e681cb03923ccc7948e9b09aa0ee206bcf2d0ed61edc3b2878f01fa3cdc0798d8500ba03dc76f80ed1c3a03e479080d101ae110c4908f2f0b0a0c0426084d51d36143c3a58eca860316141dc81431e523b2c1c591fa81af1d94404876900fe2b8c06b8f291e3a0c0426083b91e660f9e4c5815d1d350c061fc937907621d3c79740fd81e636140768e1d007a034418087f7271e01d43fb8f2d089603f479980f91e420ad40798d8500ba03b470e807f01ee3b7c068876507ce21440e38eca8fef03f43e9cf330b0a134461f40fd81f23c8415a80f31b0a01740768e1d007a01fc07b8edf01a211340e6912510a21dcc3d88e3501fa398c0ce89cb05c607ea07ec0f71dbe07340768e1d00fe03cc6c2844d01f23c8415a830100ba34fc3b48f350a5e4e3c059805502ba3a6c34484c1099a135c04e904101fa480c01c452f8cd236121f3c7670ee61d9407c8f2101e6361402e80ed1c3a00f403f80f71dbe03441f38ae31e52025604a828b06b23c721f3c44b088e3cb49d48f2e860314bc796844b01f23c8415a80f31b0a01740768e1d007a01fc07b8edf01a20c043e991250ee638d402c8e8d0baa0f9c626828713961f5673184bd0d0d1f4e07b8edf039a3ccc2c28c3e860303dc76f8301039a072479984d51d350c062978f2d089603e479082b50cce03cc6c280ed1c3a00f403f80d11c6a03cc6c280f91e4202cc74685d500b20f9c01a830109e61872390c6bb1cc514be07c8f21056a03b470e807f01ee3b7c05d80b3077e1e1c82784c1126613642668f331d36113404e80fd2082236a293cd851e62029420b856d1e55121639e937e852b1ff487b4127824e14bc2428c4318d240e43908527052a09b494847c386323dba3d2c18924ea0d841b4826d05291bfe37f836d0ce24e72297c5b52071049e01487a518d2049c70b852f20724a4c03b4127824e14ba3d2c2f32071049e63487a5024d149e93b9038890b33d45e94127824e08dc4b6412799261f0c383852726c240e41a784850e0e501402a81268f8721fc81c47a58a5e149c971471f8e0e0d3c30d871e8eef194c98492d92029127629f813d09391d160c282fb1bcd1b1e13b82aa863f064418f46b985ca494c16a8c2c82ff106c0bf46b188fe13d41f146ab81b6468a2e7cfbf0b9e3ac2343c5d507c518de3b486688af70ed412a94370125083e10780ce86a30d4428e45379c3a38e46948ea31c6d0de61bc834b0f85146601a8037173a2592263c02900ed11ee01883fa88e3194c63b446f84524daa233c5531835113e0ae831a880f0d5c83443d78e06244a169c5af0c221c0c9b98925019a0b4c2038e46879f306c37c83cf0cce113c62f8713201e224c43483d6889f306c37c844f18b231543898893112221a48068bcb25b5113e1e7859b0cce306c37c85a3089e1e243fb90190aa635fc3268c471ffa313a227cc630eee0f321e7c61d079e0fbe1a68fc087af0da462992b718b50f3e60d86f908e21c4c4498855079e314c8e08c5a879f306c37c802908e21c4c44d884f112620ec42a81011f2a187433b896b18aa245c58d83cf06d21cc41ae835b02f60f5c62791172056311c93a8a3687af0a7423d43cf8fd222c462785531ffa311a1e6c6770c9a1e921dec703071b184c349438984521ae21c3c36d27fa4f84923433985e219ac84393fc858324246078a9905ce2c1215ecb4f05c62b4212ec2c50c4e05d41c5846282f33e5c7948f991b5e3dbc02082b10826098c9f44111811a197c0888e7b02f210d42178601019a02ec065845b0faa2354363829d0e8a0c220bcc35d0a2605e43a5865f1cf602347af8df8831b1ea442541798222197c3a186c308b6) (ReplayFast.packedGroup 6 0x14c9c784291e6102563108f3480bf46dc798405b82d63b7a029c417008705b46c24011850e0a2c0038f1c801b059c76f400389a2017c79640018086003470e80031e5a000407680bb016e36140088edf0b123cd402d8f2b00a63cbc68c856f098213fc405405b816602ec05c8edf1c0e3c8406b8f31087a00f42a180ed01a20ecc02d8625012a1dd43bc90cd100e209c35a818707b645b423a86fd0b2a4b1c98d4095816602ec05c8e071e42035c79880d110fa0b9c1988825219a346426086b480b700f43b3876f0ee62014413887d01260f6c23a8473051e261a029c3c11a89004670e8d85007a035c798843d01da034404a805f0eea206c41284730aea1b9c27f80d1016e1aec04986bd00b50036001800101da03440738d85001a3cac0088075007e1f5479a401181ae3cc400080031e5a039c6c280e91dbe017c0068f2b01d63c8421e80ed01a202ec3b2876d0ede1f94413801108f215d40298eb31156482c794405f8982135417b8e9a80a715d4404805301da03cc7978c3f09824de2008c8090002000c07380e9001a3cac76f80eb1e42361406b8f311e5a10f403180ed0d3a1a7c79b8f3500223ca436e85db0bda452425b929f1e5d00461b4838b15c60e9c49c400d81d23b7c0758f2101ce361406b8f311e5a10f403180ed01a202ec05c80411e6a487c03a85db0eca1dbc3b487ff104e003434e869f1e6e1b7434a8f290c46072c15c94c71e3a18ec797400d81ae3cc440486b5098203a476f80eb1e4210f403180ed01a2505c23c8f2f0aea050c7658081038e00644088f3701ee3c72001c00101763cd426887a325b9000605d800100063cb479a8009132a10343f890468013135c2668d2680073ccc0018f2f016e02e405d80d71e6215e476f8e011c3a01fc0778d8500ba03d479080ed00120a1c1458f1d059e3cdc2a88812801302dc05c80bb01ae3cc42bc8edf1c0238740778d85007a017407a8f21087e03b4068887d0eea1de48668769104e03e431284750d3a0b7c853854d0d6a0ff479585db0baa186a001c0d71e6215e476f80f51e4202dc05c80bb1c0238740778d85087e03b41db800310fa1dd43b890cd0ffe4de42a284208007035c79880ed01a202e4143828b1e3a4944311842310361ffc3b488210c4a0b9c23a400181ae3cc4799843f01da000479680031c3a004476f80ef01ea3614790803d00123cbc00687ed05b23532004c0ef1b0a03d4790800901ae3cc421f80ed01a211cc411877307f221f200ec1591d35004603f806301ae3cc421f80ed01a20074008914a803b002406b8f31087e02c46c280f11e420acc1578f291e3a007441188190ee6017c79783b704aa112a02fc0d1017218ec928828706b203f404b40099e6e002479080f11b0a03d476f806301da035c798805f0cea22b4412809581da18da02fcd851dbe01fc06b8f3101da00443b28668801301fc03180d71e6203b415a869f114e218c4128edf0ed203bc297400380023cb40318f3301da035c79880eb01d23c8476f80031e5e02140048f37056a1a7c43140099e5e0edc0748edf01d63c840738d8500c6035c7988f3301da199c02f80091e55017e0208411104a208c423880710320abc02f40099e5e02140748edf039a03ac79080e71b0a018c06b8f3101da025478e82af0eb20024431409580a60a7c41a85d51e6900262ed869d294d000e0748edf039a03ac790806301ae3cc421f80ed01a2000c3b2876f0ed220244138811012a229c78e83b10e9e3cda001c0e91dbe07340758f2100c6035c798843f01da03440018479114e1a7479a8f3702c63c744088009219a02520b1c74f0956238a004c0e91dbe039c6c280ed0012484204ac0ed01ae3cc40758f21114e3cdc21f80d108f21a740738d85110e176ca53400381d23b7c0738d8501ae3cc407680d1104a433400180eb1e42039c6c280d71e6202ec15a82af1e6e3c7431d84310762221c2ed822a80033ccc00080951e5e0f1c0b98e1d01d6058a0b9cf330002025479783c70162361407881639e420ad41578f370e9e3c72058c0d71e6210fc07680d1238602c207ec1991d9502c60768668812b035c798843f01da007441288230ed2201c40c8773012a3c8407580f10a5e387204ac0ed01ae3cc415982b5055e3ca479b8f1d012a387411281631e5602c402c80f91b0a03bc07e87211dbd058e3a98501089503f605d80b3077e00e4204904f0bf22e5207cce8d0c4902560738d851e6a3cdc07680d71e6202c47958041076a017ea6386a907b5007607680d71e620344239400181ae3cc4799843f0002387407380eb01d23c8400e8d851dbe035c79880ed01a2000e02e882510421da4008800300e9007607680d71e62034423c88a70d3a3cdc79a85ef294d000606b8f311e6610fc07680d100fe000474d805f03ae40ca000c07f01ae3cc4799843f01a202ec05c80b300023b7c07791791b0a017407e884d003a3b2c7948d85007a3c8407680d10cd21d9c3b98094801b361401e805d1e4201fc06b8f31087e03b406887ed08e60a2c4108f1d109a007476583591e51000603f80d71e623ccc21f80ed017203e426080fd0ffe004402e8001001a36140788f21207e3cbc3f68423050e0a2c31192511e3903f607680d71e6203448a540f99e66073403f80d71e6210fc07680d1206603b426c895a80b7)) (q (ReplayFast.packedGroup 6 0x197c03d84f725061b9203dc0290cbe16bc0028743046e52743978b391839012e07c865f0e8640dc02586cd08fa01ea07cc0050cbe183c86290370941032611b8005005203e432f874311e603f4307811301920422089c8a922aa1b2207ec0f9005223cc32f8743205a1b3207cc029000a3904089813f0ac6158407c865f0e8638cc2e687e101fa25ca09fc561000a044c3a180f90cbe08ac3644113a55613a402c85af07ca4fc423d41098d8a359c36440fd95a615ca07dd0a50d8503e62c18cec81a3164c67640c380c21d5a002c23b12f2197c7328005153e08cc07c85d50e86034432f86c90cce185439c84f1000a306c37c8b3f046e00a42d88701081a524c2e0869d185243f4448900d01f628bc87e889d0ffa226443287c912a22eec4aa8c2305c6491c8888789018609ac1b781f510c609347c140fb8f124e2c2a18b1306aa0e72002c74301a2197c0ed85910d9203e427885930b0214f439c85b10e021034a4985750baa092411b90dd01f605c401480050c7630aa002d0dd08c6073432f85b1022609843228ac9000a0c6428140058c4e0ac40308d7908c60c6c0b2834d027e00141ac82c504ba0c8c5b44005800a273c8d140f981a2197c0ed87430b221b3207bcdd7088a374a068c0d101e70084012874081a31d0c07b85b10d5e08049b584f101e640fc01486150c1e197ca4686bf167e2a94311869d292209f43978b31061235c429a898101a215cc9dd842f0e1e00d41a68193063600044a9850302ba306c2e781cf127a14dc15f807f10a21e0c3b288450cd2025c34040f781e6197c2d885d90e864af410540f38b62197c55284f129261d0c2ff89750d0a1abc35985d9206e01648ce80f3019e37ec07a92ad0a6a14ec2b9928320b6480444b835d255e0cfc19a819681e7197c2d88645053a2a9405b8029061103c613f929a81df089414293ad1ac503b628d900a81d716c4033823104725254216803881cf09dc1bd835e81af123c0cd404d8c060ebc929400d809a0032069c6f1062a1782061c3f70b52177a058d3db12e5029604d82aa812f4c546de40958cce4e72047c90b00010226729849500b246b203cc3650fdd01d63338c2c80b70bac1b18385050e0c2c68d877680a70d8c171836d2739010e05f80c129261a6a00ec6b70635005e3098484802313dc1f1400180020c6a006d0372541000ea4191390821000600b805300860004001816d1b0a007470e803d01a601fc02e80170aea004479885990b2216142288edf1e66073402d8f2f088a0ed402f8ecb011201e40ff800d1036207c3b4877900ea1e12006c3851e5e003421084ff03d60794794838b1e421b0410b407981a600f402f8ecb0112073402e80010f6a1ecc3d887690ee64cc403ac7cf0f820ab416c8f35019e2644790405f833215ea008c01702da3614008843f08763ccca3c8f2e8087010c797805b802e000c278903e8087010c798816d1b0a005c21d801100a71f4c79540438002000c00b84510186399200ec001001a477a00bc16d1b0a3cb400b8f31014a10f40088f2b01be00340018575000248bc70e91c30cd1005e001801700be3caa00bc0030b323b7c2c28f3302da361406d8f2d0826010403a83e70ec900460018575002d00360018575032a003470e81b5035e3b7c76581c700223cac00e8f3101c607f43da87692906010a00ec0111e56003470e81b51dbe06bc76581c7000614f40ca8575000205b46c2804101b607f43da876900ea3cd49c791b3263900460068e1d036a3b7c0d78ecb038e013c0ca80030002004402d801d009a361200ec57501b607f43db84db054a0a7c1548f211e3a24843a64011801a38740da8edf035e3b2c0e38081032a000c2ba8f3101c607f43da87b90ed2209c3e98f2d00c610f48d1816d1b0a029403c847905be4764790400d832a0034795816d1b0a004476f801d1d9602240478f3100a602941df8e0b05a1023e0068f2b0006017e25e8e6507c6174479a405b8f0e114427784e10092120a00ec011011e000c29e8e8a802305b40ca81a91d9600740088d8501a61dc498040118f3605f2006c01101a603540068d848023000c0ae8e9b02da01141e981950aea00046c289c71e62166476f81c905ea35043da87690cd24e3c79a8451090634940088f2080a7038c33487670ee64c0200bd4830ede209c457400380b605b400186871e56005c029938f012e3cd4798861309e6516200bc0170052307c3c68a2e802f05b46c280030d0e3cac0ca80171e62017c4e38e1c80bf014c0ca81ef000206bc0dc8ecb012a02040e38c2702da038c0008d8500ba0104a4190e50eca1dac1c287b703fa11ac42882ad05c20c44790401783de000c000816d1b0a036c00b805f037211fc04ac1d107d5017e3438f2b02da361402081950002387404987750ed219a48db938e802f1a1c795816d1b0a01040ca81b1035e387404987750ed219a479a91b3012d000e3438f2b026e13f40b5816d1dbe361400b869d000605b43438f2b0002014c02f938e8007010406d84c1000201d43b2876f1012209c0018f31236e3cec796892123a5000e00188ad1e65005e3438f2b026e05b46c2804102d63b7c06d815d1d3613f42608127022e025c03a87650ece1e3c4028149111e005c08480950b820f74257847f10623cc444d871706d5025e3438f2b0002) (q (ReplayFast.packedGroup 6 0x3acc2d38a9e83fb2a744f786d315b107d625184e511f107962d98efc83af32bc1ae41d580c2510a0e9c5d5261d07462db85ef0b3a18fa0e7c5b7160618ec30641cb88ce312a0e3ca6905e2289202fcd1b203d0116022805e83732a7c61382e7234d06d6a4787e0836700a4a3741b1a0da40120d7c31b02da140a0aad367093904fe1b186550fae139c88e40739b0601ca077cab909f203bc95583d30c2a197c39e8127109620ac82e8aac81df185472c84f90df2152c01486150cbe1cf4093884b105604fc82e83d3046e18044ac80ef08ca441426e413f8c2a197c39e8a8315220db48ca8465046e1b0c3668357027d052e0a5815483530d6c1ae831b044a4d240c88055112903aea4980ea80a71bec02941a39c82097a0cec6f50c71066ea5085e882fb0d8c0be41998a563d520c3c1a3024d05be0b7848a83031d0ca4e401b8e56006a0bec65324ad05ce2db820680b30164259416780b21b520b1c5af0cc608c43bd83fa829308dc61041438e521a42044c65f25560b4c1ef8088827f00a48f58bb11f3d044e72093d08213219ca0540fd924e2a9a07bc5e701ed03e635c80f7a4a61a2c17240df869e240a06cc60f073d034648b92c7072d0326389889311321f5c3ae80c390ea05143cc40ab85fe1b1a053c6eb245501ee6d1871d1b5901ce39e86130cb21a0c3538d330d890196338937c8097095c28240418006120a002c4992505000e32f8e7d0006001432f8029046e390403b85190301000e03d86150c1e000c61484f10eb500f633b839727ca3a0a001c07b000600f430784f10186103201ec03d0cbe1d0c73286c8807b01ec2788994800701ec0648005000610e486f80410d5a3fec564843b1fe1000e03d86150c1e000c651804b0192034403286af0d5a00f4039808518522aec2ea8627018a09242818261022605940b782630562091c6a98e731a8501ce068804b00f60194357803d0e86197c0028cb50d5a1a742ba8dd31fd204242ea8fd680cb01ec30780c901a2001432f87430d3a15d407e859f0d924d1c032807301b202ac05381131fd63fc468381091fb103667a38f4501be04246838f3c815703642ea857501563c3c78280df021103663f084188157036c02e8575015604247f4843521be1f848ec80350196392c40794652346066476d40ab8aea3f5c21a90df0fc2476401a80cb1c86203ca3291a303323b52039c07b0c1e1d0c32f80fd0d924d1c02580c901a2001434e85751aea375c6ed8dd51b16044c0718061057e1f848ec880f0ead019603d860f0e86197c07e86c9268e0344064804b0d3a15d404280651aea375c6ed8dd51b16044c0718061057e1d5a032c07b0c2a000c61480fd0096032403285d50491019603d80fd0c1e001430a8003185201cc2788065194501ce7fa84170baa3f72032c61518fe154c33b8cf6807b01cc6ba80e11b4d000e03d80c901a2019406c80030d5a1afc020803d00e7037406d8eec80830104222844d1fdd01067f584471ff100f63a180d9000604fc03d86bf00ca017430780c901a215d401e80f71e223d247c590891f9a072c1c58ae30f6207fa01ec74301b2000c09f80650aea0344064807b0baa1ab435f803d0082001434e80f90156044c7888f8b039607240398fb11f9a3aec1c2833300ed04fe03f80850102392476c8e97226206cc8d840f983aa03e415f8f8e8227034432f81cd03a6075c7628e93167e39b207cc05d10a207543d88eed03fe3dcc1c2816f02ca01dc7388ea1063a39ca07bc57501a2032403d85d500ca036400186ad0d7e00f4025860f0c2a03dc9a4890b13a2012474b834d01f103de020805d1e8a3b8c7918f4d010a073415a92350d5638d43d8819503fe3a5c17192231c4100f602e8fd71fb23e047828fdd010a111407081cd056a48d435587b1032a07fc74b838b1c863f0c7d0803d0f42075479e400381b2019402e807b0baa0324068865f0e861a742ba939b022603dc56486c90cf203140018fd71f023cf4782808504c60ac40e683a12126390c14390dc800719e45648041000604247c48fe91e1e098c1588085039a38d2084d483082e47d2001cf4500063d1a07bc0d900ca01ec2ea860f000a15d435787e1268e03dc20c8f451e8e000c79e40f78d3a034403d85d500ca036435780050fc2476440681090aea032408981cd01ed044e7ec8feb00063fc2084c45f1e1a3c147738f15049e3c3a07bc0c901b201ec35780f701a201948ec880d000a1f844cb805d0baa1a742ba88511042042422f84791e1d0426032805d0aea03648ec80050fc2265c064807b0d5e03dc35580d1101a21443d881ff06ca0b5c882849281ef23145648ff081b3001432f8743196a437c061c0cd017600a49ec406580f61754307804b01920344002865f0e8635d46eb8dc9039a01942198cb521be375435787e123b24d1c06680bb1bb636646968d8b00520c2415d804500c20a1c3f5406581a2012c6ba80c91bae073403d860f000a1a742ba8dd301ee021403286bf0d5e1f848ec93471baa376c6cc8d2d1b16036415d80c280cb032402580f71ba601ec6eb80d11aea197c3a1869d0aea369c07080fd1baa1b2406284771b16208403082b100c903f632f8e6481f338e47d689531dea3ec47b08f731f4211140e692fa80f7001432f84f700f61b7c2ec93f120b608dc59f896480f7) (ReplayFast.packedGroup 6 0x3c447b8f9b02c5051e3fa906f0f52045c0d040eb82c60b8c1b2807f01060a4c3ee87ad249a03c44ce814706ae03ac3ed87f9016903ae03f892d126a000c00b80eb125d051e171899d06ae0134014869d0616089c03f90dd1c5903c60b18365009a2674113802900fa020403f80830e0e03c434e82eb02fa0c2c3ed87f9071e0da41a78ecd068a0d0c0d48e6c81e3058c1b2899d044e01fc04180f115720b8c14987dd0f5a13ec4e640f1933a1c1c0b1836500fe020c1a792bb1b06263c07886550b4650942e240f180fe020c48382e305261f643ed87c70ff209949f6838e81d7263c2d181ba809b03c4075899d010202140268147137a054463581730f4e20e428584eb136505ce4ce80f1028e01340148949010201fc1b280eb137a14b49584151937a14b4014894906ca0204042807f02e648ea0a3c18d028e0134118852d010201fc1b2815102e7210c3d781a7022e41bc4ce41518102021491d899d0e7e320429d8976828f01340758081010a020c0a3886f108205440b9818d0a5a48ec28581b706ca35944c441b7933a00a44a084eb12850636075897c82e703ac4be80030cc603ac026899d0e7e051c437884102a2217c0148081010a14b491d85090da24af44a089ad06ca192c4444151810202144e0923b0a1626a427489b8828f26740428083046e264c316863113ae0ef44c7404d81e2089c042808311d6054441f8867009a23bc316923f11e2000c476404d82a220fc4338841028e01320a8c99d01d6089c4738081010a48ec28588e109d62392026c22711ae197401488d901d622ec741827d0cce0132078c0eb044e00a4040808501e2236447389c9036e20fc46b8867028f03ac4ce8227046e0d3c47688cf247e23ba078c0eb133a089c0148081010a03c41b28945139220fc4338147129e494c3048369280a05cc48f4147805248fc11b894a81e314c4075899d00520204042807f01e2251495989c881e314c4075899d044e02040428083249a07dc3d387ad10721fec4e480f1046e0d3c4df88cf1aca2702078c151072103ae118814701e226740b1924d0f4e4034075865d133209f439e860b0152263c37b927b24a6144c1b4936d0c8503ae0a38163249a1ebc298836501e206340758988831b1ba46c64163844e23720a3c0f10cba26744c1873f293d03c6113823102c603c44ce84fb130503c607889930c96051a0b1c2311326058c4c18ffd1331058e4ce81630e7a26620b1c22701e2058c0c6814791ba02140418365249a1eac3d78867028d063611380f1133a192432688dd12f626644c4924d0c2a06320b1c99d044e01f404280830472193446e89991312493430a87ab02c6219c318898e8473127c4ce8705010a020c11c862f0b421b9211cc22710e21ebc92688dc846300a449f4227a0e62672100c53903124a4411a874504f224441038be922d24c420dbc36d02e7020404289c921f240420a8c36d1251051e31786cf0e4d04fe0b98066827719ac23840f18a62237202dc44f0a21011e02d8ca3069e5014460805b1946011c383822f280a0d3c09d4047827e016c651940500aa1c1c1a7804700520c2c11e9177106a46a40789059044e0d0c783815106d241cc58384fb08d2049c38f8729001e017c160941116bd04fe02d8ca3280a1c1c1a782330277233442e405b85e643f444e87fd0276011c09f8b29156a290c88881f7191e13dc1a680032946016c650413b85e608dc87e813b11262154720888b221e09cc75a8cd72382336a09fd0fd027e22743fe8893008e0bcc75a8b41158e29541188cd6827f43f4023813b027e051c0a08e2b0b8504fe09d8c97027e1954594413f808e2ca455a90fd113a1ff44499111027e1e945214147913a1ff444987d716962b3c67782e306c6491c32a83128277325c87e889310aa04ec8e08c9e8277130487e8891201a1c4413e92530cba0da43f4813b201e150c2a98667046a17746428355191d011e0148bd680770054083804700762c940a38543125621620a3c01505f200ec57386f50e26224480689a515f500ee083804700760be42e0814720c650ec8d58e2304fa1974929927b1e7e190a0a3c6e30932126c41b4047824e011c635942f170e1c5c449811990aa20ac25686d90b8d011e00a8119008e2c3a08cc11907b21e5c36c90fd112621542e341198076041c17c8015015f1ae458f4047820e00ec17c86b8802b00548358046802b011c00a8e2b020d005602384ed050e011c37786550b820a5c9fc8c4d224e005438990191126168442a80af0b920f4c17985690e220cec0bb80ad0c4211fc9b981470401005632a9127050e00540038147036e0d6a023c24b0492046411c8363008e288c77d8a1c808f092c11c836317a6092c124823906c643f40938119179e011c5f087e884970be414385c1284620d496b4249850e1704124824b0696509c6a8424b849219546bb85a119e208e41b18bd3179a4e8c5e8424985f208e41b18bd3020e0be45e693a30aaa2f4211cc6ef024e19549a54119832a0d9c32a9403024e41ac1b38655020e500c89390fd0a62049c32a8893113a21543fe85c50b4204641188bfb0fe63022118c13f2221046609381190fe62b5a05fc65b0cc61a92045c08b011a02fc0608760842f29245ee81f71929081ea39803884033f9c80084171bd101c630b807083ff))))) (q (q (q (ReplayFast.packedGroup 6 0x19c894897e802b00540ea40b3802a468a00cc0150031027600a90b280e3005404e4069802a355a02dc0151d0d016600a93ae809700543bf4041802a1e12018c34d2842010446f802d0082088c72080590e1617ac37289311bea043c018802d008203141118e410e1617ac3728df51262016402590d300b60da4038831b022e01a4610823705e611b2034cc1b00d2072c63186f906f901c6016875512ea1882034cc1b0de62cd461787c5188d016e3858041005a088c72085eb12621c2c18d814f06ba0bcc0f540598082012c0168059046e187411782350bd63904441405986360104720816100aa088c0d290888083057c1798029005a012c03481a70e16390489685db00b600c418d8e2b0266048c0ad815900b2084c020823300061cec4a3830b03723dd46d18f731ee243742218597243d01060168621189a414402084a90e5d01a618d804b026e13f202dc04b005a0c6c11b861d02ba44b2025c4f30e0e012c18d805500b60d0c720822f068e042c0f48001046e00b40188a9f02b613ec17988c10c3622542b4851703d636e493d88bf133d016e27d8707009639041178979005a23342f58031063601544988883050e15a428b82f31b72391469d829f1c79012e383802900960c2c6c193470ebd012e018804b184200b454f8029063a0c6c02a8835047a45dc10d80011182186c61381b90bb63d6c36582b70f7a4354137827523822154440813a809739040a5802925760c2c01881b9005a1c1c018823b0466173449884fb0ad2145c7bc4041806200a419286490cbe19646108041280630a2020c031097e09ec14683c309d21c2c1e7402d805a39641a6804100b6088c02582f3063638ac4a38055024617fc720801d042601a444189bb255613f48bb8661117e0602016c041005a016e1a6875e805b0d344bc804b04b2088c02082f30636251c02a812302ba05ac720801d0d6e051c109806911060f24016814f1e4a22a45708697032d012e020834d00b50106452834d06361c2c383870d0dbe0d340188a9f005205b409b815d02d63acc27e8341058e010418582a7046e240403840418e161c1c38680310052000c3a183cf255a05942c883ac80630d34020818d00622bc4281910f00aa04dc720804b09fa230423f404b82be3ad4111801d07f50106887818d00622bc42818591008246cc0d0404185e613ec02a8123031a00c4578815d0096140c73281a90166174c4618040816718840d0404b95e2063401885031cca02cc05b847d0352084c896804b0446064c1b080bf010906a6578818d0062187c0d041a78c3a000c30f41a19f523e147d9418d8e8e0632020c041090106360d0870b069a06340d388cd0681069e0d087070e160d3405180470e1a1b84018833d103a2bc41c0837f069a41a401885cb0d32115433d920b1a09063601b818c83430d341a38e41078a088c1cc4031806239041df8399077e063601980231c820d348348df907d100c60d083cb07920f1c0128035006200dc014834d05e6480c44182130e0e4b74991840d28b202ec862831b0b4e063430e823712ea174c23687cd0ef906861a681a0834b0fec2d7823c8343232c0d091bb23fe07d4720831b0a2a015437184df1c32088c1a341a192f2169c0d281a10352069c30e41a99196360c20584d9099a09020d2c5a7034a186c0d3c40b081203040a541a58b4e06862fb844f2259063638385f30c3d00762dc801c82fb51fc6514173976202c20b2c40d28b24c8c1e880cd017618d20b1c4bb0972372a0a8c1b506b5051e1118055126103c615e8c0281d735a4a008b00811f091c1ab808e812300540e480ff24921dfc3c887930ee61ed404882db03f5021615088348107059474f408188a20024344407f86c60c0a03ec39710c2219443488b925b501762a7867d0f11013629881f30aa215f2013c06100ba09a200ac04d252a03c403e8151004e0204448900d0fae1ea4118807f010600540a3823112364934469401581d601346198085000e13b41ad83692102311400a8b3b123501f60b180270fae01f20b1c0270fae08c403f808302fa24520a8c4f7010101f6118807f010624748418ab8804f03ac13e8c2b010208d4929807d045e054418d81630a7e30b43a28c8105aa009c10a4163810208bc075927b24a60da4448900d02c6064402684ed210225f42a9897a82c7054418d80eb04fa30ac11a927b24a6197403e8df3042a064c16a802713a50546075807d027a09cc0924085809a1c44024408192ee22448068163010a020441d923b12fa03ac026807d045e08d4377827d24a60d841b4831f02a226620b1c9150fae08c403f8083028f0d8c14982e311f903ae4c9814701d601320a3c993009a051c93e886a828f051c0b1898f133226240268231070a01dc385808500fe020c2d7860f1b8a05cc3b18f6b1ca20a7c9284173809a08c41c2807700fa07749f74163810a020c31841518e6a36443339481131d051e0268085010635ac87e40f1a1fa0132075d0fd249e48fa026c23102c601344ce836501d623d41ab80f1121e13ec48d924d03ee1eb43fd926112062472078c04d01d626740b180f103ee13ec48d40f182c60d944ce808100fe051c7cd40eb82c603ac07881f7120a13ec4ce40f181d6058c1b2899d010201fc078924d034a241429984f511fd03c63d687fb01d6) (ReplayFast.packedGroup 6 0xdb418e80770e22176c041808905ae006432c8743201e199c30e86c48033022418e810706da107c03b86f515720b044ea8a690e26403c45882470cba0d9444c88910cfa496c432900d0fce09f40e6801919ba0c9c197879300bd022618e810706da107c37a808914d21c4c1b2840e81130c74041836d020e01dc37a8713113a1ff41c780f718a1020e08386f50e2622743fe80830f7e2902041c6f50e2622743fe88910fce2264432836d201e19f445889c514c20d947cd838f03e200643c98ad5048e337419386db00bf0c5c10f85e2807f03d410c4009807e13ec018802900be00fc0418bc30112024461084f3143214c45b386fb007e306c2a58009064a0ef40e28c270be22f22004cc1b0a961ba45b386fb007e1c0c0048093184e19448ab86670cd62f241c4947e81271ba4004803f0e7a184c0398bc90c9a043a048c009007e020c30885af0ef6017c49d8091046e08cc0d24091807e020c0048e530c221c0c19b8df0811341cc01f405f80be0e1401f8089046e41cc1924089810600fc1ab8017184e017c1b2836316e61bec1b6838518420c6c09789f5038a436451b405f96e60db40448083007e101c1ab8a9f024e005c61382f100be407c0d983748113020c01f80890122309c0068073184219345bf40918ca2194c610823715c902263918385010600fc381836d0df602240488def163a18440dc80950265024601f800d00e62c5a044c083046e00fc3818c210ca20e346134083984600c45b985db007e023c54f4009807e0024613800d0cb2308404180df153e02245b98c2501a2308a044ca9f0012309c01f80df0106198432c864915ca2c6403e8b1a810700fc00483bd184d0026014803106762a7c34e80890012186c0418af1054e3aca041c357007d002601f800906ae16ec720801c8013024401f87030112020c014803106762a7c34e86e501262f245bf82f106da1c7418d82a70f860ebca2887f100123ba2049c03f0e0600a4396865d06ae00c419d831b291e2e5479c835b189a0154066868f099e3e7436b4091807e1c0c0a14089810600a4018833b153e1a743968729007e196c9528bc916fe2c6c02986671bba0402041c02900622a7c34e872d0e52192401f866b0106308495281b918ce02245e38b7d070e2c62044c729026d020e0418b511101020e54f866b005219245ad8bba80cb026404d9253107a30ea01fcc290dde0224041803f0e4a1c8c01480310122062c049865b009208ec1198c2703721c4c03280ad06c62f0404e8bc6815b00fc3918089012601246138c29005202440dc80650dde1c4c01882330476020c32d818b0e4a2c4c58c809d828204ac60d4093806202240418c29184202b401d8659167d0246018802901121ae40414089807e30a40148031064a041c0a440839852018e014803100ed00fe0188c29098e30a4031803f006202b201fc06318521964018803e80e31a840cd406f88e205141d2406380522eec6148a9f046e00c40318c270006012487e889d0ffa01c4037911106da2dec0fb8a0c802b08dc0188029073e0052037d24700e1018e54f90fd00c60a5444e4063846e00c4377836d01922b9202ec86b116e4424138403f9842042c01d402d85c606c405a401580060034024802d0cbe170434e80770dde16c4300890b080200fc03187131126226444e87d70f921ff404182e306c6491c888836d06e2017450981f9002a09aa02ec36d000607dc5c34015a22a0da45068a13142a0d6c037805d04da005414987710125020e01686ef0e2622743fe8891201a22643e48071009a000488a8f4b04ce0c640ba82d705de01bc20a80831cd23b947a9838b11d217ec0b78e270892130c048404d8e2622743fe889b109e01dc3118089033e2bbc57989f1009a017412280c081130db41238b0716aa0cac501407195ca27d43df8b1480c700fc01680770c0208ec11985b10cbe3904044866726d618fc73d8e23041604441408125060e16b408a403f951e2eec01680770c0216c432f84011216000c0318c0916da0fc41f9803e80c72f5c0168b6900ba00fe0168077121618042d8865f08024e24123864106324454734808305ae05d40bb80ff162200fc33f8070807f00b45b486ef0c0216c432f840117ae43c49c482470f12403c448831901a644547a58d931cd207641b987e70db616a42d58063089200fc06e832d01fe0272060c53103ee4e0c2bf91111d0a195c072890d0081022687d8a808087471c88990f0805750543df401b801a014c5c7400d81be00ac00680432192118400d404381be00ac0068453003500ae006808909a2125200dc00d00561854286873d0006197c2408647126d003601480df0c2a1cf4279800d0cbe08dc044801b167203ec1618d7125f20d6a00dc4f90c2a1cf4279808902ca003481b82371ae216c43998601214a419482d815706ae065a006c6150cbe1cf436684650d8a1154333800312ae13cc08d8089008641bc34984070e5e0d5c08b86df0dda049c00d822b0bb200343999459129a0f4c7598383080603bc54f80c5096a20a4806883301820fd42469435099103067418a92817b02f40608570828f22e43ae8b5a82771cfc09bc35707ad04ce2d7846f0c09043e436884a82172cfc08340ef80061a7454280ef151103ee07d86c4818b000c635869d01de2af205fc27d1142)) (q (ReplayFast.packedGroup 6 0x43f444c87c9046608ec720823700521c44004830b0c3e0694082807300ea019c173947480eb050457f407382822fda033c2e7090e1632026c89b109e035c2a3902b13c9012e87e8891201a032453789a51cba154c53e81a514e900ee87e88910fce4034026911505de0b7401d8ae901ae2bba01dc9a506da3a0c82f844d0aa6155c19383170095006600c803b09ee002400c90fd113a1ff4449882b00ce041c014807700e6090c0414073955a2e0c05a80ae80cf006401d84f7001200640148bcd07b200ec03386ef020e1c4c449882b041a266c5e7848d0962045c9ef406780120064014801700ce2f34937824280cf006427b803a803300a45ea8029171201d4039836d0dea1c4c44e87fd1122403400c8077071e019c80880838316005a03ac07306c62c9a039c02900ee1ae400cc0191711019e4848659167e0b2c56a4005802e01cc119865b000a01d439585b10ef61804a4985071006175c8e4852306a2079c0b8835900ce161c11640758c02524c0198035098a416a039c0170cb6524c0398fd11bf200cc262407380121cac2d8865b0ef61804002929d235a17fc28e86e50e120eac2c58d3880c346b41d5405f8a060022021c27d0cba0d6c79c83af05aa180a013c1471d05005e00b907300e6018400b80271916017c03b804917fa2e941b68659167e33943f48ccb008633bc73c8683244e16dc3849391050616748e54043802e009c645807300be01d40248061174a2ff40218acc80eb01d4645807300be01dc35c801680eb0184013801700922d22030c027191601cc02f80770cb2005c59f803a804f322c013807300be01da013cc8b00be009c54386f500e62a540308075046e020a013cc8b00c201d42d8949300be01cc0138b6b0dea1c5c44c87c9046e02441858b01047608cc1358265033a194c036823f048e199c7448bff12ea11945fa80090baa069481f8626804f0184645807500be43f444988990fae1d74013823701862bb2013c06105e2322c87e889d0ffa22643e48027112240343778017032a0db474189a5174e0e4c33986750e46073474485790125018603a805f00e6322c6018237169e0d8c030407580be01cc645801700ea300c55c8ba90dea1c4c44e87fd016a1ae45a7407580be01cc03a8089012101d602f808f012a322c32880170dde01d422e409580e62f445c28c8b00761bbc328845d0cea1c4c44e87fd1122403474484410aea005c0ca836d134a51c41c981cd1232024e07180b2811f017c0398c8b17fa2e9438b889d0ffa0224a0e8ba68113005c35c80738b6a005a02fc2f3002d0176333867102f9011e14880891c3d005e02e8c8b06ae101c01480310012017c0238cb1179a292c03986e9002e13ec65b841d18d501ce55f8b91011e32ca023caaf147a00240498357080e00a402f8533008e01cc04a853307b23e6c08c87f480e700c45c2404780622e14299800901260d5c203802900be011c039809589e6124442d88cf180101ce299800903ee0bb419084f3001213ec6648ce919d6058c0398ce68127101c014805f14ae2ff4098809303ee13ec672409380522ff40188ba51f361fd44159071259613cc665409181d603c202fc23700be01746448c8b00522f4401480eb00be0c2c0188aaf0122305489d8c8481230024308813b08fe04d47c9405f80ba0034645405d80ba00c4083405d80c6017c3778031005201745d28b6b046e0324576405d80521bbc00c823700ba2a54041c0c914ed01760148019046e03ac37780470e2622743fe8ba700ba2c0202fc0310052017c00c8ba480bf00a40188047046e018400180d900be2a544f38acb1d3a2a1a02fc23721fa22743fe805f14222dac5768edd1745017e11b80470106017c171836d13fa365c5a3405fa1fa22743fe823700be2882044d0fd11221f9c44c88650dde105c20984890bca178c3988328810743f444e87fd222a2e9c4b1406198060af46208ba880bf017458087bf168d017605a8bd0808f011c041805f06ca00a45fe404780be0d9402e804700523012023c05f06ca020c0838061119e23440238c0080c30d34083405f80ba020c52b8a5f020e017c1bc8a2080bf0d8c4fe805d14be020c52b810721fa2244806872300be011c52d405f8dde047202ec0610e06017402f838d14b9017e02e80291442018402f80890e4602441a781c514220ce452d40918106017452b802914420224467887b14b50176018802901060d945fe806100be07145b58c010df60244601866b00ba215c8e04091877a0186030802914b20d945ff40618052022404187250e4601845108a5700fe27f40488a1100fa0db452d913b01f22972048c08300c2295c06f834f0e0e132c52e406180520224041872306ca01845fe809101be0d3c38384cb180502465b5807d1802494c07c83691a62300a044ca9506ca279a041c23700bf017c030c36706ca00a4580405f93fa0d8c0148a20808f43f444988552382011c52b836506f22ff2023c72321fa2244806889310d2188c11b823325b61a949f7804680b32ec40b98c5680330c740838bd500320db418e810700ee1bd4389900f1162224444e86670fce1ff402c838f18a20d949af8a6680b301644f581c705c628040548a6680b30ad4226836d0c460d947cd81cd01c2010434090f71565010643c88450082016403083268033) (q (ReplayFast.packedGroup 6 0x1e2a055c145222101be1b386eb0146490c0754059823213dc083404b8026494a023c0d703ee0302021c029028900fe38e8ef4802700fc715804b007e010c11b80150106004c03780290cc2390402c8155008e0d841e9801702f626ac42980e3283203ba025c4ed007d010e01f8e2b005203e201fc06f024e004c1b480291c820d8411b8235045e05ec00a803f008e061400b80390096010c041942d079a050c4e180ee80970bcc01fc01300de0da4014866100b200fc69d910e807f08dc4d780291c82012c07580e30da6037a009c27d0fc201bc014827d06b20b34136803f0cc200c41c183af046e07b44a680150292005c06e829f002606fc09e872b015503760418107027603720a4c81501561cac2908f510a3d04ee2a380eb01ea0f5406f40dd8b4a193408080dd00f30d9410e406f80de01e409d8661167e3af473e80030266052462b889f06c2402c2f6861c829301bc03c8661167e1d0c3458003002a09b413e80830cf643a42ad413b8cc22cfc3a1868b0cf61b3203cc06f0cc239f400180151d7a2cfc014888504fa04cc03c40e981d63a0c07a4079810604ec06f807901d502ae04180150d92199c099855a80df01bc1c08305005202c2037c6611cfa2cfc3458003005202ac1c1403f8052077c03792f900de198401f8003167e39f4055c34d221e06d48ac403f83be01bc01482f3007d01be0a5802900de077c330834d07063b0c0d580aa80df05240a581df0052198410c80e902d20aac1ac806e829705240ef80290cc243cc10c80e905560d640188ec282931d0c2c9860a809b154c0268ee0802b005464e404b802a012a020c0150081017600a805c8037005400d4147802a07f20a2c015042d050e00a8ca2828300544d8413b802a19ba09bc015061d04d600a85fc826700541744131802a22ca092c0150c6500be00a802e823f00543ef411d802a1a3208dc0150fa1046600a8816822b00544004111802a0e8a087c0152035042e00a9334820f00549424105802a181a080c015181903fe00a8c1681ef005463a40f5802a2e3a078c015165d03be00a8c7e81d700545ee40e5802a32a2071c0151929037e00a8a4881bb005453240d9802a29b206bc0151411034e00a8b7081a300545cc40c9802a2b62062c01516c9030e00a8b568183005458640b3802a2eba057c01515ed02b600a8bb88153005451640a3802a2aea04ec0151689026e00a8a7e8133005454e4095802a2a2a049c015142d024600a8ac4811f005466340899072403414c9074810700546534077802a2d943358b6280eb32f400b40738932005a037c31b069a3b0a00cc0cd003101b693a801680cf1c2c05f40638a3a005a030c815002d01361b48e552571012e1868497100209f493d822f046a0c7a023c53903124a4493a887f1a8e09dc100855f042232fc61d40418c922cfc186403b9f4e3e8c2808ece802b00c400a40198502068a00ac01900c616c472087110076005406c823b046637d42768cf2802b006401d801500c608ec11980290e22002430f804d0082012c023823715f5011e377871311321f2411b830b151e0b9c023404b80120064014806300760054388861f0082012c37780c88097002400c802900c600ec00a87110c3e010411d8233009a17547648237009629c453789df1d3a13dc53c404b846e0c2c17880470f96227487e4041847608cc02685db046e0c2c2ea8ec90c461bbc55c87131132224444e87c9201a1f9c3fe8bdb008e0b7417182ef15ea281c1b689a51d063e6c2268681039a0102023c5d504d601b431384f708fd005601d801900c61c4400a86010cb600a427b874913b100ee023803b0032018c38880610096019c30f404b8476196c732804a80cf006403180610cb6399400c8063047608cc02685d5007606bc00440618032011c01d82330476018c388800908fe012c2ea861f035e013632d812b0209012e00480610c0100ee00c823b00c608dc014831921fa224c44c87d70eba00ec00b804b008e2a3c57d8bdb00de0ddc7e94047801200a400c8237009643f444c87c900c61c4402480d90006005486e8f171216028c5b48a8f15f63f4c5eb8bd31af6091c88a804704cd012e00c82330476018c01d801721fa22743fe8891201a1c4411b804b009a01240018073016a019c3df8b2480e72b9c5078edd170d0136025803b002e43f444e87fd1122403444c875d11261f5c00c823700c608ec11986ef00ea01dc026857700ce2b9c0618b8c80cf269405a8543075227da026c723174e1e7a025d0fd113a1ff400c823700c61bbc0258ab9019229ca025c0190e2201240018a8113c61efc558403ba1fa006411b8e4100c608ec11986ef0cb616c438880670076012c55c804900060134558403b80ce006411b80630dde01cc01d807798e6032458f403b80e6019c87e889d0ffa006411b80630dde1c44014865b0b62170434e804901b2000c01d80b5170501ce03390fd112220cc44c87c9112620ac00c82371c82018c11d82330dde1c44014865b0b62170408f80d707a61764039869d009203640018c8f170e00b401d407389fe0024185861f034a074403a826b00e613f203ac2e305e22cb2039c3d300da104c3ce8e651246189a033c4ff21fa224c415801900c6196c2d88029179a3a9408f80d707a62f4c54780030032018c32d85b10bb2) (ReplayFast.packedGroup 6 0x2bc01e80c0808300c409b8041010619dc03e80708083020c02c89af023e00de4398109111100ce2768005000605a2013c03320b208946159448804b30aca2483608047001c32d801f8b6a019401c80230132010400880f70dd614ac0328019004603fc32988891072007c00385bd028608ec026823302562f3a011c01900ca04d400c82f3004602b4009811d0082004407b852b0dd61ddc03240238032004c08e8041002203dc29580a6803f010400880f70a561bac0098103194a01b400f88730eba020c00c802301fe19ac08e86a28047010400880f70a560064179808300da007c375872700ca008c335842480471ff405680b51571007e0098103194a01b4041801905e6010400880f70a56001c0328363047603fc06980990466415c335807d022605ec0a18b3313862f3a00cc049000d004629f8e41000e08ec7648e2b027a0f7c11980290a91001e01b8041002200642da8065002a19543748013003e03dc2478007023a00e480a826d06b60d841b4817b203e2e842a38100800f00dc020801f01ee123c00880190b6a004c03280150caa1ba4003835b06c20da40bd802306c6490c5d085470191008e08085471192156200fc02702720c6c0288025003e008c29f8175186100de0098011020619643968027004a007c01180190b6a019400a86550dd20144618811d03de00dc01cc36301d500de39387fd072a03aa013c0130022040c72080370082009c11e40378026004408185b50cb2047400c8065002a1954374883506b60da4a0d80ea804f00cc01b85bf007100660938013020600640c38026802300a4039801309ee14f40ed830b023a004409986211f0d00e601c82830bba191422d8cb880e7005400983e080db004c07d811e80cb004c078405799721d82013c11900e6015c29f8119004e19b4094913c8083046472080d50e5e010403680750cda009c03280f906ba0d8401c82cd0535019606a80270cda005c2c7806480eb004c82b406d994a2cfc00980cb02aa03cc20d815f08ae116c1ae92af0106043c989836925a218a40a1404181aa004c081806d0082057c079816308c21992036d39106c1010606a80130206009c336804100cb094c09080388083035402080f303c24622020c0130206010406a80270cda01941288e0d00722ec41b0807501f218f49cf83ba80cb033c0ef835c8083080c1074027820e05640b140138026179c2da853d1c8201040c1818500da0d6401380830cba02341bf806510ee25c40e180679ab2019c007408d8cba390497c90cb0149009e2da8237002a00c4046864d0cd603d407580270145023600985e701c901b600985e70b6a018e11b801524a60d6c041810504da169405e88691102056c07280630d4501ae03180e88083004c27b8013041a01b400985b50a7a06fc0de8117011a4abc0098237008201ac2f3801500ca0d84041826d0b4a02f4435882d033203da05ec0630c55023611b813280db004c10280130a7a0bec0df406b8026390429e835d046a1d141b0820704ee041c0b1801702ae07b41088cbf1c05004e0a981190026054c06a8119025a039c59e814b00d603cc0b180bd029d01ae036836902a6046406a812d01ce2cf48508237002a05940988083083602347a08e570c5232bc0a1815708b201ac03a86e10dc6081c9e6860c80db054c036412d82a6035408c87490e5e0d7411b801502ca04c40a980d502320da40b38279054606fc0e08ec303be05c407981632312041c07c812c82e3020c20d862902861c2c86993f5086201d4096c12d2089059e08c836082cb054c08c927a82a7054c00980e502a6059407180830cd608dc00a854706c209b493285f482cb49ec0a9c17b0052006407180eb02a60bcc07a415386da50e4a168152829f041c07c8235040d01ae06a80e7167a052c0b1806b002d052e043814b002d004e009835c814b02946f9414b8296053c4b0415b81ca03ac17880a282a703bc0a6c4ed01ed03ee324810f046e2e72079c11901aa059205bc31b046e02dc00a826d04fa1f8c04140b798560d84086944880c719ac072402b82e23eea00cc52901c5001607985b1010e4e7ca498019017200140ac802917620d7409d803905063ce2002c019016e16c4043939f000a04ec01492ae800b524c8e48283007200a4002800d0286018c2d88087273e00344ba8667046e1bdc01583ed00e2091c2f2886511723a0c0754071801a02bc00d80d2805717540f2401980e2524c015801903ae056c06740718d0a057c4ba402b8b62524c01580fb02b601c207dc08706c208941408039019e056499e8160805716c4043939f292600aa031c00d014500ae09d803500664abc35b8152800b16c4043939f001a012432f85b1000608dc01480a3000a1cac39980fb0cce018c06180d7018200ac0574063801a006c07540058cbe16c427680870dca17643978005063205340b384d300c50536043813b02990026209800882e31054004416f882e00220b4c4ff0a81005e28f801682cb148400b41638a46005a0b0c525002d057e215801682b7063c00b4159885a005a0abc427002d05562af8016829f159400b414b8ace005a0a4c55d002d04ee0c880168233062400b4107894a005a07cc4a7002d035629c8016810f127c00b401d8b760072032c08700c9011606a8044803302e400c40dd8442)))) (q (q (ReplayFast.packedGroup 5 0x4bc10680b901424882002c01701d6008400c813700b200144d780a3248603c2002c0f70032028c01080eb000604dc375800500b221b43fa80aa800b000c0618019000a035c04e854b0052030402383d5131a28d4057402180420454092804901ee008408a81250006038c018802901ea03ac0a2896f000a03ba010c029002d007e01180130205006e0158dba802f08dc00b801501061694326801300b2006c03c80ea8037004c06f40178096003e0098017003649ec00f810d00aa003a00fc017003e21dc13e801b2536494c32e808b06360cd44c2876121a6222a00fc0170036007c010831a801f49ec13e929b1e0e19740458d59027e003c07688c6804349ec13e929b0cba022c086804f00cd007e00b801b24f609f494d865d0116004c00f8021006a04ec04f80bb00ad007e9298335017e01446ac401b80c62ec4009801704fa197462b801704fa25ca00bc0170026006a00bc01701ca08dc00a80830b4a0414374801300b221cc4448867201a1e2c136801300b20d6c06e83690df6024c06983ff0129006e06f836501d5005e11b80170222166c30c83ee802f0394720801311160d3497480b7020d001601480050046040c00f872d002e05340328039000e007c32f852b0dd6008c04180fb10da22d4018806a802f021c0a48119002d0016014801b028600147208059026e04741858025004e031407f807f002a16c456984ed011e1bac07f80c5023a02b409a922a804f001400d802d0dd60494013402d800a047409b801b028613b40488bcd0dfe44ec1a480d0804f04740a18059026e21cc3ae92d2804b050c041810b0222166c68f80368037006c2d78e2f1c82270c6fc401b800a01642768015135e00bc0128083004e04dc439801b0eba0a2404d80771a420302013c02513861c2472080270dca16ec35b90fe804f128c0138086804b001401784ed135e270c38485b71c5e1b94043802504da523c14183531c82016409b811d005a0304915806c805b016409b901480372ae4062924301fd001601e80050e1217fc2db8e790dca00c411481ce800b00f4020800500660bf2002c071007a010400285b1009a39042768ad30286028c02c801b008604045e680d3252e151c24780891091006e039802d003603440598667091e151c0fb817f12e901ce049802d015101c601e80410b6200140268e4101ae030c2a3802901820f5456980ae808313b4020406d873202ba020c041028501360a184ed0006010608a8015135e016402092cf10e50106078836701bd00f60418e41007a096c00a8029026e0164a084027a0ae009c21b9448807b00a42768143010600c405180410c9e) (ReplayFast.packedGroup 4 0x434c007861b00be0a1c34e860b0d5a259c063936900160d640bc80111d4e36c47798e811ee10046001871d000200140048d4f00f6025c19189a6801300040048ea91ee650d4446400b80061c740b0800b007600240028fad1f6238e40228ed0801f00a4018817302a100160028d6e800f12f40e94005800605bc0048ef7010200fa001c007046e001c009800301c60014276800f0a9603ba007c00f002203ac0028e2b06da03d2008c0070026000c008800509da38ac1048737117a22ec3fe884f0086001c00980030022003c09b8059072215f4080401381e20494007830b023a004409b8059000a001c71584ed01d603bc05180f501ca2e5c451836d00a648ac2a1855301063474030865b06b20172008c0110009001e003800f002e003c00980eb001e045409b8059002a1ba492180a28027003c00980c106da02bc71580048027004c00780eb022a016400a86e9035a003c00284f7028d004e08a800f002a1ba400280c101ae1b4c27b80c2801f41ac002c029002e0084002801300b2003c04780d9018a03fc1b286eb15720504903400f81ee001400980590dd60064054811b001e04dc3bb80d68033004c002802100320164007806f01810066002800f023a004c02c802106ca1bac915803101e9004e17980130046007c003823b080a)) (q (ReplayFast.packedGroup 3 0x14381840d0e2a516405d90c5016207fa002d20303c60b249a180cb1d5639da000c003005200c438e871906360154279812300020b2439d80cd044a3ce2000c0030e3a0c6c0b684fb006200a438c800700be00044a692ae8003000c38e831b0e32001c0b6805f001605ac83980310052057419d800112d20044002801306b6535c77f80091a9e01ec6d98daf0986038422480688027000c27d802900620ebc5d88480802300a40188ea71b623bcc7d38fa10392130c06d844900b601a47b881731f2d002e001871d063605ac0b6812309e600c4014815d0e32001c19d80010e36390437290410a2a00742e684e320ce) (q (ReplayFast.packedGroup 1 0x13ec0018357063601540008029006211fc4af873d001a0ef479c800f291e021407e83ea800b000c1ab800309e6000c18d8055000200a4018833b1c82) (ReplayFast.packedGroup 0 0x6001c1ab831b02da000c1ab80050002006c7d940078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34298 : (runProg 6 (evenMask 217) (s34298,get4 s34298 0) p34298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h38 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3627,(R Z7846 u52 52),(R u1 Z3 1)⟩,⟨(R u76 Z785 76),Z4931,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1802,Z5628,Z1802,Z1802⟩,⟨Z2659,Z6894,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1064 93),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5725 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2848,Z7149,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),(R Z4154 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,Z5239,Z1217,Z1217⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨(R u57 Z3034 57),Z7456,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4526 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),(R Z5452 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2481 108),Z6806,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3386,Z7705,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z4983,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1893 u38 38),(R (R (R Z5657 u38 38) u100 100) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6964,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R Z296 u102 102),Z3868,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u82 Z1109 82),(R (R Z5128 u84 84) u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u121 Z2123 121),(R (R Z5744 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7241,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4322 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1355,(R (R Z5259 u38 38) u102 102),Z1355,Z1355⟩,⟨(R Z2345 u125 125),Z6609,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u62 Z3191 62),(R Z7578 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z673,Z4558,Z673,Z673⟩,⟨Z1642,Z5479,Z1642,Z1642⟩,⟨Z2507,Z6828,Z2507,Z2507⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z919,(R (R Z5006 u38 38) u102 102),Z919,Z919⟩,⟨(R u7 Z1987 7),(R Z5680 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2767 u125 125),Z7002,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3903 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5152 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z5777,Z2189,Z2189⟩,⟨Z2924,(R Z7285 u52 52),Z2924,Z2924⟩⟩,⟨⟨Z512,Z4431,Z512,Z512⟩,⟨(R Z1388 u89 89),Z5280,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2396 u102 102),Z6740,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3303 126),Z7609,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4635,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5590 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6849,Z2560,Z2560⟩,⟨Z3503,(R (R Z7768 u28 28) u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z5036,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5702 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),Z7077,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,(R Z5190 u84 84),Z1191,Z1191⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨(R u121 Z2956 121),Z7415,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4482 u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5307,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2432,Z6771,Z2432,Z2432⟩,⟨Z3339,(R Z7645 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),(R Z4908 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨(R Z2635 u52 52),(R Z6872 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3545,Z7809,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z795 76),Z4935,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1814 u100 100),Z5633,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2663,(R Z6899 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1078,(R Z5095 u84 84),Z1078,Z1078⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5729 u38 38) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2857,(R Z7156 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z402 1),(R Z4178 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),Z5243,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2320 u61 61),Z5858,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3058 121),(R Z7466 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4531 u38 38) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1609,(R (R Z5458 u38 38) u102 102),Z1609,Z1609⟩,⟨(R u108 Z2487 108),Z6810,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3413,Z7713,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4987,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,(R (R (R Z5661 u38 38) u100 100) u102 102),Z1909,Z1909⟩,⟨(R Z2740 u61 61),Z6975,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1121 82),(R (R Z5134 u84 84) u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2131,(R (R Z5750 u38 38) u102 102),Z2131,Z2131⟩,⟨Z2908,(R Z7250 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z473,Z4339,Z473,Z473⟩,⟨(R Z1363 u28 28),(R (R Z5263 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),(R Z6721 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3201 126),(R Z7588 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z679,Z4575,Z679,Z679⟩,⟨(R Z1654 u94 94),Z5485,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2521 57),Z6834,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3452,(R (R Z7746 u28 28) u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R (R Z5010 u38 38) u102 102),Z928,Z928⟩,⟨(R u7 Z1995 7),(R Z5684 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2772,Z7016,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3931 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5161 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u44 44),Z5789,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2928,Z7304,Z2928,Z2928⟩⟩,⟨⟨(R Z518 u12 12),Z4443,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1393 u89 89),Z5286,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2406,(R Z6746 u52 52),Z2406,Z2406⟩,⟨(R Z3315 u127 127),Z7615,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4654,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5594 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6856,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3512,(R Z7774 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z5044,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2036,(R (R Z5709 u38 38) u102 102),Z2036,Z2036⟩,⟨Z2826,(R Z7105 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4094,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,Z5212,Z1196,Z1196⟩,⟨(R u108 Z2269 108),Z5819,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4494 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1553,(R (R Z5432 u38 38) u102 102),Z1553,Z1553⟩,⟨(R Z2448 u127 127),(R Z6777 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3353,Z7672,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R Z4914 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z5613,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,(R Z6881 u52 52),Z2642,Z2642⟩,⟨Z3574,Z7818,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,Z4958,Z799,Z799⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨Z2694,Z6926,Z2694,Z2694⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨Z1092,(R Z5117 u84 84),Z1092,Z1092⟩,⟨(R u57 Z2095 57),(R (R Z5734 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2872 u127 127),(R Z7178 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4206 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R Z5248 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2328,Z5866,Z2328,Z2328⟩,⟨Z3071,Z7471,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4537 u38 38) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5465,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u108 Z2491 108),Z6815,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3424,(R Z7721 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z897 82),(R Z4994 u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1920 u102 102),(R Z5669 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2745 u61 61),Z6985,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u44 44),Z5762,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2912,(R Z7256 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z479 76),Z4350,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,Z5270,Z1372,Z1372⟩,⟨(R u62 Z2364 62),Z6726,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u63 Z3231 63),(R Z7592 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z685,Z4594,Z685,Z685⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z6840 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,(R Z7751 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3763,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,Z5018,Z940,Z940⟩,⟨(R u71 Z2010 71),(R Z5690 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2783 62),(R Z7025 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5169 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2220 108),Z5797,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z2936 57),(R Z7355 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4469 u38 38) u100 100) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1426 76),Z5290,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2411 63),Z6756,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3321,Z7624,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R (R Z5600 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2598,(R Z6861 u52 52),Z2598,Z2598⟩,⟨Z3521,(R Z7785 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3809,Z160,Z160⟩,⟨Z1046,(R Z5060 u84 84),Z1046,Z1046⟩,⟨Z2049,(R (R Z5713 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u63 Z2830 63),Z7121,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4111,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1200,Z5216,Z1200,Z1200⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5824,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u57 Z3020 57),(R Z7442 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4503 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 Z1563 63),Z5441,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2452 u127 127),Z6784,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3372,(R Z7689 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z761,Z4922,Z761,Z761⟩,⟨Z1770,Z5618,Z1770,Z1770⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,⟨Z3611,Z7824,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R Z4979 u100 100),Z808,Z808⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5653 u38 38) u100 100) u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2714 u84 84),Z6939,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R Z1101 u18 18),(R Z5121 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2115 121),(R (R Z5739 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2876 u127 127),Z7201,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z447,Z4221,Z447,Z447⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5253 u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2336,Z6073,Z2336,Z2336⟩,⟨(R u108 Z3105 108),(R Z7481 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z654,(R (R Z4543 u38 38) u102 102),Z654,Z654⟩,⟨Z1638,Z5471,Z1638,Z1638⟩,⟨(R u108 Z2498 108),Z6822,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z909 82),(R Z4999 u100 100),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1977,(R Z5674 u100 100),Z1977,Z1977⟩,⟨Z2758,(R Z6994 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2173 108),Z5766,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2920,Z7273,Z2920,Z2920⟩⟩,⟨⟨(R u90 Z483 90),(R Z4423 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1376,Z5275,Z1376,Z1376⟩,⟨(R u126 Z2384 126),Z6733,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7600,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4607,Z696,Z696⟩,⟨(R u1 Z1674 1),Z5506,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,(R Z7760 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3780,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z961,Z5031,Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z5696 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),Z7061,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4071,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1183,(R Z5176 u84 84),Z1183,Z1183⟩,⟨(R u108 Z2224 108),Z5803,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z2945 57),Z7377,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4476 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1487 93),Z5299,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2418 63),(R Z6762 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3328,(R Z7632 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),Z4698,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R Z5604 u38 38) u102 102),Z1726,Z1726⟩,⟨(R Z2607 u122 122),(R Z6867 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3530,Z7800,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3823,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1054 93),(R Z5066 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2055,(R (R Z5719 u38 38) u102 102),Z2055,Z2055⟩,⟨(R u63 Z2839 63),(R Z7132 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4142 u84 84) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1206,(R Z5235 u100 100),Z1206,Z1206⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5835,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7450 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4518 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1580 93),(R Z5446 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2463,Z6788,Z2463,Z2463⟩,⟨Z3380,(R Z7694 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z778,Z4927,Z778,Z778⟩,⟨Z1787,Z5623,Z1787,Z1787⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,⟨Z3617,Z7831,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,Z4932,Z787,Z787⟩,⟨Z1805,Z5629,Z1805,Z1805⟩,⟨Z2660,Z6895,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5092 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5726 u38 38) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2852,(R Z7150 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z395 1),(R Z4162 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1223,Z5240,Z1223,Z1223⟩,⟨(R Z2316 u61 61),Z5847,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z3046 121),(R Z7459 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4527 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1604 u127 127),(R (R Z5454 u38 38) u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2482,Z6807,Z2482,Z2482⟩,⟨Z3388,Z7707,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4984,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1894 u38 38),(R (R (R Z5658 u38 38) u100 100) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2719,Z6965,Z2719,Z2719⟩⟩,⟨⟨(R Z297 u102 102),Z3873,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1112,(R (R Z5129 u84 84) u100 100),Z1112,Z1112⟩,⟨(R u121 Z2125 121),(R (R Z5745 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7246 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4330,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1358,(R (R Z5260 u38 38) u102 102),Z1358,Z1358⟩,⟨(R Z2346 u125 125),Z6713,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u62 Z3192 62),Z7581,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z675,Z4562,Z675,Z675⟩,⟨Z1649,Z5481,Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z6829 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,(R Z7742 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5007 u38 38) u102 102),Z922,Z922⟩,⟨(R u7 Z1990 7),(R Z5681 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2769 u125 125),Z7009,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3915,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5154 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5783,Z2207,Z2207⟩,⟨Z2925,Z7286,Z2925,Z2925⟩⟩,⟨⟨(R Z514 u12 12),Z4435,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1389 u89 89),Z5282,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2401,Z6741,Z2401,Z2401⟩,⟨(R u126 Z3304 126),(R Z7610 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4641,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5591 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),Z6851,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z5038,Z976,Z976⟩,⟨Z2024,(R Z5703 u100 100),Z2024,Z2024⟩,⟨(R u126 Z2816 126),(R Z7097 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u121 Z2961 121),Z7416,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4486 u100 100),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u62 Z1515 62),Z5308,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,Z6772,Z2434,Z2434⟩,⟨Z3341,(R (R Z7650 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5610,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2637 u52 52),Z6875,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3547,(R Z7810 u52 52),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z796 76),Z4953,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1815 u100 100),Z5634,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2664,Z6900,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨Z2083,(R (R Z5730 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2858,Z7164,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),Z5244,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2321 u61 61),Z5860,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3059 121),Z7467,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4532 u38 38) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1614,(R (R Z5460 u38 38) u102 102),Z1614,Z1614⟩,⟨Z2488,Z6811,Z2488,Z2488⟩,⟨Z3415,Z7715,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4988,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R Z5665 u100 100),Z1911,Z1911⟩,⟨(R Z2741 u61 61),Z6976,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z3877,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R (R Z5136 u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z5755,Z2136,Z2136⟩,⟨Z2909,(R Z7252 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u90 Z476 90),Z4342,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1364 u28 28),(R (R Z5264 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),Z6723,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3202 126),(R Z7589 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z680,Z4578,Z680,Z680⟩,⟨(R Z1655 u94 94),Z5486,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2522 57),Z6836,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3455,(R Z7747 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3759,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z930,Z5013,Z930,Z930⟩,⟨(R u7 Z1996 7),(R Z5685 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2774 62),Z7017,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3939,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5165 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2216 108),Z5790,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z2929,(R Z7322 u28 28),Z2929,Z2929⟩⟩,⟨⟨Z519,Z4447,Z519,Z519⟩,⟨(R u90 Z1421 90),Z5287,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2407 63),Z6747,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3317,(R Z7616 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4662,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5595 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,Z6857,Z2589,Z2589⟩,⟨Z3515,Z7777,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5052,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2038,(R (R Z5710 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u63 Z2827 63),Z7106,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4095,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z5213,Z1197,Z1197⟩,⟨(R u108 Z2271 108),Z5820,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7436,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4500 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1558,Z5435,Z1558,Z1558⟩,⟨Z2449,Z6780,Z2449,Z2449⟩,⟨Z3355,(R Z7676 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R Z4915 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5614,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2643,Z6882,Z2643,Z2643⟩,⟨Z3575,Z7820,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,Z4959,Z800,Z800⟩,⟨Z1822,Z5643,Z1822,Z1822⟩,⟨Z2697,Z6927,Z2697,Z2697⟩⟩,⟨⟨(R Z269 u38 38),Z3859,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1097 u18 18),(R Z5118 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u57 Z2097 57),(R (R Z5735 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2873 u127 127),Z7195,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4209 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u84 84),(R Z5250 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2330,Z5869,Z2330,Z2330⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7472 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z647,(R (R Z4539 u38 38) u102 102),Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),Z5466,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2493 108),(R Z6816 u52 52),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3425,(R Z7725 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4996 u100 100),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1921 u102 102),(R Z5670 u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2746,Z6987,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2161,Z5763,Z2161,Z2161⟩,⟨Z2914,Z7265,Z2914,Z2914⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4358,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1373,Z5271,Z1373,Z1373⟩,⟨(R u62 Z2367 62),(R Z6729 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7594 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4595,Z687,Z687⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z6841 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,(R (R Z7752 u28 28) u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z5023,Z942,Z942⟩,⟨(R u71 Z2012 71),(R Z5693 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2787 62),(R Z7029 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4055,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5170 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2221 108),Z5798,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z2939 57),(R Z7359 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z532,(R (R (R Z4470 u38 38) u100 100) u102 102),Z532,Z532⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5292,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2413 63),Z6757,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3322,(R Z7625 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4674,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5601 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u82 Z2599 82),Z6863,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3524,(R Z7789 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3817,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1047 u29 29),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2052 u38 38),(R (R Z5714 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2833 63),(R Z7126 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1201,Z5217,Z1201,Z1201⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5826,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u57 Z3021 57),(R Z7445 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4506 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u63 Z1571 63),(R (R (R Z5443 u38 38) u100 100) u102 102),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2453 u127 127),Z6785,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z762,Z4924,Z762,Z762⟩,⟨Z1771,Z5619,Z1771,Z1771⟩,⟨Z2647,Z6886,Z2647,Z2647⟩,⟨Z3613,(R Z7825 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z4980 u38 38) u102 102),Z811,Z811⟩,⟨Z1871,(R (R (R Z5654 u38 38) u100 100) u102 102),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u100 100),Z6941,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨(R Z1102 u18 18),(R Z5122 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2117 121),(R (R Z5740 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2877 u127 127),(R Z7217 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4227,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5254 u100 100),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2339,(R Z6493 u28 28),Z2339,Z2339⟩,⟨(R u108 Z3114 108),(R Z7486 u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z657,(R (R Z4546 u38 38) u102 102),Z657,Z657⟩,⟨Z1639,Z5473,Z1639,Z1639⟩,⟨(R u108 Z2499 108),Z6824,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3441,(R Z7736 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5002 u38 38) u102 102),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u7 Z1981 7),(R Z5675 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,(R Z6996 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),Z3885,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2175 108),Z5770,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2921,Z7275,Z2921,Z2921⟩⟩,⟨⟨Z484,(R Z4424 u100 100),Z484,Z484⟩,⟨Z1384,Z5277,Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z6735,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7603 u52 52),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z699 u94 94),Z4610,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1675 1),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,(R (R Z7761 u28 28) u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,⟨(R Z964 u84 84),Z5032,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5698 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),Z7063,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4074 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z5180 u84 84),Z1184,Z1184⟩,⟨(R u108 Z2225 108),Z5807,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z2946 57),Z7378,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4477 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5300,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2423,Z6764,Z2423,Z2423⟩,⟨Z3333,(R Z7633 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),Z4711,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u38 38),(R (R Z5605 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2613,Z6868,Z2613,Z2613⟩,⟨Z3531,(R Z7801 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3824,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1056,(R Z5067 u84 84),Z1056,Z1056⟩,⟨Z2064,(R (R Z5721 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u63 Z2840 63),(R (R Z7135 u28 28) u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z386,(R (R (R Z4146 u38 38) u84 84) u102 102),Z386,Z386⟩,⟨Z1207,(R (R Z5236 u38 38) u102 102),Z1207,Z1207⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5839,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7451 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z599,(R (R Z4519 u38 38) u102 102),Z599,Z599⟩,⟨(R u93 Z1581 93),(R Z5447 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6790,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3382,(R (R Z7695 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z779 u12 12),Z4928,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,Z5625,Z1788,Z1788⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩,⟨Z3618,Z7834,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z4933,Z788,Z788⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨Z2661,Z6896,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z5093 u84 84),Z1072,Z1072⟩,⟨(R Z2080 u102 102),(R (R Z5727 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2854,Z7153,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),(R Z4163 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5241,Z1224,Z1224⟩,⟨(R Z2318 u61 61),Z5848,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z3047 121),Z7461,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4528 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1606,(R (R Z5456 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u108 Z2485 108),(R Z6808 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3390,Z7709,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4985,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1897,(R (R (R Z5659 u38 38) u100 100) u102 102),Z1897,Z1897⟩,⟨Z2731,Z6966,Z2731,Z2731⟩⟩,⟨⟨(R Z298 u102 102),Z3874,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u82 Z1114 82),(R (R Z5130 u84 84) u100 100),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2126 121),(R (R Z5747 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7247,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4334,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1361,(R (R Z5261 u38 38) u102 102),Z1361,Z1361⟩,⟨(R Z2347 u125 125),Z6715,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 Z3193 62),Z7583,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,Z4566,Z676,Z676⟩,⟨Z1650,Z5482,Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,(R Z7743 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z5008 u38 38) u102 102),Z924,Z924⟩,⟨(R u7 Z1992 7),(R Z5682 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2770 u125 125),Z7011,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z3923,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5155 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),Z5784,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2926,Z7300,Z2926,Z2926⟩⟩,⟨⟨(R Z515 u12 12),Z4439,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1390 u89 89),Z5283,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2402,Z6743,Z2402,Z2402⟩,⟨(R u126 Z3305 126),Z7612,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z705,Z4649,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5592 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6853,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3506,Z7771,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5040,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2030,(R Z5705 u100 100),Z2030,Z2030⟩,⟨(R Z2821 u102 102),Z7099,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z344 7),Z4087,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,(R Z5210 u100 100),Z1194,Z1194⟩,⟨Z2234,Z5817,Z2234,Z2234⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7421 u52 52),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4488 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u62 Z1516 62),Z5310,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2438,Z6774,Z2438,Z2438⟩,⟨Z3351,Z7668,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R Z4911 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5611,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2638 u52 52),(R Z6876 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3550,Z7811,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z797 76),(R Z4954 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1816 u100 100),Z5636,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2665,Z6910,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3839,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,(R (R Z5115 u84 84) u100 100),Z1084,Z1084⟩,⟨(R u57 Z2086 57),(R (R Z5732 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,(R Z7165 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z418 65),Z4193,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),Z5245,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2323,Z5863,Z2323,Z2323⟩,⟨(R u121 Z3060 121),Z7468,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z638,(R (R Z4534 u38 38) u102 102),Z638,Z638⟩,⟨Z1620,(R (R Z5461 u38 38) u102 102),Z1620,Z1620⟩,⟨Z2489,Z6812,Z2489,Z2489⟩,⟨Z3417,(R Z7716 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R Z5666 u100 100),Z1914,Z1914⟩,⟨(R Z2743 u61 61),(R Z6982 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z3878,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1129,Z1129⟩,⟨(R Z2157 u44 44),Z5757,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2910,(R Z7254 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z477 76),Z4343,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1365 u28 28),(R (R Z5265 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),Z6724,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3207 126),(R Z7590 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z682,Z4579,Z682,Z682⟩,⟨(R Z1656 u94 94),Z5488,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2524 57),(R Z6837 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3456,(R Z7748 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z5015,Z932,Z932⟩,⟨(R u7 Z1997 7),(R Z5687 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2777 62),Z7019,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5166 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2217 108),Z5791,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2930,(R Z7343 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u76 Z523 76),Z4450,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5288,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2408,Z6751,Z2408,Z2408⟩,⟨Z3318,Z7617,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),Z4663,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R Z5598 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u82 Z2590 82),Z6858,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨Z1023,Z5054,Z1023,Z1023⟩,⟨Z2047,(R (R Z5711 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2828,(R Z7118 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z364 71),Z4099,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5821,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3018,Z7437,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4501 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u63 Z1560 63),Z5436,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2450 u127 127),Z6782,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3357,(R Z7687 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R Z4918 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2644,(R Z6883 u52 52),Z2644,Z2644⟩,⟨Z3579,(R Z7821 u52 52),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),Z4961,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1825,Z5648,Z1825,Z1825⟩,⟨Z2703,(R Z6936 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R Z270 u38 38),Z3860,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1098 u18 18),(R Z5119 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u57 Z2099 57),(R (R Z5736 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2874,Z7199,Z2874,Z2874⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4211 u38 38) u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1250 57),(R Z5251 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2332,Z6001,Z2332,Z2332⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7473,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4540 u38 38) u102 102),Z652,Z652⟩,⟨(R (R Z1632 u28 28) u64 64),Z5467,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2495,Z6817,Z2495,Z2495⟩,⟨Z3427,(R Z7730 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4997 u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1922 u102 102),(R Z5672 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2748,(R Z6990 u52 52),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z319 71),Z3882,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u44 44),Z5764,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2916,Z7267,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z481 76),Z4359,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1374,Z5273,Z1374,Z1374⟩,⟨(R u126 Z2377 126),Z6731,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7595 u28 28) u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,Z4598,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5503,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z6842 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z7753 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3776,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z943,Z5024,Z943,Z943⟩,⟨(R u71 Z2013 71),(R Z5694 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2790 62),(R Z7043 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5172 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2222 108),Z5800,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z2940 57),Z7370,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,(R (R (R Z4471 u38 38) u100 100) u102 102),Z535,Z535⟩,⟨(R u90 Z1433 90),Z5293,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2415 63),Z6759,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3324,Z7626,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),Z4681,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1714,(R (R Z5602 u38 38) u102 102),Z1714,Z1714⟩,⟨(R u82 Z2602 82),Z6864,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3525,(R Z7794 u52 52),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3818,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1049 u29 29),(R Z5064 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2053 u38 38),(R (R Z5715 u38 38) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z2834 63),Z7127,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4123 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1203,Z5219,Z1203,Z1203⟩,⟨(R u108 Z2280 108),Z5830,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 Z3022 57),(R Z7446 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4514 u38 38) u102 102),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u63 Z1572 63),(R Z5444 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2454,Z6786,Z2454,Z2454⟩,⟨Z3375,(R Z7691 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z772,(R Z4925 u100 100),Z772,Z772⟩,⟨Z1773,Z5621,Z1773,Z1773⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3615,Z7826,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1883,(R (R (R Z5655 u38 38) u100 100) u102 102),Z1883,Z1883⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6961 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨(R u82 Z1103 82),(R Z5125 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2119 121),(R (R Z5741 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z7220,Z2878,Z2878⟩⟩,⟨⟨(R Z462 u12 12),Z4243,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5255 u100 100),Z1341,Z1341⟩,⟨(R Z2342 u125 125),Z6497,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u108 Z3117 108),(R Z7568 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z663,(R (R Z4547 u38 38) u102 102),Z663,Z663⟩,⟨Z1640,Z5475,Z1640,Z1640⟩,⟨Z2500,Z6826,Z2500,Z2500⟩,⟨Z3443,(R Z7738 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5004 u38 38) u102 102),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u7 Z1984 7),(R Z5676 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,(R Z6998 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5148 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2177 108),Z5772,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2922,(R Z7276 u52 52),Z2922,Z2922⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4425 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1385,Z5278,Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z6737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3301 126),Z7605,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4623,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1680,(R Z5588 u100 100),Z1680,Z1680⟩,⟨(R u121 Z2550 121),(R Z6847 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R (R Z7766 u28 28) u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z5033,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5699 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),(R Z7072 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4079 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R Z5187 u84 84),Z1187,Z1187⟩,⟨Z2226,Z5809,Z2226,Z2226⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7381 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4478 u100 100),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5301,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2428,Z6766,Z2428,Z2428⟩,⟨Z3335,Z7636,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),Z4724,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1736,(R (R Z5606 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2632,Z6869,Z2632,Z2632⟩,⟨Z3533,Z7802,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z194,Z3825,Z194,Z194⟩,⟨(R u93 Z1058 93),(R Z5068 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2076,(R (R Z5722 u38 38) u102 102),Z2076,Z2076⟩,⟨(R u63 Z2842 63),Z7145,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z387,(R (R (R Z4147 u38 38) u84 84) u102 102),Z387,Z387⟩,⟨Z1210,Z5237,Z1210,Z1210⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5841,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u57 Z3032 57),Z7453,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4523 u38 38) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1582 93),(R Z5449 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6791 u52 52),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3384,Z7698,Z3384,Z3384⟩⟩,⟨⟨(R Z780 u12 12),Z4929,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1790,Z5626,Z1790,Z1790⟩,⟨Z2656,Z6892,Z2656,Z2656⟩,⟨Z3619,(R Z7835 u52 52),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),Z4934,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1813 u100 100),Z5632,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2662,Z6898,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5094 u84 84),Z1076,Z1076⟩,⟨(R Z2081 u100 100),(R (R Z5728 u38 38) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,Z7155,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z401 1),(R Z4167 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1228,Z5242,Z1228,Z1228⟩,⟨(R Z2319 u61 61),Z5857,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z3048 121),Z7463,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z632,(R (R Z4530 u38 38) u102 102),Z632,Z632⟩,⟨Z1608,(R (R Z5457 u38 38) u102 102),Z1608,Z1608⟩,⟨(R u108 Z2486 108),Z6809,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3412,(R Z7710 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4986,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1908,(R (R (R Z5660 u38 38) u100 100) u102 102),Z1908,Z1908⟩,⟨Z2735,(R Z6969 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1115 82),(R (R Z5132 u84 84) u100 100),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2128 121),(R (R Z5748 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2905,(R Z7249 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u90 Z472 90),Z4337,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1362 u28 28),(R (R Z5262 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2348,Z6716,Z2348,Z2348⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7586 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z677,Z4570,Z677,Z677⟩,⟨(R Z1653 u94 94),Z5484,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2518 57),Z6832,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3451,(R Z7745 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R (R Z5009 u38 38) u102 102),Z926,Z926⟩,⟨(R u7 Z1993 7),(R Z5683 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2771 u125 125),(R Z7014 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3927 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5160 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),Z5786,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2927,Z7302,Z2927,Z2927⟩⟩,⟨⟨(R Z517 u12 12),Z4442,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1391 u89 89),Z5285,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u63 Z2404 63),Z6745,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3306 126),Z7613,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4650,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5593 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z6854 u52 52),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3510,Z7773,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5042,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2035,(R (R Z5708 u38 38) u102 102),Z2035,Z2035⟩,⟨Z2825,Z7100,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1195,(R (R Z5211 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2241,Z5818,Z2241,Z2241⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7427,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4490 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1520 62),(R Z5431 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2440,Z6776,Z2440,Z2440⟩,⟨Z3352,(R Z7671 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R Z4913 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5612,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2640,Z6877,Z2640,Z2640⟩,⟨Z3572,(R Z7815 u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,(R (R Z4955 u38 38) u102 102),Z798,Z798⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨Z2693,Z6925,Z2693,Z2693⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1090,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1090,Z1090⟩,⟨(R u57 Z2089 57),(R (R Z5733 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,(R Z7170 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R (R (R Z5247 u38 38) u100 100) u102 102),Z1232,Z1232⟩,⟨Z2325,Z5864,Z2325,Z2325⟩,⟨(R Z3069 u127 127),Z7469,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4535 u38 38) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5462 u38 38) u102 102),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2490,Z6813,Z2490,Z2490⟩,⟨Z3422,Z7717,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z4991 u38 38) u100 100) u102 102),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1919 u102 102),(R Z5668 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2744 u61 61),Z6984,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u44 44),Z5759,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2911,(R (R Z7255 u28 28) u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4347,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1366 u28 28),(R (R Z5266 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2360 62),Z6725,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7591 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z683,Z4593,Z683,Z683⟩,⟨(R Z1658 u94 94),Z5492,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),(R Z6839 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,(R Z7749 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,Z5017,Z938,Z938⟩,⟨(R u71 Z2007 71),(R Z5689 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2781 62),(R Z7020 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z333 71),Z3963,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5167 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2219 108),Z5796,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z2935 57),(R Z7354 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4455,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 Z1424 90),Z5289,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2409 63),(R Z6754 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3319,(R Z7621 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R Z5599 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u82 Z2596 82),Z6860,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3519,(R Z7780 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z157,Z3808,Z157,Z157⟩,⟨(R Z1044 u29 29),(R Z5058 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2048,(R (R Z5712 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2829,Z7120,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1199,Z5215,Z1199,Z1199⟩,⟨(R u108 Z2274 108),Z5823,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7439,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4502 u100 100),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u63 Z1562 63),Z5438,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2451 u127 127),(R Z6783 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4919 u84 84),Z758,Z758⟩,⟨Z1767,Z5617,Z1767,Z1767⟩,⟨Z2645,Z6884,Z2645,Z2645⟩,⟨Z3609,Z7822,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z803 76),Z4964,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1831,Z5650,Z1831,Z1831⟩,⟨(R Z2713 u100 100),Z6937,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z271 u38 38),Z3861,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1100,(R Z5120 u84 84),Z1100,Z1100⟩,⟨(R u121 Z2112 121),(R (R Z5738 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2875 u127 127),(R Z7200 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z440,Z4218,Z440,Z440⟩,⟨(R u57 Z1251 57),(R Z5252 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2334,Z6029,Z2334,Z2334⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7477 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4542 u38 38) u102 102),Z653,Z653⟩,⟨Z1637,Z5469,Z1637,Z1637⟩,⟨(R u108 Z2497 108),Z6821,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3428,(R Z7733 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4998 u100 100),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1923,(R Z5673 u100 100),Z1923,Z1923⟩,⟨Z2757,(R Z6993 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2164 108),Z5765,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2917,(R Z7270 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4422 u100 100),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1375,Z5274,Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6732,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7596 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,Z4602,Z693,Z693⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6843 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R (R Z7757 u28 28) u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5030,Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z5695 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2795 u38 38),Z7045,(R Z2795 u38 38),(R Z2795 u38 38)⟩⟩,⟨⟨(R u7 Z337 7),Z4063,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5173 u84 84),Z1182,Z1182⟩,⟨(R u108 Z2223 108),Z5802,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z2941 57),Z7372,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z545,(R Z4474 u100 100),Z545,Z545⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5296,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2417 63),Z6761,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3326,(R Z7630 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4683,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R Z5603 u38 38) u102 102),Z1720,Z1720⟩,⟨(R u82 Z2605 82),Z6866,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3528,Z7797,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,⟨(R u93 Z1051 93),(R Z5065 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2054 u38 38),(R (R Z5718 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2836 63),(R Z7130 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4131 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,Z5220,Z1205,Z1205⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5833,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7448 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z4515 u38 38) u102 102),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1574 u29 29),(R Z5445 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2458,Z6787,Z2458,Z2458⟩,⟨Z3378,(R Z7692 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z774,(R (R Z4926 u38 38) u102 102),Z774,Z774⟩,⟨Z1779,Z5622,Z1779,Z1779⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,⟨Z3616,(R Z7830 u52 52),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),Z4982,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,(R (R (R Z5656 u38 38) u100 100) u102 102),Z1885,Z1885⟩,⟨(R (R Z2717 u84 84) u100 100),Z6963,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3866,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u82 Z1108 82),(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2121 121),(R (R Z5743 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2888,(R Z7225 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4319,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1353,(R (R Z5258 u38 38) u102 102),Z1353,Z1353⟩,⟨(R Z2344 u125 125),Z6529,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3119 u122 122),(R Z7576 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z667,Z4554,Z667,Z667⟩,⟨Z1641,Z5477,Z1641,Z1641⟩,⟨Z2504,(R Z6827 u52 52),Z2504,Z2504⟩,⟨Z3445,(R (R Z7739 u28 28) u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5005 u38 38) u102 102),Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z5677 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2766 u125 125),(R (R Z6999 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3899,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5149 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u122 122),Z5775,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2923,(R Z7281 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z493,(R (R Z4427 u38 38) u102 102),Z493,Z493⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨(R u126 Z2393 126),(R Z6738 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3302 126),Z7607,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4627,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5589 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6848,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z7767 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z5034,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5700 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),Z7075,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4082,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,(R Z5188 u84 84),Z1189,Z1189⟩,⟨Z2230,Z5811,Z2230,Z2230⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4480 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5303,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2429,(R Z6769 u28 28),Z2429,Z2429⟩,⟨Z3337,(R Z7644 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),(R Z4904 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5608,Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6871,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3534,Z7803,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5071 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5723 u38 38) u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2843 63),Z7147,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4151 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,Z5238,Z1212,Z1212⟩,⟨Z2295,Z5843,Z2295,Z2295⟩,⟨(R u57 Z3033 57),Z7454,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R (R Z4524 u38 38) u102 102),Z621,Z621⟩,⟨(R u93 Z1590 93),(R Z5450 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6792,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3385,(R Z7703 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z783 u12 12),Z4930,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5627,Z1791,Z1791⟩,⟨Z2658,Z6893,Z2658,Z2658⟩,⟨Z3620,(R Z7840 u52 52),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34298 ok34298)
