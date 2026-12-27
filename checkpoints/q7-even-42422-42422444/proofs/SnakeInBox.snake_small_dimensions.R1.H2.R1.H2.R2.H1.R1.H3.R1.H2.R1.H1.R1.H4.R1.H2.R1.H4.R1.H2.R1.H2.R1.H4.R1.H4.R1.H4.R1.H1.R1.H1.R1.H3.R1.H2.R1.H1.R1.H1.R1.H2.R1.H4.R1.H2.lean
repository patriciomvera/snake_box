import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s27837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656200593419) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 7084387493895012302902) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448837) (lf 1103489670912180246) (lf 5436448837) (lf 5436448837)) (lf 2007219)) (node (node (lf 1155085) (lf 963880281621315656) (lf 1155085) (lf 1155085)) (node (lf 385067) (lf 918836587021303866) (lf 385067) (lf 385067)) (node (lf 14698569875) (lf 1103509466953613406) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 14161207443) (lf 918839882200645660) (lf 14161207443) (lf 14161207443)) (node (lf 2040001) (lf 125357748158536) (lf 2040001) (lf 2040001)) (node (lf 52232909938767) (lf 8191075026037589147668) (lf 52232909938767) (lf 52232909938767)) (lf 3195205)) (node (node (lf 1279039888305586188) (lf 119858310889516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377215173) (lf 136354072559706) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 909820589123387434) (lf 61029942616103) (lf 61029942616103)) (lf 3383707))) (node (node (node (lf 1597587) (lf 109961363914780) (lf 1597587) (lf 1597587)) (node (lf 1908903) (lf 109963377180726) (lf 1908903) (lf 1908903)) (node (lf 6375989323) (lf 1103478676466827296) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 385035) (lf 14228324436) (lf 385035) (lf 385035)) (node (lf 1369129474381414416) (lf 136351925076026) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52232775720983) (lf 8560172030501967134728) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 954862087049461892) (lf 1117009263874179100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559213) (lf 8412697194487219961932) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926440472734) (lf 693636811892932630) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408215)) (node (node (lf 14966579355) (lf 8264961099116549947444) (lf 14966579355) (lf 14966579355)) (node (lf 15503843529) (lf 16644030584) (lf 15503843529) (lf 15503843529)) (node (lf 9076870068535266394278) (lf 1071967769371279434) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 918828887084204043))) (node (node (node (lf 11074084997) (lf 1116987275789402156) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 119858981978166) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 1103475378334548006) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153058410315284712)) (node (node (lf 1187857) (lf 15302066276) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 9150503900445091135552) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 666609716570521612) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 963870386419851410) (lf 136347898544156) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362477601) (lf 117661971955796) (lf 4362477601) (lf 4362477601)) (node (lf 1153045214564941984) (lf 747682206444732442) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440993)) (node (node (lf 1008911880453030032) (lf 8265006135112823734324) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259970569) (lf 1103512759717183496) (lf 57729259970569) (lf 57729259970569)) (lf 16712016101) (lf 12214951990))) (node (node (node (lf 1188989884648439812) (lf 954865385785163834) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915460059277) (lf 7822284280641524072506) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322158224) (lf 1103509463866605616) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260675)) (node (node (lf 11879456905) (lf 900819985864507420) (lf 11879456905) (lf 11879456905)) (node (lf 3691307031) (lf 126456722931776) (lf 3691307031) (lf 3691307031)) (node (lf 999920078253867210) (lf 8560054939110678544396) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506485)) (node (node (lf 85232590957989897410068490) (lf 9150485875051465343020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 9150566962934502342742) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139264549) (lf 7674728328156437577760) (lf 57731139264549) (lf 57731139264549)) (lf 3482023)) (node (node (lf 1351717) (lf 9150539922645040398388) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1103472078591655956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826438291535) (lf 1116998270033264704)))) (node (node (node (node (lf 155659) (lf 14630871130) (lf 155659) (lf 155659)) (node (lf 12282355879) (lf 8412553067204515938358) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082829) (lf 1103509462121775126) (lf 114912724082829) (lf 114912724082829)) (lf 1859795)) (node (node (lf 81000834017446539126980612) (lf 1117002668952191048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 666607517547266056) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293455)) (node (node (lf 1220629) (lf 1026926274868150300) (lf 1220629) (lf 1220629)) (node (lf 3959775259) (lf 13422805064) (lf 3959775259) (lf 3959775259)) (node (lf 105785658223678075989245982) (lf 765693306419363860) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342667)) (node (node (lf 270367) (lf 1008900882987483180) (lf 270367) (lf 270367)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238713586335782) (lf 909823887658270768) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3539327))) (node (node (node (lf 872488965) (lf 119856968712220) (lf 872488965) (lf 872488965)) (node (lf 1908901) (lf 8265060179407863906358) (lf 1908901) (lf 1908901)) (node (lf 1712335) (lf 134700912541728) (lf 1712335) (lf 1712335)) (lf 7986798647)) (node (node (lf 81605370723245044590002182) (lf 1026938372986011734) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 8043681241621995257920) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 999873890375893000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490077)) (node (node (lf 10256777031044682629126) (lf 14630469660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362559535) (lf 123158993305676) (lf 4362559535) (lf 4362559535)) (node (lf 53332690018337) (lf 747680007421476886) (lf 53332690018337) (lf 53332690018337)) (lf 3227993)) (node (node (lf 53330676293661) (lf 7084387492795500675124) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503909071) (lf 1103466580228128776) (lf 15503909071) (lf 15503909071)) (lf 66527500755017) (lf 1026915279751708683))) (node (node (node (lf 13221601413) (lf 963869286505037876) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 9150593966940080570422) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 1103496269055787046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007261)) (node (node (lf 5435957261) (lf 1245310) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 9150539929242110165056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438565960) (lf 675616915825278988) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244331)) (node (node (lf 10805780631) (lf 9150395803058917769260) (lf 10805780631) (lf 10805780631)) (node (lf 141300197630113) (lf 8412724220483030745172) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 792718202718519322) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 2886000675) (lf 7822320306140008218676) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1103472078054785036) (lf 57730333745161) (lf 57730333745161)) (lf 16040878283) (lf 918836583665713159))) (node (node (node (lf 13490069641) (lf 12483493946) (lf 13490069641) (lf 13490069641)) (node (lf 103915460010125) (lf 9150449853951027707962) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1103503967650562116) (lf 6107603027) (lf 6107603027)) (lf 3514795)) (node (node (lf 14027202705) (lf 12214255644) (lf 14027202705) (lf 14027202705)) (node (lf 16577388711) (lf 112163608428616) (lf 16577388711) (lf 16577388711)) (node (lf 15101305051) (lf 8781559983183671934988) (lf 15101305051) (lf 15101305051)) (lf 3522875)) (node (node (lf 837756402512576650) (lf 112161729380396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 125358687682646) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 8560199065293870940192) (lf 57731139018789) (lf 57731139018789)) (lf 3252619)) (node (node (lf 15369281699) (lf 119858847760436) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 1103489670777962516) (lf 13758980291) (lf 13758980291)) (lf 13503584176538181550126) (lf 1026932871938015243)))) (node (node (node (node (lf 1138821) (lf 15301640203) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 7822284278442500816950) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 936861435992506508) (lf 1103489671180615706) (lf 936861435992506508) (lf 936861435992506508)) (lf 2040053)) (node (node (lf 112711552868493) (lf 1026932875427872844) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 8412697184591615311930) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 720650713075810312) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 117108257235091) (lf 1008916274136809500) (lf 117108257235091) (lf 117108257235091)) (node (lf 103366643826842) (lf 8265096220299510841420) (lf 103366643826842) (lf 103366643826842)) (node (lf 123710025162959) (lf 909808494495481876) (lf 123710025162959) (lf 123710025162959)) (lf 3293521)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 15033417824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1044931877553242160) (lf 16040927463) (lf 16040927463)) (lf 112159514787868))) (node (node (node (lf 1409392645) (lf 1245212) (lf 1409392645) (lf 1409392645)) (node (lf 1908873) (lf 8265096208204882935862) (lf 1908873) (lf 1908873)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (lf 16577781975)) (node (node (lf 1695889) (lf 1008926173499752538) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 9150485886046581620800) (lf 3691421747) (lf 3691421747)) (node (lf 14967038103) (lf 5903624713299868942348) (lf 14967038103) (lf 14967038103)) (lf 3244321)) (node (node (lf 118207768879251) (lf 1035953265466703900) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523358263) (lf 9150611993433217990732) (lf 8523358263) (lf 8523358263)) (node (lf 1585320401457315872) (lf 909809594007109654) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)) (node (node (lf 10625756967207516225552) (lf 8264979113515059462196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 126458200178888) (lf 1103475376321282056) (lf 126458200178888) (lf 126458200178888)) (lf 1621361843598311496) (lf 837768496066019380))) (node (node (node (lf 7231862348606289805445) (lf 837769596450062390) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1026920779055136822) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 1103512761730449446) (lf 123709085556937) (lf 123709085556937)) (lf 8523735135)) (node (node (lf 3288604689) (lf 1116987273641295900) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856916) (lf 9150566950839874437184) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224275530) (lf 720652912099065868) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211569)) (node (node (lf 10268876937) (lf 7527109346167288709164) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 125358553464916) (lf 1614019) (lf 1614019)) (node (lf 15369789603) (lf 999883785980543002) (lf 15369789603) (lf 15369789603)) (lf 3309929)) (node (node (lf 12013838499) (lf 9150485879449511854132) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1103489670241091596) (lf 15638077641) (lf 15638077641)) (lf 15973761226) (lf 12482723847))) (node (node (node (lf 106507) (lf 954868684320047168) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 109963645616186) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 1103509465611436106) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 1812111379) (lf 900822184887795740) (lf 1812111379) (lf 1812111379)) (node (lf 1581239) (lf 116561655005256) (lf 1581239) (lf 1581239)) (node (lf 15101305037) (lf 1044912086343942156) (lf 15101305037) (lf 15101305037)) (lf 3309887)) (node (node (lf 8043618172539877081226) (lf 8412670155297269645356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 136353804124246) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 792723700276658212) (lf 125909316706469) (lf 125909316706469)) (lf 3449251)) (node (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 8043708269824413548682) (lf 1103503964429336596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974931) (lf 963886877818667092)))) (node (node (node (node (lf 1204363) (lf 1032203) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 9150449851752004452406) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 1103503964831989786) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 918828891447050372) (lf 963886878691082324) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 9150593969139103825978) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 792708307113869320) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326231)) (node (node (lf 117110136283269) (lf 1117004865827602460) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559227) (lf 954875279644983372) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708973774) (lf 1044916484390453268) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424597)) (node (node (lf 10805829787) (lf 6863008549512073887796) (lf 10805829787) (lf 10805829787)) (node (lf 13893181635) (lf 15301853284) (lf 13893181635) (lf 13893181635)) (node (lf 15504007335) (lf 999906875724726340) (lf 15504007335) (lf 15504007335)) (lf 125353654517788))) (node (node (node (lf 4630683653) (lf 954857689203769388) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 8412679167994082541622) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 134701180977188) (lf 16040845519) (lf 16040845519)) (lf 1693419988264484952)) (node (node (lf 1433759) (lf 119856969007194) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 8265060184905422045248) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 6493920523659648335884) (lf 48934106603593) (lf 48934106603593)) (lf 3162407)) (node (node (lf 118209782210711) (lf 15435874332) (lf 118209782210711) (lf 118209782210711)) (node (lf 11732417493144888000542) (lf 136353133035596) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 141302345490641) (lf 1071939182068957206) (lf 141302345490641) (lf 141302345490641)) (lf 3277151)) (node (node (lf 864779649745617040) (lf 7379562419573154644020) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729796874309) (lf 1103496267042521096) (lf 57729796874309) (lf 57729796874309)) (lf 136904835915977) (lf 12080734260))) (node (node (node (lf 1122313) (lf 100065759707190) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 12214845494) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 1103509463463952426) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303889002688)) (node (node (lf 10805715085) (lf 918833285130780700) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 9150593972437638709312) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 738667310608580620) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326257)) (node (node (lf 50029859676187) (lf 105564659515436) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663171) (lf 14228111444) (lf 1663171) (lf 1663171)) (node (lf 1859779) (lf 747685504979615776) (lf 1859779) (lf 1859779)) (lf 3260783)) (node (node (lf 15235080355) (lf 9150503893848021368884) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 1103509461450686476) (lf 128106595131529) (lf 128106595131529)) (lf 827469) (lf 918839886428602432))) (node (node (node (lf 1155211) (lf 12886147136) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 8043699252721969889338) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1103512764549021776) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 12013707411) (lf 12482723868) (lf 12013707411) (lf 12013707411)) (node (lf 16711606425) (lf 981894678385999944) (lf 16711606425) (lf 16711606425)) (node (lf 53332690034767) (lf 7453178241490100633620) (lf 53332690034767) (lf 53332690034767)) (lf 3440961)) (node (node (lf 18143888187405) (lf 8265105209906579554348) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 123159932829786) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 909818390100131878) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3187075)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1103472078725873686) (lf 44535388921869) (lf 44535388921869)) (lf 1666396739890462770) (lf 116556688949259))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524363) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 7379535399074901999670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1103496267982045206) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 42334217805837) (lf 981894680130830408) (lf 42334217805837) (lf 42334217805837)) (node (lf 385063) (lf 7896161328929044070458) (lf 385063) (lf 385063)) (node (lf 1744981) (lf 1103512766159634536) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 12013756563) (lf 954868679756480540) (lf 12013756563) (lf 12013756563)) (node (lf 2039961) (lf 9150611991234194735176) (lf 2039961) (lf 2039961)) (node (lf 69825364451415) (lf 738671708655091732) (lf 69825364451415) (lf 69825364451415)) (lf 3227973)) (node (node (lf 1302559) (lf 8412724198492798189612) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 14630764634) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365607) (lf 999892582073565226) (lf 61029808365607) (lf 61029808365607)) (lf 3408255))) (node (node (node (lf 1597603) (lf 112160387203100) (lf 1597603) (lf 1597603)) (node (lf 1450149) (lf 9150485880549023481910) (lf 1450149) (lf 1450149)) (node (lf 7449731147) (lf 1103489671583268896) (lf 7449731147) (lf 7449731147)) (lf 8523800663)) (node (node (lf 647179) (lf 1117009266021957716) (lf 647179) (lf 647179)) (node (lf 11879702701) (lf 12483280954) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822162) (lf 909801897425715208) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3375389)) (node (node (lf 954862087250813060) (lf 116556688949276) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058221) (lf 119860458373196) (lf 12685058221) (lf 12685058221)) (node (lf 1004422578034032798) (lf 8191048005539336503318) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424599)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (node (lf 15503909065) (lf 1103458883646619656) (lf 15503909065) (lf 15503909065)) (node (lf 1908841) (lf 1044949469739286608) (lf 1908841) (lf 1908841)) (lf 918828891312324652))) (node (node (node (lf 13221568645) (lf 94568201568300) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 981884782781349942) (lf 12550774955) (lf 12550774955)) (node (lf 12396576851988690042896) (lf 1103478676869480486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105589)) (node (node (lf 1140957193) (lf 125354527146084) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8043735284817523802176) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8191020978444014092300) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 88520954929301) (lf 7822230229749414133804) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926222913568) (lf 9150548947436481200212) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 7453250302382673575962) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490145)) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 1103463281961631756) (lf 57730333810761) (lf 57730333810761)) (lf 15638241481) (lf 100064887291958))) (node (node (node (lf 1188989885118226438) (lf 963872585039921210) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103915728511141) (lf 8043645209526441345082) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229187940496) (lf 1103512762401538096) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293443)) (node (node (lf 14026940553) (lf 918834384642424860) (lf 14026940553) (lf 14026940553)) (node (lf 12282388647) (lf 136352327729216) (lf 12282388647) (lf 12282388647)) (node (lf 999920078253867162) (lf 792710506137124876) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522869)) (node (node (lf 120407194820755) (lf 7822338316140471222316) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 8412724221582542372950) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 882793493800976416) (lf 6778806309) (lf 6778806309)) (lf 3359091)) (node (node (lf 55528894341157) (lf 954862085505450036) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1103473178103300116) (lf 120410416455883) (lf 120410416455883)) (lf 1648378493358686254) (lf 13422911560)))) (node (node (node (node (lf 286731) (lf 1026943867054456843) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 102266795671606) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 1103469879971020826) (lf 112713566560397) (lf 112713566560397)) (lf 1859763)) (node (node (lf 81000834017453136398098442) (lf 954875281389813836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 9150539925943575281722) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522515988) (lf 675614716802023432) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326223)) (node (node (lf 46732801187861) (lf 12885426204) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1117002667207360584) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 792714904183635988) (lf 123710025195735) (lf 123710025195735)) (lf 3178833)) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1026943868799320160) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 8560199074089963962416) (lf 131407277777123) (lf 131407277777123)) (lf 1245195))) (node (node (node (lf 1409359877) (lf 123155503644700) (lf 1409359877) (lf 1409359877)) (node (lf 1450121) (lf 112162400469046) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 1103503965234642976) (lf 14966989007) (lf 14966989007)) (lf 7986667575)) (node (node (lf 1187979) (lf 14362542166) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 8265042170506912530496) (lf 12953460881) (lf 12953460881)) (node (lf 14967038163) (lf 1044909887320686600) (lf 14967038163) (lf 14967038163)) (lf 3522845)) (node (node (lf 10256777044238822162438) (lf 1026943867054456860) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362559519) (lf 9150593979034708475980) (lf 4362559519) (lf 4362559519)) (node (lf 53332689952801) (lf 765694405930991638) (lf 53332689952801) (lf 53332689952801)) (lf 3277145)) (node (node (lf 10625612834976808796176) (lf 7527109350565335220276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117661570236610) (lf 1103469878763061256) (lf 117661570236610) (lf 117661570236610)) (lf 66527500738633) (lf 1026915282369413164))) (node (node (node (lf 11074183301) (lf 1026919681288339508) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 1008906380545622070) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858317001) (lf 134701315194918) (lf 114912858317001) (lf 114912858317001)) (lf 2007229)) (node (node (lf 2214731785) (lf 918828887084204060) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 954868682575216704) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987481672) (lf 6272586616372495335436) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3260715)) (node (node (lf 10268893321) (lf 7822239236948668891180) (lf 10268893321) (lf 10268893321)) (node (lf 1153027620096835744) (lf 123159530176596) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504023779) (lf 8191237158922709663770) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 3422871587) (lf 8265042163909842763828) (lf 3422871587) (lf 3422871587)) (node (lf 14027399365) (lf 1103473177566429196) (lf 14027399365) (lf 14027399365)) (lf 16040878251) (lf 918836583665713163))) (node (node (node (lf 13490135177) (lf 1116994972370796602) (lf 13490135177) (lf 13490135177)) (node (lf 846773498580123812) (lf 864793391492759610) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5704933443) (lf 1103509465208782916) (lf 5704933443) (lf 5704933443)) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 1116992771199516700) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577388695) (lf 9150503904843137646664) (lf 16577388695) (lf 16577388695)) (node (lf 14832853205) (lf 936825694213242892) (lf 14832853205) (lf 14832853205)) (lf 3162431)) (node (node (lf 981871590588432522) (lf 918828890439909420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 9150611998930776129622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 1044923081460219936) (lf 6778560549) (lf 6778560549)) (lf 3375481)) (node (node (lf 125905692565667) (lf 981883683269722164) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 1103492969312894996) (lf 14698520779) (lf 14698520779)) (lf 16040911055) (lf 1026932874555457612)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 8043645207327418089526) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989769868) (lf 1103492969715548186) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007269)) (node (node (lf 112711552835717) (lf 13691453516) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 8191075019440519381000) (lf 121510330671253) (lf 121510330671253)) (lf 3227927)) (node (node (lf 117110136283283) (lf 1026930672914726940) (lf 117110136283283) (lf 117110136283283)) (node (lf 103366643761306) (lf 8412670172889455689804) (lf 103366643761306) (lf 103366643761306)) (node (lf 123710025162911) (lf 936830092259754004) (lf 123710025162911) (lf 123710025162911)) (lf 3342673)) (node (node (lf 253975) (lf 136350985551916) (lf 253975) (lf 253975)) (node (lf 8412670170696942895236) (lf 1117015861346893920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 936856480538820676) (lf 16577798375) (lf 16577798375)) (lf 116557561364508))) (node (node (node (lf 2483134469) (lf 136349643374620) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881714614408) (lf 116560447045686) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040714443) (lf 1103478676735262756) (lf 16040714443) (lf 16040714443)) (lf 16577781943)) (node (node (lf 1302667) (lf 1026940572009267290) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 7822338327135587500096) (lf 3959857203) (lf 3959857203)) (node (lf 16577650839) (lf 6051198665889813790732) (lf 16577650839) (lf 16577650839)) (lf 3277089)) (node (node (lf 118208171548823) (lf 15301640220) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523358255) (lf 1026932873683042380) (lf 8523358255) (lf 8523358255)) (node (lf 1585320401457250336) (lf 936831191771381782) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490139)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (node (lf 126458200178882) (lf 1103478674856214536) (lf 126458200178882) (lf 126458200178882)) (lf 136904835916005) (lf 864790093830291508))) (node (node (node (lf 73735) (lf 864791194214334518) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 126456051843126) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724066449) (lf 1103478677137915946) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884563640414)) (node (node (lf 5436088337) (lf 819754091852234780) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 981890280339488832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 8191075021639542636556) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244337)) (node (node (lf 10805780617) (lf 102266124582956) (lf 10805780617) (lf 10805780617)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1071941381092212762) (lf 1892579) (lf 1892579)) (lf 3342697)) (node (node (lf 15235063971) (lf 7896125296833490157620) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 1103496267310956556) (lf 14027399305) (lf 14027399305)) (lf 15973761194) (lf 12482723851))) (node (node (node (lf 221195) (lf 963875883574804544) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 900822188511789114) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698586323) (lf 134704133767248) (lf 14698586323) (lf 14698586323)) (lf 3260681)) (node (node (lf 1812127763) (lf 918836583665713180) (lf 1812127763) (lf 1812127763)) (node (lf 12953510041) (lf 954873080621727816) (lf 12953510041) (lf 12953510041)) (node (lf 14832804045) (lf 1071933684510818316) (lf 14832804045) (lf 14832804045)) (lf 3326271)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 14362329174) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 909817290588504100) (lf 128108474179749) (lf 128108474179749)) (lf 3473785)) (node (node (lf 15369281669) (lf 125356405981236) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1103509461987557396) (lf 1679437) (lf 1679437)) (lf 974899) (lf 1008922874092453972)))) (node (node (node (node (lf 1335435) (lf 98966247473180) (lf 1335435) (lf 1335435)) (node (lf 1450151) (lf 864791192469504054) (lf 1450151) (lf 1450151)) (node (lf 5436465227) (lf 1103509462390210586) (lf 5436465227) (lf 5436465227)) (lf 8523817079)) (node (node (lf 253969) (lf 981901277200597076) (lf 253969) (lf 253969)) (node (lf 1369121227842879504) (lf 125356808634426) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002017000365523092) (lf 8781442887394336833544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 810731505810817156) (lf 112158642372636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107381) (lf 8265105227498765598796) (lf 12685107381) (lf 12685107381)) (node (lf 8265145767599913156766) (lf 1071938082557329428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490133)) (node (node (lf 10805829783) (lf 7084369478396991160372) (lf 10805829783) (lf 10805829783)) (node (lf 14430052547) (lf 1117018060370149476) (lf 14430052547) (lf 14430052547)) (node (lf 16577847527) (lf 1044942872669519940) (lf 16577847527) (lf 16577847527)) (lf 229387))) (node (node (node (lf 4630814725) (lf 1008900884732313644) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 117659958689846) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 1103503965503078436) (lf 1712209) (lf 1712209)) (lf 206716307161192)) (node (node (lf 1695903) (lf 1026943870544150624) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 8412634137495366893632) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (lf 3211559)) (node (node (lf 819742003801809042) (lf 126452293746716) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11732696719620588290078) (lf 13691240524) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 123710025113761) (lf 720660608680460314) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 1008894837821472912) (lf 7527136372163099492404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 134699301928968) (lf 44535120437257) (lf 44535120437257)) (lf 16712016103) (lf 918834384642424843))) (node (node (node (lf 1188959098322862084) (lf 864793393237590074) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915728511147) (lf 1116992771602710582) (lf 103915728511147) (lf 103915728511147)) (node (lf 8265082710607389065360) (lf 1103489672657010736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162371)) (node (node (lf 11879456909) (lf 12080021532) (lf 11879456909) (lf 11879456909)) (node (lf 12148056213) (lf 125357211287616) (lf 12148056213) (lf 12148056213)) (node (lf 122610245066955) (lf 8781388846397831544844) (lf 122610245066955) (lf 122610245066955)) (lf 3375413)) (node (node (lf 50029725442067) (lf 9150449846254446313516) (lf 50029725442067) (lf 50029725442067)) (node (lf 1728707) (lf 1117009264277127252) (lf 1728707) (lf 1728707)) (node (lf 1859747) (lf 8191102054232423186464) (lf 1859747) (lf 1859747)) (lf 3285391)) (node (node (lf 12013887651) (lf 918833288486420532) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249731208) (lf 1103512759985618956) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 827437) (lf 954868683447631936))) (node (node (node (lf 1269899) (lf 1116998270905679936) (lf 1269899) (lf 1269899)) (node (lf 401455) (lf 8265060181606887161914) (lf 401455) (lf 401455)) (node (lf 14430134467) (lf 134705073340504) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 14161191059) (lf 1116994970222805020) (lf 14161191059) (lf 14161191059)) (node (lf 1581237) (lf 123158724870216) (lf 1581237) (lf 1581237)) (node (lf 69825498701915) (lf 693635712381304852) (lf 69825498701915) (lf 69825498701915)) (lf 3506497)) (node (node (lf 1279039888305635348) (lf 8412679162496524402732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747322053) (lf 9150593986731289870426) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 999890383050309670) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847)) (node (node (lf 10846928735012479320070) (lf 136351522422836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 1103473178237517846) (lf 5167996997) (lf 5167996997)) (lf 2023669) (lf 1008923973604081750))))) (node (node (node (node (node (lf 286725) (lf 1026940571136852058) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 7527109351664846848054) (lf 12282290339) (lf 12282290339)) (node (lf 5436448781) (lf 134700241453078) (lf 5436448781) (lf 5436448781)) (lf 2023635)) (node (node (lf 80999653353768227677749252) (lf 1008916277895102536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 8043735281518988918842) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 5460866824533992112136) (lf 48933972369429) (lf 48933972369429)) (lf 3244303)) (node (node (lf 14161240211) (lf 981890277923356700) (lf 14161240211) (lf 14161240211)) (node (lf 1116998272919437464) (lf 126457259802696) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 105784551419033653416149022) (lf 747678907909849108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 1117012562812010586) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012188368994) (lf 1071950177185234986) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3441023))) (node (node (node (lf 873787397950750852) (lf 116558433779740) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15637815461) (lf 900819989488533558) (lf 15637815461) (lf 15637815461)) (node (lf 7449862223) (lf 1103492970118201376) (lf 7449862223) (lf 7449862223)) (lf 8523800631)) (node (node (lf 647199) (lf 116558434123860) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 1116994970625966138) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 936823495189987336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391773)) (node (node (lf 1237015) (lf 14362001436) (lf 1237015) (lf 1237015)) (node (lf 864795044787683500) (lf 981896877409255500) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1843297) (lf 720658409657204758) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 1318945) (lf 9150404814656219037748) (lf 1318945) (lf 1318945)) (node (lf 15503843523) (lf 1103463281693196296) (lf 15503843523) (lf 15503843523)) (node (lf 66527500755045) (lf 1071971067906162768) (lf 66527500755045) (lf 66527500755045)) (lf 963864884028997643))) (node (node (node (lf 10000375941) (lf 837768496938434612) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 8412724203990356328502) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396644407632502292496) (lf 1103489671985922086) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105565)) (node (node (lf 2214731789) (lf 15436284006) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8265096213702441074752) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 8559955859918876213260) (lf 66526426865737) (lf 66526426865737)) (lf 3162411)) (node (node (lf 10268893333) (lf 7896017206044386557996) (lf 10268893333) (lf 10268893333)) (node (lf 106115557105825) (lf 119860995244116) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214430625952) (lf 765696604954247194) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3514795)) (node (node (lf 2617548835) (lf 9150449850652492824628) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1103466580496564236) (lf 48933703852041) (lf 48933703852041)) (lf 16712016073) (lf 864793392365174842))) (node (node (node (lf 10268778629) (lf 1008908581313708090) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 8412580091001303466042) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1103496271069052996) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 11879587985) (lf 1008906378532012060) (lf 11879587985) (lf 11879587985)) (node (lf 12282388631) (lf 12885934144) (lf 12282388631) (lf 12282388631)) (node (lf 999920078253801626) (lf 7674755338759085572108) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359035)) (node (node (lf 120409073901723) (lf 8043699245025388494892) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505183301) (lf 123159664394326) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 8191237162221244547104) (lf 7047258181) (lf 7047258181)) (lf 3391859)) (node (node (lf 10773348923200854310916) (lf 117659824472116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893214411) (lf 1103475377126588436) (lf 13893214411) (lf 13893214411)) (lf 1648386740299874350) (lf 109959619084299)))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 9150422830154240180278) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 1103472078994309146) (lf 114912724033677) (lf 114912724033677)) (lf 1728691)) (node (node (lf 95117487743109) (lf 963882480644571212) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 954865384040333370) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 7453178234893030866952) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195157)) (node (node (lf 10182981046450943836164) (lf 1116998268757737500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 7896161338824648720460) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 882786896731209748) (lf 123710025195727) (lf 123710025195727)) (lf 3211601)) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 126458870415456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257891) (lf 936845485422542896) (lf 15638257891) (lf 15638257891)) (lf 102263909990428))) (node (node (node (lf 2483101701) (lf 125354526933020) (lf 2483101701) (lf 2483101701)) (node (lf 1908913) (lf 9150503894947532996662) (lf 1908913) (lf 1908913)) (node (lf 16040730831) (lf 1103509462792863776) (lf 16040730831) (lf 16040730831)) (lf 16712130791)) (node (node (lf 1302673) (lf 1117010365533585494) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 8412616123096857378880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134423) (lf 5534689831825006821388) (lf 14430134423) (lf 14430134423)) (lf 3178785)) (node (node (lf 10256777044239291965446) (lf 1035951066443415580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523358267) (lf 1008918475173527628) (lf 8523358267) (lf 8523358267)) (node (lf 53332287299617) (lf 792716003695263766) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 10625756950164884652048) (lf 7822257255745224917044) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457663258818) (lf 1103472077786349576) (lf 126457663258818) (lf 126457663258818)) (lf 1621353597059760200) (lf 11543085067))) (node (node (node (lf 13221666949) (lf 12080840756) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 125356540198966) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 1103503965637296166) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 3288473609) (lf 954857684640038940) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 8412697187890150195264) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 88520954912905) (lf 8264961094718503436332) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 909811793030365210) (lf 1876195) (lf 1876195)) (lf 3457383)) (node (node (lf 11208532131) (lf 8412616116499787612212) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1103475376589717516) (lf 15638012101) (lf 15638012101)) (lf 16040681643) (lf 918836587893719098))) (node (node (node (lf 900803498022609028) (lf 102264782962746) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 792728653582860428) (lf 7822320309438543102010) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 1103512763743715396) (lf 5704933395) (lf 5704933395)) (lf 3178761)) (node (node (lf 1204243) (lf 100064014286876) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 8265096218100487585864) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853197) (lf 8781587004781436207116) (lf 14832853197) (lf 14832853197)) (lf 3244351)) (node (node (lf 981886983952621706) (lf 7896161321232462676012) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 97926681079912863791333380) (lf 1026938371241181270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134550210374361710628) (lf 1071944679627096096) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408249)) (node (node (lf 11611185285) (lf 123157382692916) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 1103496267847827476) (lf 14698537163) (lf 14698537163)) (lf 16040911023) (lf 13690830859)))) (node (node (node (node (lf 1335429) (lf 16643981319) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 8412580088802280210486) (lf 1368229) (lf 1368229)) (node (lf 990904631520952460) (lf 1103496268250480666) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007253)) (node (node (lf 774698310208405636) (lf 1117004867975446604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953480082866342) (lf 9150566947541339553850) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098999269653364932) (lf 738665111585325064) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277079)) (node (node (lf 117108257235077) (lf 13422362652) (lf 117108257235077) (lf 117108257235077)) (node (lf 846779546229620890) (lf 116561923440716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245099727) (lf 8191291198819703324692) (lf 122610245099727) (lf 122610245099727)) (lf 3375445)) (node (node (lf 6375596055) (lf 11543756844) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 126459138850916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 8191291225207982391364) (lf 15638257831) (lf 15638257831)) (lf 123151744991239))) (node (node (node (lf 4630618117) (lf 10201579548) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 1103489671851704356) (lf 1827023) (lf 1827023)) (lf 16577650871)) (node (node (lf 1433739) (lf 14630977626) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 7896125303430559924288) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553951382) (lf 6124985642184786214924) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 118209782161559) (lf 1117018059967332380) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523358239) (lf 126457528238156) (lf 8523358239) (lf 8523358239)) (node (lf 1585320401054597152) (lf 999881586957287446) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539291)) (node (node (lf 123705863905425) (lf 9150422829054728552500) (lf 123705863905425) (lf 123705863905425)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (lf 128108608659657) (lf 12080021511))) (node (node (node (lf 188423) (lf 900819991233364022) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1035927978309894198) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 1103489672254357546) (lf 123709085556881) (lf 123709085556881)) (lf 17249018081)) (node (node (lf 5436219409) (lf 837768490630152220) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 8412724209487914467392) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224209946) (lf 6272631652368769122316) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260721)) (node (node (lf 720660063086346376) (lf 7527136367765052981292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 126458065109076) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 738678305724858400) (lf 15504007363) (lf 15504007363)) (lf 3162479)) (node (node (lf 11476983971) (lf 8043699249423435006004) (lf 11476983971) (lf 11476983971)) (node (lf 15638012041) (lf 134699570364428) (lf 15638012041) (lf 15638012041)) (lf 15973564586) (lf 12483387450))) (node (node (node (lf 352267) (lf 981890282084319296) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 7822338323837052616762) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1103503968455868496) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 10134659219) (lf 954865381221548060) (lf 10134659219) (lf 10134659219)) (node (lf 1499289) (lf 117661166649416) (lf 1499289) (lf 1499289)) (node (lf 1826911) (lf 675621313871790100) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 18143888236557) (lf 9150539918246993887276) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1117010363788755030) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099005867797004484) (lf 999889283538681892) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3506553)) (node (node (lf 125905692565637) (lf 9150611980239078457396) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1103512760522489876) (lf 44535388921925) (lf 44535388921925)) (lf 811059) (lf 14227767307)))) (node (node (node (node (lf 1597579) (lf 102264782405660) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 7822320307239519846454) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 1103472079396962336) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 647185) (lf 1008922874964869204) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1026922978078392378) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653250196) (lf 7674728314962298044424) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195163)) (node (node (lf 954862087250813074) (lf 963886874261880860) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685107373) (lf 117661435084876) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708973726) (lf 5903651740395191353366) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3539285)) (node (node (lf 14966595743) (lf 7822239241346715402292) (lf 14966595743) (lf 14966595743)) (node (lf 15503794371) (lf 136354877866086) (lf 15503794371) (lf 15503794371)) (node (lf 16040911015) (lf 1071964470836396100) (lf 16040911015) (lf 16040911015)) (lf 819749693805658123))) (node (node (node (lf 9463472261) (lf 1026915283241828396) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 9150548930943806783542) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412361) (lf 1103509463061299236) (lf 53331750412361) (lf 53331750412361)) (lf 206716307161176)) (node (node (lf 1695919) (lf 15033630816) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 8486421113790339317824) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (lf 3227943)) (node (node (lf 963857191877664914) (lf 16643981340) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11732696716321784971294) (lf 1117004866230616140) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 1153045214564942032) (lf 7453223280784909303834) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342687)) (node (node (lf 1008911880453079192) (lf 7822284277342989189172) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57730333745221) (lf 1103503963624030216) (lf 57730333745221) (lf 57730333745221)) (lf 15638257865) (lf 1026920777309929483))) (node (node (node (lf 9740205138888510980100) (lf 900822190256619578) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 7379562422871689527354) (lf 97318390292621) (lf 97318390292621)) (node (lf 941365585509941392) (lf 1103496269726875696) (lf 941365585509941392) (lf 941365585509941392)) (lf 3187075)) (node (node (lf 14026940557) (lf 837769590141796380) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 9150611986836148224064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 747674509863337996) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 50031738724379) (lf 8265042159511796252716) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859779) (lf 8412697199984778100822) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 765699903489130528) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 15235113123) (lf 8265096207105371308084) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (lf 630829) (lf 1026926277485690944))) (node (node (node (lf 1400971) (lf 105563317846080) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 134705744511064) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 10403111059) (lf 102263037575196) (lf 10403111059) (lf 10403111059)) (node (lf 1482905) (lf 1008916276150272072) (lf 1482905) (lf 1482905)) (node (lf 53332690001999) (lf 7674566191972782178324) (lf 53332690001999) (lf 53332690001999)) (lf 3522881)) (node (node (lf 1279039888305635340) (lf 117659287601196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 125358956118106) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099005867796758692) (lf 1044926379995103270) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3416479)) (node (node (lf 10847144907794593103878) (lf 12080627764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 1103475377260806166) (lf 42336231399437) (lf 42336231399437)) (lf 2007267) (lf 14362001419))))) (node (node (node (node (node (lf 286727) (lf 14630469643) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 7822257256844736544822) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 1103503964563554326) (lf 114912724082885) (lf 114912724082885)) (lf 2023603)) (node (node (lf 81000833945388945089052676) (lf 13423018056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 909359) (lf 8265096210403906191418) (lf 909359) (lf 909359)) (node (lf 48933972254741) (lf 630578720528236552) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 1008911876090232860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 7453250299084138692628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244363)) (node (node (lf 2214846487) (lf 9150593961442522431532) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 125359358771296) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 882802289893998640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506559))) (node (node (node (lf 1089541) (lf 117657945423900) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 7822338321638029361206) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 1103496268653133856) (lf 14027448523) (lf 14027448523)) (lf 7986798679)) (node (node (lf 647215) (lf 1008923974476496982) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 7822320312737077985344) (lf 12953460909) (lf 12953460909)) (node (lf 12618104419557713788950) (lf 8560226073697495678984) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3440925)) (node (node (lf 10256632915856606773254) (lf 1117010363385823260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362559543) (lf 8412724216084984234060) (lf 4362559543) (lf 4362559543)) (node (lf 53332690018385) (lf 738672808166719510) (lf 53332690018385) (lf 53332690018385)) (lf 3178841)) (node (node (lf 35736342749213) (lf 819754096684089396) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503909059) (lf 1103464381204840456) (lf 15503909059) (lf 15503909059)) (lf 57731273498697) (lf 981879282806915083))) (node (node (node (lf 11074117765) (lf 864790094702706740) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 123157516910646) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632502259728) (lf 1103492970520854566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105533)) (node (node (lf 3288473613) (lf 16644243576) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 8781316788803793485836) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 88520954929289) (lf 98967589650476) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953460897) (lf 981901275455766612) (lf 12953460897) (lf 12953460897)) (node (lf 1859683) (lf 7453277323980437848090) (lf 1859683) (lf 1859683)) (lf 3539297)) (node (node (lf 2885984291) (lf 864790092957876276) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 1103469879031496716) (lf 57729796874249) (lf 57729796874249)) (lf 1117020816129425608) (lf 900822189384204346))) (node (node (node (lf 13490004101) (lf 1026922979823222842) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511117) (lf 105565599039546) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 134703328460868) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 14027071633) (lf 1026920777309929500) (lf 14027071633) (lf 14027071633)) (node (lf 12282290327) (lf 1116998269160849472) (lf 12282290327) (lf 12282290327)) (node (lf 990912328639266970) (lf 909804096448970764) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391803)) (node (node (lf 120409073868947) (lf 8265060173910305767468) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 9150593984532266614870) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 909815091565248544) (lf 7047258149) (lf 7047258149)) (lf 3424627)) (node (node (lf 11611185315) (lf 9150548929844295155764) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (lf 13503584176538181550126) (lf 981896874993221643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015862219309152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 7527136373262611120182) (lf 127005875298467) (lf 127005875298467)) (node (lf 990906280989769924) (lf 1103478676064174106) (lf 990906280989769924) (lf 990906280989769924)) (lf 1108019663920054450)) (node (node (lf 112709673787525) (lf 1008918476918358092) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 693629115311538184) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162391)) (node (node (lf 10182981059645083369476) (lf 105561572507676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103366643826858) (lf 8043735291414593568844) (lf 103366643826858) (lf 103366643826858)) (node (lf 123710025195679) (lf 7674755343157132083220) (lf 123710025195679) (lf 123710025195679)) (lf 3244369)) (node (node (lf 253979) (lf 1026915281496997932) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 136354475212896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726957799) (lf 999895880608448560) (lf 135805726957799) (lf 135805726957799)) (lf 109960491499548))) (node (node (node (lf 4630585349) (lf 126454038577180) (lf 4630585349) (lf 4630585349)) (node (lf 15637815433) (lf 918834387998048310) (lf 15637815433) (lf 15637815433)) (node (lf 1695947) (lf 1103473179177041956) (lf 1695947) (lf 1695947)) (lf 16712130775)) (node (node (lf 1433745) (lf 117657945751638) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 5682263784414951669772) (lf 16577716439) (lf 16577716439)) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 123153758814236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362526767) (lf 125358016593996) (lf 4362526767) (lf 4362526767)) (node (lf 1585320401457315920) (lf 882787996242837526) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 10625756967207516225564) (lf 8043618184630142189620) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 126458200129730) (lf 1103473177297993736) (lf 126458200129730) (lf 126458200129730)) (lf 13282196222757368004680) (lf 94566456066059))) (node (node (node (lf 13221798021) (lf 98966248079412) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 9150611981338590085174) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 1103509463195516966) (lf 123709085573321) (lf 123709085573321)) (lf 140753864720572)) (node (node (lf 5435957257) (lf 11543085084) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856932) (lf 119859653066816) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 693631314334793740) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 10805780629) (lf 100067101294636) (lf 10805780629) (lf 10805780629)) (node (lf 5033730115) (lf 1008922873220038740) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 936833390794637338) (lf 15369789635) (lf 15369789635)) (lf 3228009)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1103478675124649996) (lf 13490495625) (lf 13490495625)) (lf 15235375275) (lf 1026922978950807610))) (node (node (node (lf 1138699) (lf 918839887301017664) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 8265042167208377647162) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107619411) (lf 134703731114058) (lf 6107619411) (lf 6107619411)) (lf 3211529)) (node (node (lf 1543675923) (lf 864793387331960860) (lf 1543675923) (lf 1543675923)) (node (lf 1499317) (lf 8412670170690432434248) (lf 1499317) (lf 1499317)) (node (lf 15101305045) (lf 999876089399148556) (lf 15101305045) (lf 15101305045)) (lf 3277119)) (node (node (lf 981886983751221386) (lf 8265096202707324796972) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115943859833552900) (lf 126458199326806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474425541) (lf 7453250307880231714852) (lf 128108474425541) (lf 128108474425541)) (lf 3424633)) (node (node (lf 15369347237) (lf 9150593965840568942644) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 134700107235348) (lf 14698504387) (lf 14698504387)) (lf 131407076245678) (lf 112158642372619)))) (node (node (node (node (lf 1597573) (lf 16643981323) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 105565330604086) (lf 11208532105) (lf 11208532105)) (node (lf 990906280989720716) (lf 134700509888538) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007221)) (node (node (lf 918813498284261508) (lf 112160387612748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 765686709349597192) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293463)) (node (node (lf 117110136316053) (lf 13690830876) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816283967642) (lf 9150539935839179931724) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245099679) (lf 999880487445659668) (lf 122610245099679) (lf 122610245099679)) (lf 3391829)) (node (node (lf 778271) (lf 1116987274044571692) (lf 778271) (lf 778271)) (node (lf 8412670172896167501956) (lf 136354743648356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911075) (lf 8560226106682844512324) (lf 16040911075) (lf 16040911075)) (lf 125351036682251))) (node (node (node (lf 2483200005) (lf 918828892184739884) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 954863185017077814) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 1103496268921569316) (lf 1958095) (lf 1958095)) (lf 2039929)) (node (node (lf 1695883) (lf 1117012564556841050) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 8043699256020504772672) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 6272559594774731063308) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)) (node (node (lf 118209782145171) (lf 125352782102556) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523309111) (lf 1035940072937799756) (lf 8523309111) (lf 8523309111)) (node (lf 123710025212113) (lf 1044917583902081046) (lf 123710025212113) (lf 123710025212113)) (lf 3162463)) (node (node (lf 123708011454617) (lf 837768495193604148) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852101) (lf 1103492968507588616) (lf 48933703852101) (lf 48933703852101)) (lf 15638257893) (lf 12080021515))) (node (node (node (lf 319495) (lf 12215058486) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 136351656640566) (lf 3288703013) (lf 3288703013)) (node (lf 123709085524113) (lf 134701583630378) (lf 123709085524113) (lf 123709085524113)) (lf 17248821441)) (node (node (lf 9731940489) (lf 864790088797028380) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 123158187999296) (lf 12148170901) (lf 12148170901)) (node (lf 1558295504352788506) (lf 7453223273088327909388) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 1269787) (lf 8265006130714777223212) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 136353669906516) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 8191093047033168429088) (lf 15504007331) (lf 15504007331)) (lf 3244399)) (node (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 1103503963892465676) (lf 114912455598217) (lf 114912455598217)) (lf 15168258218) (lf 1116994971498381370))) (node (node (node (lf 614411) (lf 1026926278358106176) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 7896125300132025040954) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1103509466014089296) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 10403094675) (lf 1026922976333217820) (lf 10403094675) (lf 10403094675)) (node (lf 2039991) (lf 119860189937736) (lf 2039991) (lf 2039991)) (node (lf 53332690034775) (lf 5903651739295679725588) (lf 53332690034775) (lf 53332690034775)) (lf 3408193)) (node (node (lf 15944730714125) (lf 954857687458938924) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 8412724223781565628506) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867797004452) (lf 765703202024013862) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539321)) (node (node (lf 8412526040113556504708) (lf 1026919679543509044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448843) (lf 1103469879702585366) (lf 5436448843) (lf 5436448843)) (lf 679987) (lf 1117009265149542484)))) (node (node (node (node (lf 1335443) (lf 105563317338140) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 8265042165009354391606) (lf 1368201) (lf 1368201)) (node (lf 7449747535) (lf 1103473178908606496) (lf 7449747535) (lf 7449747535)) (lf 8121147479)) (node (node (lf 253963) (lf 1026937273474383956) (lf 253963) (lf 253963)) (node (lf 1369129474381430800) (lf 1035930177333149754) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1761367) (lf 882780299661443080) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 7822230218758660702340) (lf 14227767324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559221) (lf 9150548943038434689100) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708908190) (lf 7453178242589612261398) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 10671579287) (lf 8043600170231632674868) (lf 10671579287) (lf 10671579287)) (node (lf 14430101705) (lf 15436071014) (lf 14430101705) (lf 14430101705)) (node (lf 16577781927) (lf 936859779073704010) (lf 16577781927) (lf 16577781927)) (lf 900814488306286603))) (node (node (node (lf 10000343173) (lf 11543969836) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 963870384271835190) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 1103512761596231716) (lf 53331750395977) (lf 53331750395977)) (lf 206716307046488)) (node (node (lf 927837191354318986) (lf 1117015863091724384) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12550856883) (lf 112163071557696) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 7674512144379207122956) (lf 66526426882121) (lf 66526426882121)) (lf 3260711)) (node (node (lf 963870386419859607) (lf 1032220) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1581121) (lf 8412679184486756958292) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 738675007189975066) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408225)) (node (node (lf 1008911880453079184) (lf 8043645206227906461748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166948361) (lf 1103509461182251016) (lf 48933166948361) (lf 48933166948361)) (lf 136904835899593) (lf 12214255627))) (node (node (node (lf 9740205138888510980100) (lf 918836588766134330) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 7527136375461634375738) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 134701986283568) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195139)) (node (node (lf 10805715081) (lf 864791188308672540) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1026926276613275712) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 765688908372852748) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 7047258211) (lf 792721501253402656) (lf 7047258211) (lf 7047258211)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1103469879568367636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1957999) (lf 12885426187))) (node (node (node (lf 1663115) (lf 954873082366558280) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 9150503897146556252218) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 134706147213400) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 12013723795) (lf 900825483422728220) (lf 12013723795) (lf 12013723795)) (node (lf 1581209) (lf 8486529204579442917448) (lf 1581209) (lf 1581209)) (node (lf 69825498701911) (lf 720657310145576980) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 8412697176895033917484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 1026940570264436826) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 792726998811541546) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 10847144912192639614982) (lf 1116991672091082804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996941) (lf 1103478675795738646) (lf 5167996941) (lf 5167996941)) (lf 2007251) (lf 1117010364661170262))))))
set_option maxRecDepth 524288 in
private def p27837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125630a84948937185424d4db380f636ca0b5c07b02d505a603d816882df01ec0b74ddd86b23772362c6c504713a8e0cd8f0080b73a8c02d4f01829204ea77fc19b02863922031c52d078a018a77ec559004939ce0668e729df7066c0a3813a9cbb18bc320429d84f6034414e46c79cba1b1a77cc07306120a0c0e4823b0d271b243b486931d3b063c02b82e11d390a761a0829c9def014c02d4e398a3e1484378c47909cd1af639d86f0867b0a0c0c783091c720cf435e87690dd91c2637a87088d371de434d46c180e2031c12a80330109198e00786630d813bd607781269de700841ca4ef183363bbe173813a9ddb066c05f4eeb80460e521ebc04307ad1a1e19b8a1683fb015c0fe40a98d0e02a2774c05705c2394a773c0e91c7d3b960748ed49cdb39b404442a5854a02fa0d5c34103553b8e15480be9dc308b42d04edf829206e276ec437017d3b6e0dc85409d2b3a540d84e539ca602a276cc27f1c713b5e07486808e0b1dec382468180fa0a2405f405f80a602a434087790cda017c0028e3a8a1319442844ed5885602fa72ac0a91caa04a2769c28b017d018e0318e7f03613b4621585229c8f0b847234ecf87e6110a766c07f084e03a405f4ecb80520222764c5250a0d1a2605486890e761d742f34ec78e16110a75dc0531d751a2e34580a89d8b194419e4ec381521a043bc866d00bd3b0602981289d7f14ac6e74ebd8d0202a275dc00500bd38ee71d81fc8ecb1df43b285f89d63014c7584eb98ce21b4a75bc35107553ad60658eb380a6018a758c02d00b53abe06582791c8d3ab60298e509d57014c01783c100b93aa61a0829e9cc314ac2234e4780a6398439d86c103f600340028e469cc3014c33a86971cc1394e72982008ddf1d6c3774ea79cae1a7a366c73b0d991c0e3b487029cdb39b405446838d0602a26e7c0a9088e373c3404ea58df20d0a751ce7f03553a8602980c3010a017474fc6710cf93a760798126846f0c2411b4e9b88de13dc2694e9989ee2e2a74bc075046d1b9e3be86e69d2b395c35846f98ede1be2333c6670e25198e39d86628cd319a438d446388c614c2749c61b0c751cbe3be872e9d230f4422e476f8ee21dba747c68901511c5e3be87169be70acc16846c58d8a37cc14c4e8d81b206e2745ce23059d3a2615982ce9d0f0364719468d8d1a1dec3374e85885a02fa734c0d71cd13a0e3bc86c49d031da435e4e7f8d6219c63b486709ce7015c7394e7d80aa02a472a812e8cbb02a4340865d0d9e0a7a372c7810dc939ee1e7806c9cf3388c31d4e7785ea06e273ac6c71cba0a6a0a6c03f029939ce015805a9c4b389431d467b8ef619ea738c77b0d8d394e72986bc9ccb015c7324e6f80f2037404a4e6d8d021de433c4e6b818e095414d4e6980f200f404a46678152199c34546858d0a02a2733c665053539960e481fc9cc702a4340865d0d9e0a6a730c05b0006049a72fc67b1cbb1dec3684e5b80fe109c05f4e599caa02a236bc6d70151395e3b486929cab1a4c729c7690d091b5e3438de9024d199633286d69c6701e4719468f8ef21a3a728c05b1c6b02a471a866c8d431d6c3504e4387960e4235cce430d71393e0c681269c9b1de435c469d8ef61a72725c0a90d3a1dec3414e4981ea04ea34ac6950eb61afa723c12700b639163478e438ef219b2720c77b0d1938fe21480be9c7b19943604e3b8d8202a4332868882db01ec0b64e39839207ea71bc29901521b3c71ac7790d0138ce022809482e301ec0b84e0f8c2a0dec279849483b3383c37241d783ae07643074e318c2216e43204e2f89161dfe38d863d0cd319a43ba466b8cd61dfa716c4050a6538ae30e85a90c7138a60ae817a9c4f1c6c15986690dc20b42712c2d11c471db436ec77d0db938863b6863c8cd719ac3b5863c9c3f189c2514e1d82120b4270dc5f705a1386630d863c9c2f37840124e158e32122a709c46909a5384638b877d0e7d383e3c086da9c1b0ac41684e0b89da193a3b3c7670bf11c663b887189c131c54396c7810e59381e25187150e3f1e0438f4e058d4e1b7e3b886de9c0713b41f5840e9c0318e46ffc52f08c71dbc3b8874088b3116405884628aeb184c2ba4dfd897237ee23384889bf312c425581068a730d6429c4df7828603d408d4df585361ae46f9c7790d9d37c618e83149bdf02b4058851e8a3710d40d184b10a351bae3bc86ea9bdb0c843274deb875a18c41d5414d81be05340364de98eb61a526f3c42f0b270eb42c685930c1d37960ce851e9bc702dc0124de183a2074c3074ddf8c6210bc1d64ddd885e0eaa6edc0df0336051c0dc4dd989e2104a6ebc6030c1212d26eac4fb0a651cde3bc8736838313c420b41bd838202b40de495b92b60c745344dd38a7610ac2304dd181ca0ab26e7c7790e15373614685ee8a7301fc21783f08a6f14e429b864e9b9712d43188dc89b8701fc1a98dc29b9310a41e5851d86a20eb228cc51d017614626dfc4291b7d371e0ce853b0856147a6e2c42907a60eb21ebc0e307ae01b26e1c407084e0fc26e0c42907a60eaa6dfc3d308c136f60ea824a8e931df43a44dbb8bfe13c43274db98b3a36aa6dbc44f08ae02fa6dac7810efd36ce082816a9b6336c45a584bb16c936c625e84c3168136be310863c9b5b11d423b80249b57075414782109b5313dc6d3c46f09a1) (q (ReplayFast.packedGroup 6 0x3fae0bb8cd08f9f1f342ec87ce9fd3391409341dd83b60774307473f8e5e1cfc2984fe780ea09dc747465b80ae071432d4f3986a23ce27f2c0f31ca93f8e03b84210e893f8614181970d092c3e24383f5161d3f7e29385069acb3f7c293852d1ac93f7e6cc852b1ac53f76072819d017d3f6e21b83b09fb310a422e4fd7839e092a7eac04100d92c162d58b049fa7176c5cc4fd18b5216945804fcf972e176c4c94ced87f20fd465d4ce981ce036465f4ce599d233b42118ce499d3106c6744fcd8096047a7e5c59d04213f26067841b1ca93c1e01c8f069f8f033477b410d877e121c086805c8d1b03bc0798cae821b1a340864ea7869e197c3374e5580aa39520afc18d02be3a9c0944fc5809e009274bc5550c66183a363c27705321b1c74b423984ee071c12782389f87067c07e81409f6310bc7d84e59830e39640964fc189de12527dfc47909c5048e07b8168823b048c009811c9f7b0df42ba4fbb86be12227dcc4950c1215d27dbc4731c1d3ed623984949f67037422f4fb186b20eb21cbc5c10c810e361c68017072d3ebe1a9838e9f5b13ec2984fab89d611cc24b4f5587d63d527d4c4670e2e12227d3c47309353e76276861b0a9a0fac2708f9d0ba13e961c2849a9f4711c424c4fa189fe12f42984f9f8cae14f27cec5df09ea194a7cdc471092d0c7e18f864e9f330e142bd4f978ab600927cac6df1be53e4e1218df09c5f12ec7174f918a9a17427c7c4ed07d613827c6c635026a12d27c5c3810ae93e262a880249f0f13ec26a4f8580d60f6a70ace150e611d0639f87410e2e1dbc24585f10c793e0e2a8854f00493e0623984e09eff0c743274f7d821605fa7bdc2430ba53de62a685769eef090c1874f7585660c2a0bec07300e206a40be4f739d361cc43b7863c9ee311a426b4f6f80ee108c3a24f6d80f2036405f4f6b89da139a7b4c049012d348e0c9818f032e348a760c0e71d81326e13d828719353b560ce80e71da902160bc80849ecf09ec1a083389ecb00bc06683c100b93d8e2a985d09ec309ec1a08e8f0d7a0ce27afc0c707fa00d40444f5d807a025a6d9c51508f213822a1c19f01fa05a226ec4dd1b6514fe2a186450a7d3c760428f1d0359016e1a0818900b53d6e09e8f5985ea05027abc19305c2049a7aac47909d2142c2704f5381ee06640b44f1586a212c478a4f5182d205b408284e09cdb093c7364f4f8cda01727a6c4a1025d3d2e016805c9dfb156c77e45978b2e166c3074f49817206e21adc35d06b6183a74ec6b903f90d261708e9d0d2a07ea1a2c349068a193a7a3c42907591d8e17087629e8b11c424a4f438afe37127a0c46909a13cfe0e28eb11e7b1ae40fd4f3b886a0eca79cc3cd075933a620f8ce89e6f036c7194e9f80ba3a7c0434f358e26111a799c04b01ea0b6c798c14502353b7e0cd83471dbd3cbe2a685748ec7015c3b186971c7a393a796c14303713cae06180291ded3ca6279864e9e4f0c240c7815e9bcf071c11c8de703c93c962f78f238aa6175a790c4711c1d3c7e0d680871e3b19ec3574f1b8a9a175a78cc69504013c5e1e2852d1d6639fe73f81ac9e2b10d41d54f1389e6125a788c42907553c3e77881fc9e1b008c1c84f0b87923aca784c3c51d653b1e3a28ec69e0f121c0864f0585720b1c08d4f038bae15342ad81f69e030d441d94ef58ce2017228ec4370a39394e06683c51ca53bc624f857f07653b6630b861106093b2e2fc86da9d8314ec0df4ebd88520eca757c0fb1c1d3aa61a883cd0725398613b8e609c77021471d867c9d430d441c84e7586a20e4a362c075049e071c3624e6d84ee071c730ce7504710d5e1ab83550c1d397677b8e451c61394e20f84429c7719c477b4de78d6e1b226edc0c704f2071412a81fb1c9a1b3c14c833f1bb5018e02980628d8b09dc3624ddf80e239b23c0c0571c751df602b8e528ef7377c25a477986b2379a19ec057067908de03a82368ee31074730476984f63aa2284c4250a111d9e0388ea08ec7061c77a4761830e3b023afc1871d5d1d760388eca80c3014c030405d80a601720afc07302bd07ee02b81fa811301c4044423980ea08e20b0c07302c10216038808487c301dc1f041ff80ae07fa101c0570405080602b8200825f0154097412980aa04a2095c055025504b602a812c824f015409343df80ee0f7a043c071010d022e038808a847701d411d475b8c2239723aac1491de11d4e3b887668e471dc439146a58efa1a923a7c7690e9d1ca63b487288d6f1da435b47458ef23af232dc7790cb51bfe3bc87548dfb1bfc37e46e98dfe1ba2371c6ff0dc51aae37f86aa8e871d143a147338e8a1cca392c7450e491c6e3a2871a8d531d14354474d8ec21d322fcc7810bf11d2e3c0874a8deb1bd43af47518dea1d4a39ec6f50e791c4e37a87128e771cec3ae47398e761d42395c75b0e711c063ad872a8d671d6c359465f8ef6197a35ac77b0e0119863bd86b48bf31d8c2fc400f8cc2003a32fc65f001d196e32d800e80b7032c029805a9c9f015c76c4e3181e60154727462d8c5a38c26dfc0e31b7d374e0738dd287e301fc1f8409980f202622bbc6130aed0b7630b82dc849701f41254dbd80fa36f2320c6110c81125e30a8496812f01e404b409580f202522bec6130af915e630985788af7184c2bd449d8c2a127224cc6150931) (ReplayFast.packedGroup 6 0xd4c0268390a28315440f48576966f186c30e8b36a27f18c430750af8c6642ba89ec157062144ee02783929c430ac43b28e209ff73fec247513989fe194a3a5c74b0ed518a615886290bf13e262be857707123e2289bc46709fe128a89ac1e31d173a2c6d7511d8c3a4472899c047013144c615882cea25f12ec2618b62a25b10cc05f512b898644a608590fca24f011c04b5125898643f2891c4270a7943f67fe90fca243042c7fe90f0a23f12040b384e2a23b169431d511b9c3612325b5cb89096e2daa88cc3691bf53a2e1588e8aa22f37cc16882b1141144560d488baa1c30c8487050f1a1e218f2711ce230c7d444e28184d0a22316ac4e7510f8b5624525aec4ff16b9443607b811a9ea73d4c2a0510b82ba3dd2229c453017d3a96752863ca2131e1c3295107821644166f990d59c463a4a3c2d0d50f092bee26184c515f5440e1be900aa203067c87fc0fd02d543f631e8d018eda1b7438b8d00a1f717dc24550f99d1618fa87bc5c1219543d638d84c1091543ce0858834a1e341543b650ef88d24042876c025058e43ae23e860ea1d3042c40f50e781aa3b1a37cc3430df218ea717c4671c5d4396261848e83b33dd40ec8e88a1c70d9c6fe50e1854e09ca86fc4510a7938be0858e2ea1bb16dc2bb4e2f8c3e38ba86dc45306fe105a82dd05b1b5d43661c490d783ea15ea86ac76f1d25434e49e810b16ad43460cc80bea19f1b7c7064e5980aa3962866c1ef0af5432e0f7857ca19307bc2bb50c7835205ea862c06b02a9430e07b81209b2b06a45714d65897a22626b0d0c30a4e14b46154d019c36122a67eccfd0a4e14b46b284871a0133f667e8d950a523582861cc290a5631ea68ac4c10986274267ec4871a2a14a467e503b819e40ea78ec0c51e393c5e0678f1680c7033c0314f1f818a3c7a860c4791f1942fe06a829e9fc3015c7f050a9819606b27efc41d1fbd0d261418348a0e700cc839507f80ae41fa818c1912061405e2769016a03b185480e4f4d832a3d32582c5a516093f660748fd882bf03cc0af40858062021211bc281046d1dc606987708ed303443b44509832e14223b3c0290ecd427620d90a889bf068426f50938342424a83ec0db21393f2e018907c8287066c0a14edf85263f2a760c19d1d811d760728ede8637030c3ae42b985720c6a26ec1a109b936f61478dbca17b011c0fb50bb80e601d47ba50b9887242de14880bea16b188c329431b86360c3a859c0f5002600841c990530721423616785f70911016e015805aa053093c14e4feb839240a27e8c04b02412c0e4128821098a20ca577d08d1fd634ea4e6c4ef092d244e4e68aef0216244a57fcb031fa22bfa71dc0291c7542c634a812c9ebb071414181fa81af035c7ae41238342048a064c0c9083e377a857c60f06ae42b62ab8024a1570d4478850a9869e0fd41ef50a78b2240da71dc0c31c753cb60cd80d91e59137e21884df0a3d42962ac83e90ba13f1e0158fc6a147073410850a1848609aa84fc27b01aa373a84ec25d2137012404a41bb837637b40dc50598a92169482c863a8d6f19f435b81e4a13313cc24d509788d21222335c66b0ca53c7e0188f1ea12b1aec0fe509389be05aa848c49f0ec1423e1838168a11b05e40b98ccea117095c0f250899f560e3a843c195024d419e13c9066a10b064c82b508389da104a83ec17920f9420612f8094a0ff01d40e4865ea0fb0314043507b8c6a0bb278fc1791e3d41e6304849aa0ef0b843af50758cda3bda839c255011141c6282873d0d31199e3338444a0df07140fd46698cd218fa836c61f0c7941ae0d48534a0d307243c04e6584fe3992833c1931c8d419633086d0a0c709547315061830e06c282fc62120bb39e47065005a00a37ca73fce7f1d61416e3b686dd1c1941662fc876aa0af0a0c72350558dba0b52829c4f31f35414631f86691bf93e9623884f31f49413e30d8652a09b0fac2e8504b85c20a0c72c503f838a40fa7f2c18d1fc9412636e82ce8f571eac31f504786da1ad43374ecb9d960b3a822ceb90535410e1018695025d410636e82d09ecf06247b3503f84f21e0281ec1c5050a07f281dc4411deb3bd4387403d807a035c03647079b5a1262381c7030e0d40e66f183aca06f10dc1d65035881640ce1a983f0a063133c0b04ec5832e0a1c762502f831a03cc097502d81b202520a1c143027940ae26f8538a05309fc1015027820212b40a04db389da0f8c6d950258716012c2bd50239b6e14f259acb350bba2642810c0e70a81212e425882d0216227a80fc3190c9d4076238901b8c6a183a6f6c6571bd93af675e83daa03318d425a4ffd8be217cc7fe501787d61052805c54b20153ebe2bb8575009e3eba80ac2bd02260b72809c0251b5a125c08881b8a02313ec2684ef380263bca807c04901313c8e03f807d1e45403606180291bbd3a7674e805ca01716d42ba500988a215123f5c5dd0fd51eae3b686dd1be51e8e3d1807f00fa1eaa803c2d1200b1b8c3bb863c8f57176478d87aaa00713bc7cd468988461a22800c76d0dba3a223f5c07f00fa176c3f54fff88d2122a7fac07f00f613ac7fa4ffd89163fee1688ff98dc61c727fbc07900fa09ba7fac47309cd3fce03c807d04e1162e2c5860e9fe302dc05a807f00fa3fbe79285d48fd73c6c3f5431f8c2e0c7a7f6c4fb09a5))) (q (q (ReplayFast.packedGroup 6 0x2b405d845ca467004c9195239834205a291bc6650ed1332e03a8073199548d62b892248cbb09f432e46c7838e093c363507f84fe41fa362ccb919661b1465b523380420e4277cccad195e32d477c8cb6a463008c01082c906ad3a560c38e95024d48be203845c94df03f4537522d885e0d641d946c38b0240f436187510b5921ce43981a9104d425621285e8a0ff41fc84a522b8b4a1622891c3eb1ed51436286912309c148a6066904500b93bae0278eeb03ed489e20d8442a44b013c0fb52238caa1d6a910c20b017d487e08489cca43b0f742ef82350ba9486e21883f09077183430384b4907320ec2618838a43313cc20b5217854e428286ec54d21b948561f784e0a427013c5364fb388123eca908c6550c81478625d91e11c31483e06a8442801f0d3c01d800e9d87014c761520d8b2a3ce2905c0d50536110c904c7130db1481e1ac85d30aa60eca902c07d051e02fa901c3cb1e293a7e1df83fd1d3d4806294818b215147fe07e9092821b00ac08651fd831a04a28fdc0dd084e102404b801707e147e62e18f78a3ef170c8fac54d219147ce2a685d2a3e3033402e51ef8ce601726f3c5631bcd47b62a98f7aa3d70f742e84e9b82ba3a6a8f4c10b1c19479e2798494a3cb042c24751e3856617e27a7c02d0cb63d3a8f0cfa90ed93dde18e8f76a3bf3dec12191448cc707143318f5ca1bf13c486f50bf84fa42fa850c31d214141ce06390729fb30f447ec4085818a02128d9c4e92365050e07a8142a097015c825468980ee1a2236bc0550dad3d860c48f609cff032c73f51dd830e28c28edc3bb005e01728ecc6bf0ce63bdc00281fc9fcb01cc7f251d78082385a8eac03f00d9474e0858df2871f01341c751d181ce3a128e7ce291c0b38146f951cd851a3f728e5cc8f1a82415c69051c980f201fc20a51c780f601fc27351c5826e470e69b84b4a383085417651bf930e46828dec3850ae946ee2a5914d8c6608348a651b98a9e0de42ba51b78aa207a410282c103bd46d610d82ec943b08140ef4851865a21424eeca1d13b92d9e2a881eb0aed2c2e5b38b0b16f5469e8d38ae68deb0cb437a4dff8c6a37fa8d9c50b1f7d46c61bc91af88ea126a875c63121d50c5603d807d062929b603f8a6c9b3b261c80d4d999b3219446ce501b88f2406a456c8ad075546b671c84e4950f0a2414685d288b702b422d4a6f833e04f2536c35300491bd637a8a6f098a2a1a37ac4c314d91bce2f286f50de546ae09480090e8928c60778128943b28c42638a1ca30302b48c051a98bbe174a6becd49068234ea69bc43507591d7e6b58cab1b2234dc3af8d7ca34f2a94511c32714b5287e1f78f90820f11f40834a1d943a287c2618a22a34b18cc4c3860e94d3466c5344a03865a280a8d1c351207129b62638a6ca34318d4875501585760af40124987858240524b0c961130e13044ba519381760eb280ac2c30049221643f84c3110919ae30d866a96c317c42444a6994d20cdc50c4b0b89fe2d8216ed01505ba0aec0124afda32621ea56cc63508fa0b0c3074ab188de140c70f4aab89ea1e124f7cb0b15fa27ba4eec9dd1469272e4e58ab11592130456c49cb939613142618aaa96172c2c5ad84c117252bf626284c315f9467e193886ca33b298419b8a10a3370cc41968a0ca3332b4427d8ad8950b2a0c2818a84a32f03e407d860e8c4b186c3125195833a14823c2c785209d464e43884bb10e5228e4f284bf139d222644488a2a323131444c518f859a1232456c6310b41222644484b91159463630d918b8c3e2dca8c4c61b0c4229628c3c5a513f146161fa903aa3070d441d745a78b4e2e72252c62309490c7e32b831e947b264c0f189fa8c4b188c3128a3ca30302c4291517f88aa113405f517d897a22a259fc4bd167d25962ec896493ab17644ea50ad8bb225aa2aac6310c1e155485644a58e3e11bc28184a5024a0bb289ec503227945ee1ba849aa27b1db4397913d09a545e64dd8f21137145de25e84c312d93dce25e8f72a2eb1cb4709517381aa09f47314e218c423882453c4bb114d45c67fc848c9bfb37f436d516f86d20d9c574516d81521cac2824ecb85623b2a8b5c4fb09fe2d7a8b4cb831d362dca229c44b08a5459e2e2875aa2cb13dc298507b86b60eca08fc045023d3fb605885209ee7187c7b9445b8176116a77fc5bf0eb537fe23d860e9bfb1cb42694d1586c637f2297c43b09ea14ba5a7cdff0c792bce09a907a958b11a47f64aa78986131444249ef969e131c57949dd9492130451149d19dfe372a4e5caa7158927264e489d113de13044f049c99396345426389c89397272c26289dc954f131c5534a319462131450f5163917e222426088a287c710ac1f1840ea2c34564187424583be091405f4a558c36188430e8a54a2bf15440f4857aa2bb0c44189807d22b1456e03d807d0625456616282c700493f2603b8fc8a2af170c2ba51558c260b142a8860e9c37386c269443f887e131c29751538c6608342a585b70b41387623285f71c3945462a8854b207142d628190b4a29f140c827514d8b4210dc1d5500b8702402a70ece1d0935444e23791129f6b13ac7da4e239c460b528a5c1a90a612d7627d8b5ca29318cc2ab860e96cf140c27d8b66a28f0afc80e46f983521be25b1c50316c54516305830ea28713ac23984951f56) (ReplayFast.packedGroup 6 0x244c5df85c70afe18541c683f3044208b45d78bb304f207140fe86bb0cf641cc5d180491d5102664898229177d00e648986130c2a009c0158039177e3aa45da408580d605ac084815505ea0214122822901320f4448985bd161e10023c9cb870bb22ca2200c6490c8615141e684010f26308c61a8c69123a062c73f4b0f8c92190c2a2810902aa18542438401124f2d2c48ecd61124e309a04cc06b02d60214122822d045216f417a810902aa0ed43248643079a0f442a2840101320fcc48e8c2b18462eac61380391ac2107481d44018c9217fc258851b1f8648b427340998c9217fc04c84e1220210040b989271752304c60a8c19182200ac20e9184880319242ff84e10c2a30ac6118c251816309c2678b0e813319242ff853909c6150c8508099004e24746158c231756309c6b0841d080240ea48ec6490c86151430a891d1696249e294852d18e9247632486430a8a042430b810b19fa27b2122c06b02120bd40aa89130c92184c32186150bfe30b412281731836067c7e190ff073e12c41cd854109c23ecc1ed80490e4f102c1ca4245876a244c0358bbf0056018433986b30212055439384b1048922662068f68848b244c6168bbf02120bd40aa86151f86249c48e8c1b09860614854408580d605ac1da8913048a00ac03080850cde19ec44c8c2d17b231c40658fcb02f23a7c1fc84c918ed22661da891300d605ac08482f5048a00ac030866f0cf6021432481550bfe08a4116889924a2067c7e190ff0962138244cc6151132121c48f4899980622641e68bd091331b0444c4c03879a30d244cc3cd18b509163258bbf17562e8c114822d02f22eb41398bb304aa233a042c06b021205ac17a8155076a244c01580610cde19cc33d8e410d660914928808501e23c1c44c8c03185a13240c28f1718ed300e2de8bc5896248b244cc02b076a01843378e4101e23c1c33986b30e4e0f3444c424582123fc40cf8fc323fe150c07e839f073609146168bd902f21c9a122c5fd0c020f341108229045a01441e880eb048a009244ccc692402308a393cc81240230b2264c3cb252102166058c1b178a08a41168085181a0954607416b899205ac03583b5122612c439384870f2600ac030866d0d1e22643948c0891330ed401580610cda1a3c1e6872918011e4e5df83cd17691c9e393802b02d6132425883b50e4e0184489866d0d1e1ca4309861518120f341148c0117f215ac5a84729832628c2393c06b02d613242588913177e2e9c1e88221045208b40778bb9175e2eb45d987271bd23d5a393c0d504f2184c30a86170daa2d444ef81e3053513260b585fb0bfe052425a416ba4ee0ed429292790a7605ac3c984c90e4e1ca4380868f0e1e19cc44c806b076a12c48fe8c0118062e9c949c0cf23b547f6518809b014a3acc2238bb88f2701ac93c853b02d614941da8487176a319401580cf00c219b433b868f0e2622642588c0114620294223416ba4f214ec3c981b30a4a01ac1da89130c2618541e68bbf18ee00ac030866d0d1e4a4c28584b1181203bc51891fd014a306c81d816b07e63bca949c0bd0bfa17ec780820b0bda1682493c6110c2e249a93cc6490c8614f41e586490c8614f44899279090e4a461e88c6aa4f31924321853d0a4a01ac1da891309921c0433983d118d62efc01c80608f2706cc48986490c86185493c92910a7a113c6db83d11eda01ec6358bd91836121c0bb8792a52306cc42485fd086a02fc947c07d00fe175a93cc1b31092192432183cb06a214f421a8f6d24f202fa946c6490c862d0e0d989e78a261502493c9e70c2218545a1810b124d24c69428e3e922724c4489528b808639d293dc6130c2a39d2489d27b0c2618544899289222316ac5a849138c26185430b84c51226185c888810b12294a2630a8af0a50f184430a8b56a50b17ec2ff819d033612d2811c51120454a06309927f9182169446249f1898622f2498c899074618449408b9d0c26185c93f928513e2042c4985285a4fe185c8c3810b12714a06940927a945b176451649f58c26184430a861713e94a062d2927f2502184c499528389621502940c6130c2e042c4f9527f8c2618545a885a516a949f62fd85ff026612d40ce815493eb2d4c4fa810b126949ee308893d0c22185430b8b57021627ea93cc6490c261854008807f08260e5244cc8990c2e27940858924913318545a048498c92190c22b81b50a89209e30a86171092209c0858898a4ef184430a8db116e1197606a865ca4eb18cc17652738aa6174a938d197004949be7b5926d82461382786c0151e1949ae0668eb0a4d304247cd526789e60e1424a51bfa37e00928e6c439239910c621c84311ec549960d08310a4c70ad41684eb99d723ac2700c4fb209d1c0e30f84f71c010db61a783e10e060db2930c4711f3612540268f309f1b11c47c6525fa00613bc92ec04d0929381e6fd84671c0d37d612a80c71be9496e07b80fb09c5496603e829123a1495e1418200a08f00bc1a783fd208e030c02e525588520ec2929c4f309394086810853ca4a349446058179178949460bb8173178d493e6608cfb02ea33fa35bc03304aa1adc839524d8d661b52925c01f023549260798128a48f465c08d524583ba092a921c4cd02d53ae675c8298a483109c22e523f83ae472a91ec3cb21553cc607a8f30a477)) (q (ReplayFast.packedGroup 6 0xe8c3ac8cad00aa064c9528cb5051e32dc8ea8fe6a54b064c02a82e120861a1473e8e81001a080a821c0090016410a3acc3a70eb14a8e13b91fca543071c13f81fca53f1ae402e529d893e41ea94dcbc30836107465e8cc3095648b294cc49f196233040aa852d0962330c20e818b0a0d4a5e1e480cd23094a562588cc29d7f107475f5291876a030465f80e322c541168228eb2a51308546595283844e32ca93ec00d03f946ae387870b1cae46aa93dc57f0bdd038607080bea4ef052c93b52798d72080276bc27904fe32e476b8cb6a4ef0b9c65a8c85026a0b7c04e841919822f0c17582e524f232fc1e28eb320f619b42bf9276a4f304d416f809d08322f0c0a58c8505ce0bac1728cb520f60d6c2bf8f1107960f4465d8cc51d5619b493bce4d24ad467e8cf81fa9b830d646e04fc586ae3f12928c2311989493e0169226a483107c663522b801a07ea913c0cf00b948061158cb8a3ff035422351fd849e0a6a834c07520d141d6100877d1c9a000483a51dd84f2015c74791d58e76178a7acc5811d3a3d628e6c553234946b60c48cb09d3b00040058e9ca34f01dc20d805ea33f39348c2c66d1d65051e04d8193195a12c4537814722c73acc6424e479c8e32b28aec4470a4e330289fc5db0b592a9e5538cb11d463b2607e818f195d2a9e0c2818b195e330c2588fc28eb30a1c20f83ab075a127c258857f1986330432881970bce3f7c39587588b1f127c2588cc308c2109432881971d91162e2c7858a91230f348534885a2c6221455384c711392096412882b098620ca41bc837107a177444850ad8bb642b241bc5db0bb220da528ca5115be0c9c54e4a659412285419b8a6494130cc41968a08895712ac25781d69cc30354730485990a2467c43e485190a2216287fca69234d265e6d78a50931315249154977932e26242618976a1e70c7418750d786822eca4e0c4c31382130c085890690832b24486810b138920e641c8840a153385445250798966183a687c13920310fd61fa8d0f07fa32fa1fac40307ea32f27e5c30904753bd60678ef51f9541666f4800e9e3f107c78f50498d2239c411b503b809e0e52811c04502411c9e02486130c2a0d4c3934fcb87ea489a7acc28500bd3c7e06783c51dea111a78bc04924f5214e0d9854090a321444294e15a1e6213a612c4691c2a134228fc51f184a02fa783c10302d13b2e07191d4904720b42ec882294070cc45014e9f946e2a341938aca9cff05d478e4e539f5e0e326f8c1a91c51376e238913e99fb188476547fb9eb205523f9c1f121b91fc63f884bb09861fea3f8c7f1097a1fca63ac4670976122a636c07f00fa01ec18983170c9a18342734aef95de493a634c4f3070a4722613c3811e89309605b80b300fe01ec8d64c2380f201f43238270983308541364315857e0c5260ac0b501560ab2609c24f1971303e6598569197530360ba81ac981719143ad4c039f623d1c2094bf989e60e1483c8f9897b7008423f8f6b247213825ebc02502ce45725e3c54d0042090c1638f7b1e3637c4219816707e12ea603e807f1e352ca61c590d6961f090c18e90a101b709c406d8096861b0c343074b038c92190c2a24aed8c22231a032c3bb00c927268c389f292271d2482485f50ad9244606780cd18b920be76985a0904f03bc09541cb838a072c16741ff838a07fa242c6211cf244c2200c40901ba4902042cc61187a2f646ed8c4e807300e404289130072209c200861502162282200c6150c2e184c4258611104a20cc581881b090e12141d1882f0a92187431d90590eda0b343a4856c813319243219023017d021630b884c80cb31ac027927a807300e4042806524f600e44898401046208ac0a9814b18d631846168c09076e03448ee8c771cae36fc358852501324182200c039122610041188c6a8803021430a8910813308c4115815318c20d046164087877e0f146324039810a026404389130c26184401c83bf18d6171c2ca8591045208b42bf8c4518da30d462d903d0d723f1a01cc0850132021c48986150072244463540398132021401c80610cda393404386130c2218542e385950b2208a4116857f0802244462244018c2a10040fe81c5186a24462438af088030a1413c8c62848b07140b5c27903f9021e01c85fb0bfe05ac04381491ba612d485540878c2a184c1c6840d021219240aa840707e6190c2ff842921563c5493e854109c2118487f80c124a23bdc33786730cf61acc0438bc724022f5a0b5c6150c260e341f980390212192432186110c2e49ec00a80110092013c2098ddd1f6205ac0aa85451e2a272448e8245078a309c5e98c7503163c7a122caed021624420b5c2f5122617ec2ff8149096a05ac1e280610cda19bc33b868f1c9a19ec389824517f230f4518822d014a483c61942458802086c2ca8edf048a3182200c5fd0bf6100411991cd0b4110062bf8591045a0914621903d18c509168398e5317b505ae2bf8c77186e2f4c2ca8591045a312463c8c5d050a37d481e4099810a02640b58bb5090e2eb4309861112262efc2e3857f0072192c30a82f5044208b45d78bb300ae09e40e281fd0d7619ec94483b7177209145d1827304aa41cc1b28970848b10a4324864301ba118422e8409176e01dc1a7865f01de03c45d38ba902924a0c7e1416b81322eb404286130c22) (ReplayFast.packedGroup 6 0x7941ac83511976084c20883f5197e0ee4574421383ca0d4465d8cc1077a038c00b806d0b460d7473d8cb1044e08ac17f8c0f0af232e41a08aac83cb10d473d8cb1014234dc1d5849f0962330465681e5196a16742ca8cc7198a3fc4109821d197e038c910421d883e0872109c0a104ea09f4109421d830e0154069852d078646ac223421381c232e20f2ce7b196210d41d584b1195a061c24f8d370afe067e17090b124ad02860c18213196a079465f80d3014208946428e7b1962067c66181a3034232b4657868d05060b8403986d7087a08720cfc1e5197e08946428e7b196214ac20e80d3042632d402b818304fe32b40cf8caf050601cc05486b30a0909fe0f28cbf083a08946428e7b196202841da80d3042632d405d828305c20d242bf83b11f62127c65e80771cb1089605081e5197e0f1466040a183ca32fc06980a1083a330c112869b190908966608213196a079465f80a1083a330c0d18cad05c2067465881a10d1a034c296821d87c23a52050c1e5197e034c112827f190a028410e8cb1042632d402b8183050602a43598349195a068c661852b0a0b06c41f0c34124010d261098cb503ca32fc06980a103060a0c77440a183ca32fc0698213196a01cc0508caf033e06846568cc323fa4a9213fc21d1962079465f80d30d36330c75986770e261dc210ec1e5197e034c1128213196a060c6098199190a32bc039828300bd034e06780d3043908962bf81e5197e084c65a8349190a39ec6588e5d07aa0f3c6628cbb198216042968cc7044a079465f8213196a015c0c183e1245a127c13f80a90e8a1cac385844107e614e426685170a0a330a13fc21304fe32d21f0c1e5197e32f41fa834f08821c3438283e09cbb39ec6588213196a02ec05683ad07623ec400b849f197a01b403b8133209632b21a4c349042614061418cb4869315fc05d8cc1069232ec79c8cc5245e00048c24349805e4612112c07500ee397465b41e583ca32e4112822b190907961128c8507a6140405d80ad08c248ec2788213196a09e41a48cc5044a32141eb806d1faa303c2be8017004e32cc0e28f4303fa1aec33081e5049e32dc20a85cd0b9e22b45ca4501842632d41128c85044e32cc0e28e7b1962052c65685011e9b1b4c3b44501842632d413c8e8108b70b840fd4349844a08c46424225869233149538225195a066c65880cb0346330c0c1834108b606c42948cc088b70894656819b1962032c0cf8caf00e6068c6618213196a0a0c02b81830d5e1ab473887451e9a14046634225842632d417082830692331422d92ab1962032c83b8f3f0449116e34b8e3d042632d41708349198a060c82b8f5d019a0896659822519710d261098cb508b6032c658819b033232b465782e125560d2434b8de9000a38f433992b30afe495a6dcce451d65116e22d8cbd00ee36e4660922f842632d434d8cc307923acc3388fe088b7084c65a8db90306116c1da83cb197600bc7e58cc7230a09fe13f85cd196d46161098cb500ae060c7288073195e067c7234fcb850a3d6222dc359042632d42d180bb1f6237ac2bf845b197600bc1e0805d0cda39347328cb71ca7154c2e685a088b737747d8840708b6400c2a98e529b7302ec056809d0d36330c2108cbd1b720ed41e0922f197536e67a68cc7013a36e48c2469b842632d40c1869a9e9b02740538213196a060c2128cc30346391a756c2e1195939762e68cbc9b733a0c04e8213196a060c2808cc30d37068c82b8cac8a0302740538213196a060c2108cbd1c8e067c65785cd196e07247e54213a55a084c197c0d1019a08766588e7b1909084e95d8183043e08546428cb300a6087475686751986199413d8fe3197a084c656819b19620d0481492b9196e17346634213843e09ec642821d0cea19947568cc30ce2014c72e821519664aec34d868f04263d346638cb1065e36e414c432f8306066c0cc92ab195a32bc346832f064e04a403981610a021a1295dc66d043a4ac295cc27d053d087695c8cc5043a086465c926b19654ae695680cd256f3acc95ac3c91981397610a8e5ca5673bdc03080cf078232fc957cdc9197539766598e5d25594aae0cd81992555397610f8c85005a0b7c06682e7195a397495752aba55632b2756c19d1d594ac610f8c848427087c1098073255f32bc0cc8ead9e9a32c2109cc85050e3d346588199033a32bc6618425255e00b465982131d5a033465c52af833a330c212828700aa060c72880cd255b086c65c52ab9c6232ba6dcc24f1b7232da7a6cc850196086c65c87690da608543388eb119653ab603981831e9a3ab28fec4a11981419621b83b29e9b00b49444eed87aa331273dc21f182739ec65f83d3182539ee73d92ab196a3fc406f84371e9a32dc83280bf1dda066477c5065a55632d41188cc5051a32e406a8227039209fc65d8cb3181e00ec12791fd20ca0792609ccb525563d3465b81c90462331473d80df02a63f540368cb3181e005c01390370afe399435d866103ca08ac60952aba55639ee0a9804301be39ea955c231198a32d46638cbb19820ef411392a99966303c36152a7845a32e278ccf19025947561da83c1075a0d4465d4f4d886e037c03e8291017e3bb4141819d033232b466182e10d1a3d3434b8e3d20de4a0a7a6cf4d19811d66663841f01aa15fc13a80bd093e)))) (q (q (q (ReplayFast.packedGroup 6 0x32fc6428cb1030e049c36b8de900e600043398caf00ba040c08283b5078e164c6624101820232e40978339843632d20b0c41b198e141465e412f81fe32b40c9807500aa10f4170812f083210d421b80a91986331c3778ec4820303fc656819300ea015421e80ed0042058465e8101196a0b8421881070dda1a1419c8f670836108419f8cb1197e3b046614431883210d421b8fe71986167c6634101820232bc082810301fe32b40c98055003e2f0c2208431017a106421a843704223f9c6618cc705be167e35e8ec488632f0c0808caf020604142208161197a01d4010801f07660eb4218849f076a108c2cf8cc705be3b7a0b0c161196a172610a8e6d1965167e07f8cad087a03b409586910d2e37a473886bd0ce63d9c6588e7b190a3aec11d4161885e04be07f8cad032610f4076802103920b8408386c90475041e72b8e81025e3bc47f5410181fe32b40c9823501da055c08081610b3e041c77c459f886a10bc66184cf1979041e03a843d01fe32b40c98055046a055c08380a91bd23f9c39d8021003e08bc66384310af315fc2f1443181fe32b40c98055087a1a143388021075a0ed410f8215190a3d2c659422f8526167410b410781fe008400f8419045e3b7c2ce82c3020e0eca117c419198e10942118cc3197a481c2e9860b1bf1040607f8cad032608d403a8055087a008434f86a10ce2395c0548419020232d41178293198e107c65f8431075a37246e283d1197632147b28cc488630a4c939422f883203fc65680ed0042006400f80a1017e085c2ce8cc7083e32fc674929109b632c41d590911909085e10883b305be127c81741018d3e3a040e4845a81ff10f40768021178603f407f8101195e01cc2188ec9042e331c1468291052632e465b8cb5065e0c2402b822f0b32330c2cf8cbd20621084725422f842e172466342178862085c65c8289051632dc65a822f0d7615e42bf8e648af310c410b8cb9051632d402b8ec901fa32bc039843d045e15e434180d3197e0a2465b830901fe0c5c05e802107660eb46fc83d1198633143288581153d08be07e8caf0862085c65c8289196e0c241458cb5039210f4738823a842f08bc65a8217190a014c07e8caf08620cbc76480bd00e610f4010820b0af20eb434283b50d3719c4759421781fa32bc218822f196a0a3c65b83091cf632c41a0832f0d8e085c659422f865e3b2421880bd01fa32bc0398021045e330c212869b190a1b542bf85811dda0eb236ac32f207e4a0a34dcec901fa32bc039843d086202f408080ff00422f0c02f83b50b2617a695a8cc480bf017c7618fcb0afe00bc6628f39197508be197843d0042004c00f80a10bd2107c2118579197e32f42bf84b11e22480c6e0822f076a32ec6428cc51eca4aa433686751c9a199439c8201053616b416f824d0aba04fc17e81f68bd3015c1978ec901fa32bc039843d1d1e19942f48c850d1b39ec3b48cb08bd33b2407e8caf00e610f421880bd004212c41d983ab0afe0ed402f45c9978603fc0808596886310c421b8431020203fc5e185970bde10c22cfd0650b9241e22ccc4b120c910c600c80a10862140606080d3017e10a465f4431998e03f4657818f0a0232d402b8073087a10c42bc80a90e56166424f80fd195e063c0108019014212c46618cc10ca214247ef84cd099e32fc65e8f4708a614e22ccc0fd195e01cc21e818f0a0232d402b85790d161c24747873b00421664661859f0b02331491683af045e32f41e68cbf099e427465d459f8ca210f484a459980423cea2bcc0ff01fa10942118cc3197a37e49164431998e140465a805701fa008400c80a10af218c4319813f08621064212841f198632fc2908db71e2110c62bf8cc7195e063c039843d1d1e02a439d86a10d6617a43288cc30862063c0768019014202fc2918521099a14940da816119620cb40d84579820203fc5e1852b8aa6183a280c2e7020203fc00f8bc3042211062cc859f0c1d10f62808bc3088232f4282843d198d1416010801f1dbe16742e482c30a0910f621e850088831104161850100422f0c1438281198e32dc2ce85cb0a0b468483244db8032038c71f444187ba140413a801f04223b7c7b1443d84fa4ab21fac285198e02842168ed6845f0f4478842078aae15fc2ef8023003e02845e180d3040e32b40a09027075218c41d181dd1bc2075c4568cb7196632d41178c85087a4a82103c57f07ea081c65a43f58326034c0e1801b01420a141fa807500ee32dc65e8289039e10bc65980e1190a07f421ece4d0cda3ac21fac285083e034c0e187808693107c2118cbf1d9a32f215ec41f050e1a12034c3b500821dc46614041997614b402083d507ea3214663802f1e3d01061ac842f076a14b4069843b01420f6c8ff8449083e0fcc66385c90a720d242e68f2f09b632cc65b804120ca17b403480be808301045e184af1b3a475c6f0860f1dbe0af40fb8cb5049a072473043f58a5a0694069843707aa164479c8c851976476c33986b3235a0f861a081b08763034c21d8cbd07ea106c220434987620f540d28348876306941d88349a35a0d221d8ccc503c20ed41e78cbb181e14b4069843b06821da436986d50db21d3c35987130b5a4184224857f195a2f141fa4349990a0d04031427f886e02841468ff101c108961468e848427032c02e41e5a4a2) (ReplayFast.packedGroup 6 0x85465986750cca01a40968cad05ce1d548d68194825b19b410a8cb30cea199434780b11786064c0ca82df05d20b8c94e812c832b03040578195042236ac94d8cb719d240a465844dba51200b4060805c887b0cbc34d4431995a064c72343f5877e32ec2148f3887c315342bd423986ba15ea10cccc5051232e410c8cb1065e08c41148c851966087475842199982039c197842d04720fd465b866d1d060f8410c8cb487eb39ec642842d1d660efc65d85911e710f860348e4d087908e60509258843302849028219196e08e4659433d86a22242144c22d198905c67f8832f1972034c65f80a100b23b9c04dcc85065e32e41458cb5051a331c2c08289196e399435f872b0dde032c658809b029201a4050813d0276127c25882df198619447628509067a0c1c2668170813732b41978cb9051632d4170828d198e16041448cb71cca393433686bf1bd2034c65f809b033e049c24f800300c20ed41e090ab197506560298dab214632dc6598075050200b4728417182e232ba04ec3d1198a3fc41e58cbb190a01a40508cb507ea027465e83e1198e065465c8f650cda39342188cb124b232dc21ece4f05be0b847518cac88630cbc0298069014206242188e47198612c47ad443183163f8a1f0c09d197a01dc65a83f5190a0f2c65d83d11fe20ed4214843b0142108c1f080bf018233a48d6805e87c3331465a8581084601dc642802f086232dc1448cb9065e3d9402f866d03263934656820107630b7c553409d996a0fd464283cb197600bc1e88cc5076a0274663858107620f8465c8289196e10c67328e4d0cda01821f0ccc5196a1604642832f1eca19d43328739227e0a6a1d8c3cb197600bc7f883b5085210ec05080bf1dce03046748cb900ba32c410ed2370ce902761ac83d1198a3fc41e58cbb190a10a4050819519723d943368e4d013a173465b927b1cc9027664283d1198a0f2c65d80a11fe2065465c8f650cda3934338832f052232dc03a8e651c9e15fc1708cad0b32330c7f08c85013a0f2c65d802f076a017433986b30cda393405280a71fe2330403480a1084a331c0ca8cb9043a085465a83b1052232dc7238e4f05be3a8c13f43b181423fc42128cc7032a32e404e83cb197600bc1da805d0ce61acc0528cc123a209fe65882258a520f8210ec19507a210a41198293025d0656074822482c3415c65a40ff9fe2028407f828d1dc903fe6588c85197241dc65a8cb1190a03fc20c812f8b3a17ba080c6b30afe476207fc29320ee32d2070c3310bcd01a607f8cad00aa03845e18069032a32d40808caf031a10f4039812f1d1e1cec2ce8579198d04be0348195196a082c00c80a10a0104060818105088103860808c8501c203fc65682e10253087c65a410182020274052841900d215fc07f8cad087a03b40108eb3076a0eac24f81291bd2476465a85950bd1040607080ff195a040465f841b197a058410e41018042106407680a501fe32b4336868f0252127c1d580e1014233042508cc3025e32e408084570a41040633a8665013a106403480e10142065465a859d240a331c65b92b9064e04020cac0e101fe3ab2097c0ff195a0064050827e80d303fc65680ed004204bc1d983ad093e01a465f83d3190a0654052809d025239141a4419580d232fc09780e101fe32b400c80a1032a32e413fc0e91da608761708cb4832b008409783ad00d232fc1e98c8501fe32b41978193032901a607f8cad0326008409783b301fe01a464280d3075a0ed424f8cad01da080e6dc812880d3008409783b319820eb41da849f01fe32b421e80ed003239ec1ea83cf1962331465d81870a5a08740948cc70d3209fc3898cb900d20ec20cac021025e0eb41da83b3093e03fc656843d01da04a472a8de9000247ba097c0ff195a10f40768419086a10bc2148cc3197a32fc0ca807701a6395407f8cad086a47f466140e181fe32b421e80ed01c2106421a842f0852330c65e8cbf032a01dc06991fd1cf9038607f8cad087a0084050812f07560eb424f857f01c232fc1018c851cf6136c658818704163c6465a4203840632e41978021025e0eb42bf83ab087a33042188de90ce6476465a85951e163312101c0e1197e008409783ad0032028407482250d0249ca070c021025e0eb42bf83ab087a034c2c98cc31982079464285e308620f1465c86971bd2038471e8673196a017400282028bc7008409783ab198210c46f483c50ce6167a2c9c0d3004204bc1d6857f075611f424f80ff195a10f40768bc3032a107473e8073208632bc65a8103088104be1da812f1bd219cc2f18c850b2632d40708cb90b3f0cbc7594505a41a33121a4c3d1079633147558cba82c32f0c20f8505198d038600c80a1178603841458ee70692058465f45938bc632140978de90ce61a5c71e83b5087a167c2c98cb9013a03822f1c12f0d321c4c1da80191cf60f4c1e78cb1197e32ec660852d076201a465c80e104fe49022c9c3b5087a164c02e459fa3e2164e00281fa886303fc65680ed093e04aa097c0ff195a03b40c98126820f3a743be40e181fe32b402a843d01da0084070828d05160a246638cb5196e064c03a81070d0a034c65f812f07a233142c08feb1c7a1a5c7ab412f87560eb424f857f02561a547f540e181fe32b421e80ed004200640508bc3017e3b9c07080c101ca)) (q (ReplayFast.packedGroup 6 0xccc1988f3e820319b4002809b01d232fc0608041042e321204dccc11972026c65a82790082321400280c102520f141e48cbf198a041c08083f48253017c2588cc3198201046428cb9000a030421e86b10e1e041c65f841d0a4e111a083c05f0962330c6608cb9000a03040738cb10316089204dc06901423bbc65c805f000a02bc0208c85178604d425684b3096233040eb8cc304223b7c2bf8595198e3314212827d252e1bfc32885e680bf01a40508141027a49dc16f8005018202c40208c851786017c65f8ce901d232c465c82e705d60b9465a907b04f206242bf907480bf330403480a1028204f493b82df000a03040588041190a2f0c1e2805f19720394658821b05d60b9465a907b050606242bf810680bf010421d8069014204f40028297029203aa002c147000a10d41454005828e00140c98cac800b04a402f8cbf0136065465a82790082321403480a102820b7c10c866d1c9a07ec10080050afe48b47808cbd02e232ea10cc12900be32fc0208c8501360cbc9498eb319760ed475b42179e123302094c1470326065c094414780be32fc13f809b032a32d413c8041190a0cbc03480a1042e32dc03e8147197600bc1dd92931d863a74336867500ee002c2bf8e4d0e6e199465e922d03f610bc16f80bf05220b846638cad217e04ec75183312531051e10b8cb700fa017c65f827f0136065465a827900823214197805301420d440a3868500ee32f421780bf0522331c10c857f0eb23a741da8ddc843301dc65e842f032a32d479c88130b0233120a3c217196e01f402f8cbf013602840a38219075a02fc1d582910eb108660a3827f0136065465a832f086e10bc6638cbd00ee08641d7857f23b9086624f809b032a32d413c832f00823214029827f085e32f403b868b0e7a10d4661805f197e10dc66386511fbe330210bc05f197e09fc04d8195196a09e40208c85065e014c03a81c920d23f9c342857f0d9a1cec338929319760d440a39037198e197411d832d0bc9051e0208c8501360ed421e405f84fe026c0ca8cb504f20104642832f00a60284214805f04323fc405f8291196e01d40a3868520d219c42bf8f65255d051e02f842901423fc405f8291196e065465a83a5032e063c0c48217076a330c6578cb11c9e1ae40a3405f852a0e941448cbd00ee0ecc04d8195196a09e41978289197a01dc0208c8504fe331c214805f076233142bf83f519810ece13f809b032a32d413c8041190a0cbc0298781000a39421d8c295051232f403b8cc704fe026c0ca8cb504f20104642832f00a616041d286891ede1df419886cf25710e960cb81891986374c6584295851232f403b8cc7085209fc04d8195196a09e40208c85065e0ed41e8843d00be331436987570b024ae419a85e68513331c13f809b032a32d413c8041190a0cbc144922d1f620ed41e88cc508623d64258828b832e330a144c1950142396c04d8297052a32d413c8041190a0cbc034857f05120e8c1e88431028218cc7294289998e377413f809b065e065465a8279093e4a946568429008232148ec872b0b1d09fe04d8195196a09e40208c85065e10c40208c850136065465a806901422f0c13f813b027a0b7c25684b11982330c20e8425084232fc6638cbd04323fc41ac8e5b07920a4465b8e4f1c9a19b48f88f65004e32ec4c390af1b9109fe0528041190a026c1978069014249dc0a084b11982330c20e8425197e331c10c83c9087a1ac40a4827e842f064c1d88cac840f00b402e86750cca4a8a0cac195051e32dc04d832f0b9107fe1a88024832b065465f80a103cb10a47f880be832b026c14b80a1044233147f88217017d026e65c809b051105c61dd8ef481370ce404d8ff1014216040ca8cc681a707fc016929e813707946638ff10082321405080d3196a05c434080bf196e026c7328e4d0cda4ada069c3b303ca331c7f880a11da610641458ff100d202847738435074a32fc66180d3004e378c107820681a70104642828b1fe202847738cbf078e034c91386770e2645721d9c33903ca331c7f88041014205c434080bf196e026c7328e4d0cda010464291d50082458a0b8c2851fe2010464280a1017a05c47738435085e32fc6618cbd078e065c8d34171808205c464241e59fe202840cac28d1db904a694a8cac808348041138195198e3fc40208cbf01c6028421480bf196604a41188cc504ea39ec6588581038a07f47408f4c832b3fc40208cbf01c6028421480bf065e0a5c73d8cb105220d0411386c4814706540b44041825208c46628e7b196201a40508041195a1a3436c871319820f0c3b88cc30962052c09e4041876633040518e7b1962061c13c8057046233141978ff107863afc66181e5079e136c20d8cbd008248dc38844db84f2015c6e740a39cf632c40c3827900ae0cbc1188cc500ee028c0058cbd06b210bc66083c323fe1c3c8d58e811e1d0ece73d8cb10a5a330210bccb9065e085c0e681d5196639b465b4217885e32f421a8cc3086e331c1978069032e4ac41e3805300ee09f420c90e71d8633b401383511bc504b610d8cc1078a10d402980a1178632e426d83b3096212ac656859f0cda19c43478501042e32bc03d812d017d1406069828f052632dc663819300ea0af226dc351197600bc1ac8cbd19820f1477a4195860e3d9a096c4db1972) (ReplayFast.packedGroup 6 0x2e645a88b8722560cc45cb8a4d05f223023c0c5d908f2193418e8fbf0a86406454d8b99066e29320edc6470c9a0c747d5887f0bb21e0444084f503b522063268321063a0c8c92d86bd2182299243fd1b30a163d4a3c0c5d91731076e2ec8323063a0c847d5810903b60c843c08ada90a3156c6ce4781863a0cb454d41db8bb22b7c54e8937171627dc0d48df30dc21aa43a18e2d03010746305839114da07440ed8577214e174a3bed10f12651dc635f89cc8ed305a42734759820605ba251c46f0a06128a3abc6210c3628fa315c6250c56296a3aacb0b17091afe08881150049167e0c286be88b713bc2cf42838506116a3a7c62322711d1630a8dda87cf0f9c5ed473f8c3a262239ec0cd1d651436274850c8e77107c9074457878e493a0ffc45703fd1cae279917a8e4b15348ab41d383a648d2213c4271f651c462758f808e1f01c4665470d88e2497a385c0dd11311c26277849c8dff107c8b944ad895a2222377c4f120111bb62a7915087c713b41f146eb85824522047c08f21b51b5e1a891ae8dab377485584128d9b17442eb8437216d1b1e06c8f688d8b012c70b46bf818a303235ec11b023a01347da46b9831a4922350c1511d951a7e72b8e8124563d5a34dc05503263a3a34cc04b02351a4e024835308160e42346c0c720c51a2e278845106fa103a344c3511c85118e231906c8d07177c3c24663822a0e0c24c465d841e077a2f4c3710929179e2e190ca8bcb07bc2f1cf990c12499a2e4c5bb0eb5169e277853c8b3f3e348018471091f123c7e045998c46119c25187252211164e810845d0a79163e085817a8af30e341c980491bb114265c1815d127d141621684608a032b2c085890e89b7175c2e884b3852217ba256c4ad097e4642256c87f09762202247c53d13a21502223c24903bd10f615982d28393072483f4435809a3a82218c2b70ec9106623c8f8e87eb1c5c8c787648767400470c43b195920be443843a5898e38621b2c4bd20d90d268b78af106ca2c5204ec54d01420f8480b804704be02720b4c16902de0684270433b815e3d2219cc2db1f990cce5b0863c865f195c80f42eb81a20d0418486c685d30724349823685cb49b4378429581b2011404b428b8bba17644bf428989f61cfc269427f8bae09c4219903484772c2c5c9400b801608ec2d585a9172908ee2d38b96844b090c18e827084330e1c84c42178c8a105a108c6470c9a2d0a100c61b170507fe0da853e83ab008400b811a839b01fc149912c832b11440e0418b964617645be417189ee2dca0b0cb7922d62e0a0a3c633245905064638141114e22720a0c4c31ac904b6445888f09862252095c5530a9a171a094c47124cd049e0858e27091d041e1bd925281ff180c7c540eb88de44f2070c35f23c102ae12185d6814b405c1ba80a3804a156c12480a187d6175a04ec09501ba380a04dc1ef21b901a620e81970e89018e428885906620cdc42d405f81de0106170866280172bfc5828b06800b17bc21985d680070f947b1400180c632d410d8cb904f6017c00280c100823214000800319d2026c050400380020104051800501d6002c65e8cb100be32b464280a5196a000c336868f1c9a02746ee8fb1093e15fc93e87608017017c65680410846108403440039962029465a805f195a010464280a3000a03ac0608ef700160d240018cbb1b9242ac2bf849f23b237a43b040a5a5120104642800501823ac433a866501461da465c40a38002029402f8cad000a03040208c8501d232fc0b0809b8082321420e841f1986331c2ce812c80d3331c07f8cc28003017c656800501820104642819302c24ab400280c100823214029805f195a064c00086851d02395c3a2866d0162002c65d8069196a0b843be845b0afe0034095849f1e0101a602f8cad032601046428053000a030400087450cda002c65d809b004e00b465981cd000a02ac03481fe8137017c656819300823214029800501820004728400b8082321401780a28003017c65680010016026c65980a30cda393422d82151969028e00280c100823bdc642409b80be00140608041190a026c050c4311969026e002809b014232c46748075196e36ac2bf8041190a002402f8cad032600140608eb1020219b433a86ff0cca167466380e1217d02860208c8500e632bc03b8cbd0012017c6568193000a030403480a106823ac4336867302d2424c375868f0d660c1c6618761036213fc19d409b80c632d404d80a3197601a403a8cb703aa01dc65e8005242632cc00482df00be32b40c980c100823214080c1271c8a3ac2051c09b0012000416f805f195a064c00280c1008232140518cb901d232fc1dd8fe900b9028e04d8073195e002416f805f195a064c0028069014204046748cb1024e1a5c35e80a282030b7c02f8cad02021a3c093410180823214336929281370b7c02f8cad032600140608041190a014c3a286850cda395c080809b252632ea080c05f195a00140608041190a014c03480a1197e33a40748cb1197238c47b0908f195d026e02f8cad032601046428005018202c4055806917860b8c174809b196600b476183c70a09026e0e68fc480c7017c6568193000a030402090571909017e04d833902021cdc002809b01ca32c40748cbf00be127c0608041190a12c46608cc303163f7c11180631966))) (q (q (ReplayFast.packedGroup 6 0x15042a285131b860f5c38584af1b92465c2cb854b0d120fcc8bf8275025e34946b38c9119a201540c6891b201904be0398175030a33246738cf3190e108c0658e5481b304bc258831d03a204bc289816d0a220c8c08e81271062127c190864d0c96191c12681990a8a06ec06080df01b203941758cfb19ea342c117827b1a0a0b8434b902e85d70bac1968a3f108d0bae4e88844845f192c67d8cf51a16344c6448001031e015413d802910fa344417580c90636346c33e8e5709560d6411742eb87e6100c8198d0c83330c740e8816d064604746e38aef00f247ec130826904ce1c2c06e80bf03320a4c2ea41998332010469d8d211a8a1d8c6a0404180e605cc0788d251ace35546b18d5900aa0d3c01b8040833333fc67d81779a0634241758d0a825f0c8418e81270332191c326853d0a820cec46c80bb03360c8c0e8883110b2375c41d811d00c60b7c31a82ed025e0c2468b817719de47ec2e8430983a2127c3288d1b1a7205dc077882719e61a448fd82610d3a36846c283092061216641d8d510ca2018c6a98635025e0bb2093c1d106460c74190864d0c8e241c093854111b2066c41d8dd7117221b442c901d11122292093c83103a2127c191831d0c9a191c126851302da049c2a289ab139622e40ae89d913b604748548cfa93b711c47e049d99b860f5c3858d4d191e2bbc667804d023603b407a8d210ec31d84348867b07fe0c6a4e5c9ab024e0c740e8851302da20c469d815d117126ae18e886c9237192c2118d6d0b2e3722093c1d1063a144c483883106460c84326864b0c8e06ec06c812710d921f6202841b1bbd07060bd86a70d461b7c3968e1a824f14ec288887d034a246c08e90a91a2600048e78b47024e10141af81c11649246e0d2870d2006046c6fb80f9200604242388fc105660c9c8e78a430c6a0bb4906875b170a080480349078646213a46cd0211db522b62388dcb1f81222670a887f9c4e3ffa0ccc64d0c96191c8108541033206ea3bcc9a9066e266a2a1c6df0a851bd60eb8af28a8721046f989c481130314044451f819642120cfc193033d0e5e196832711d90b9647f84c1120d082623c877883a30e5c17b85430a160c7417281d106460c8410486f510fe222428f8ab309862ae2444ca75098629ea37ac87f115a222437a8ab314fe29d2444cab90a3e29ea37ac8ad2256236228fca7f13b5082637a85430a2e1454285831d072e193432589d907d6222448d8209081e420c1e7826104d202442ea82330526147a104c39708f219348e385430a16145428b86f507d6222448d8dc908a636fc104491b87d6246a104d017041209a4119491b8c9a3ce41e8840e9113096c6e685d48deb0e5c23c891b0c9a0c8418e82e50a862994378832309ea142c54e82af05f2074432591230dea26ac456888914da296a37ac9cb13de1bd45958b1709822baa54ecfb10c96154c80d4a658a2e18d43258f0720360d6c2a98d369237074454e889291b323cc48088d9123624641598a64953b150c18e83970a2e192c4ec864d063a0f9c2a1851507592a061b3812693b311e42a991231e0e406a444cb311656246458b8ac113b22bac1b38889229529b65368a658c360cb48038a75021623ca4d5c87f14b6299454089aa94cb142c27a8a650a962cdc31e87750e860cb4596914b1235299623c8ad920361da47d785a3115a18fc532876d03c21c5c2bd832d06be246c8f28b18950329d489488f294ff0cb4536cb2d123644ac58c49db93560cb44ed4a6590fe0abc87c4a5b956626ec89489008883192c22082ec8a870e5c23c831d0c9a3efc2a1901894a338142c74a3f821621c2502c8fd151a44ac55249d1903a042c4304989951223e408589b292ff0cc45514937866e2b923bcc77909c10e5e18e8321072e21be5728a59064e2a8a1cbc39710a31a1c53346979cce1a5a1cbc331065a282a172c39720a60e5c23c831d0c9a0fac172456f8126046a1cbc31d0c9a15bc7a2838306e20744190886f072e074423c864d238e0c74190864b126e2a0452f833110a2281249bc1d108f219348e383210c96156c6ce8b3b065a0cdc50748ad93b6225e4dd832d135521be44b885f065a21ba2b7c56f063a19348a1847905ca1da4919849a90ff29fc560832d167915be3268fb506f215bc1cb8b6704820cf48f9456f8c9a0c8c7d586bd24b61534257856e8ef709e40e28df5050515be191864b1652491a1cbc479238e076e35f8f9a83a3076c8fa839703a23eaa286cb8f1b2a24f20e8c479063a193417281db072e0fcc613864b092a0e2c2b783790a1a465c0e8860e8ef311e47df85430ef5143618e864d072e076c613847905ca192c3038778872f076c28686470c5e0e5a286c1db063a21fc2868a89154213148fb8a708a1b21fc0ed83f306421434448cae3065a2e82286c479064219343238891098622b48fb850d15f522b62858ad711330cb45c84891a3ee11e4326864715e2131c5a5850b0a1b14342c9487f863a0c8443f8ac715120cb45ac487f91220c7443f8aa1225223e243fc899112222b4583887f127922b644883212252242c453c32d127d22668fb81da912b0d7c093489186460c74190888f938626cc19689fc911338448f24881926627cc5a89129172d21fe1b181268f03299452841db86420c8c2ec81db0f02142c4998adb13e6) (ReplayFast.packedGroup 6 0x42c8018e9e80ab015450d8a1911be266c30d82b300b3401c084810b2006467202ac14f20060cdc018cad3138e2b2c280887e801f0c740e880c1042205b4007803104ce333c1318d3f0066149412680551a76062478e80c515de05140a8821b2395015600780c1063a0744108816d0062096c6a2828104ce1c3c66780e9093e0c84760814f0292054c6a88cfb1a42375c6918c8f0e52015406c80c31cae01646a6403181820c740e8821102da003c6a48525093e0c8413d80311afa06d4760814f0292054c6a88dd71a4633ec6908c8f01b228c402a80cd1a9a395c03b805988421a12018c49f049a09ec0188d3b029e05240a98cfb1a42323c7e38e450e5100c60c48030801f03043268647001e15040a480590182191c326800f10a6408429281d1093e375c06c80c905460792064cd8f1b1234b40c8812680b303043268647001e150429281d1093e093402c91fb04c209a40c78149019204bc0918d83024e34aa097cd751a4e049e267842120e21ae2091c49f038e08dc36486711cae49ac35c8153191503266c08d731a62071c82486b880b30304323864d001e214c2a0902101920162079c1e703da009206cc647024d0326063827b031e0304323864d001e214c2a090210a4a074424f814902a6375c21480d901e6032409181279cb60d6429c90df047a174c2f68f46824734c465190851af103ce69a8ca920ce35ea06cc297240a3062064c073099e10848b68fe500a6322a02cc27b093e33bc0a7814902a600046648c870d7203346f48fe50ce610842128e7319ce33cc0e68cdc8063034414c924d0361003e018853b00e6032406081d10646003c02980d900b2334467f91fb04c209a413390230e16359c6ae8d551abe03b46b181c7005a3a9c93540598a4a030429d8031001e036424f8185019603cc02c8cc90d72395c6f486b10ce606c41a08ce304c63ac466c40598a760304007805900621494289851101b203cc0aa80530192074424f8323049a01e48fd826104d2099c811870b01ba03b405f8275024601cc6bf8d711b12361c69681c720b21ae2091c0cb030a0d040d88eb90d62349c72b86b881e70514000826104d2099c0bb40d980b20424258815480830e5c06c890e801f00c429d80c10a4a127c0798041001e37a435c812280831494060853b006203cc078807303a2127c35886af0d5a395c34e86b9008205cc093814b190e09847938c96824f322c66491fb04d21c2c6988d271a5e0d3c01b865b043e34a2007c525018214ec01880f3001e048e020818502e606b40688123029633241338d2c808332440a58d24801f1b2c0788109006214ec03980c10a4a074424f8055024a06340aa8127025e47ec134870b05ea087c020815f030e359c6aa800f1ac5061e1cb81ae825f055c1268cd115de06b40688ce304b608dc66f4127831a04240ab8525024e334457781ad01a2338c12d826319be071c66c4127821204940aa818d0a4a47ec130826904ce1c2c10f8041024e35540eb8d70824f071c0e28d7681e7074424f81270d72395c6f486b101e604bc0a88c8704c209a464b81c7192904be000826104d234240e38d0281e704bc093818d01e60154039819902a233fc0c381d781a206b20cccc8723f609a43858ca3192a003c64f418780e6055c57791fb04d21c2c6888d03001e3432097c12302a200041338d0a8247321c1338c9880630304292849f049a048c0ba81850b3e3c7435880310052395c35c8127824e05140a88c8a824f33d40a58c88824714ec24f85250102055c09186b91a4a052c0a28c9115de38ea091c08102ae1a44091867b02a208ac1138aef1abe1b046aa40c981820c8c18e864d049a49844ed864708b614ec801870d0a4a054406440d9866e237a064c70b0c96036406441239cae37a435886730b3e3cac64840d988e2127c2578dc906a214ac08881230d7e075c0ee80d88247006c03e82c905c6036606c8cc919be0ba466e40d9831e03646458d25005239fa06cc6b91cae1ac42cf8d5d05d23562064c70b024604442388d211a76333c0c380c5095e37241a880c901b2006c16482e323950366325923f0d7d0326238864b1fe21552060c1d1093e0c8c190864d0c96191c12680d90e1a400c4ed811b03aa007c00c80ed01ea03e407b81271a4203046e183d70e1606646a68c8f199e1d8469d40c180aa276c38684710a7a15146a785130a220cec8098f6d1fba030406f8ccf1a92323c13d8193005221f46a6903307e63c840648d530b2e0eb2093c0d920060c8c386811b01f203d44ed883103a21934323824d025e066429e8511024e3ce40ddc58d0e89049e190824d0646074441880d9200604bc19d86470c9a049c386811b01ea066429e85110a263db40c7801f03aa006480980df1fba01cc07c89db08e214940dd82eb045e40cc79083ad0613154c3a241bb8182127c1ee81bb1e4a17bc2e5874483770f740c78073037633ac6648c8719e2338c6728055078e427a0ddc1bb014e326c18483f9063619fc3898444861309ec6c6422f9b12328c6d08d9f00a61bfa0ddc18f045e106c6998ca51b4a063421181ba85d7192c2cb85ee845f01cc0dd8ca519160fe402a8666837701cc02980290d0a21f472b8d331b1a40bc1988e368333371c456412fa0061c3408d80f901ea03b400c89db08e2127c326864b0c8e)) (q (ReplayFast.packedGroup 6 0x8bc7c689a6846f1354299807707ee106c06a87b51d8d07361918321063a08dc4224105820a33da0d7c4c31ffd05b6191831d11aa0c8446b816d064e234a0b6c32305ea206a082c16f020a00840b64031864607340d78031064208de423832d109d06be17a81ae845f0cb44f141af839a06bc19188d3035a26740e8899f0642003c4cd89a1035200c40ae84c308d20a244d3416d8c6a1d640b69101017611041d64211930e00942ad901c83af0c2c0f281d709a907961ee82351e35075e27d8aca839b07340d7832103ae042c46f82f5103d075e0d68321158e07360e68109035e19347cd810b14660734084864d1f36042c17a88a0839b229c01841c781361df20e0c5ab0b5224ac04d892c806304243268f9b006106ee7d689b6835f19340848f9b063a0c8c0d78988836b042447789a902163e6c53041af801e0c841938109064619340d78f9b13822b1a0d7c1d106420c9c3108323035e06d448288d708d23a2c710863d03c2158c2a3876d12121c5c7dd857a836b042c4e141af86420c9c56381ad8c9a49a2064cdc30ba1016613b829a801f003c02c83270191066621983f08193003c02c831d12fd018e1988aa4808326d402088fa80b3003c19180c9063a0c840e88059063a282a02cc6470c9a0cb452188ed134e1f0c02c815d1be61b6c370872d0dca1aa47ba817b02fe08d40d2854100c613d426984d508d20f741ff8e9f145e1c3480189db0222175c1ba8f9680b30424801805882ef144c68740c985ea032431a800f03a20c8c190864d0c8e066408e81ad035e05dc29e88d9016602ec09c8d0f1076375c176847d08f6087c8e08205041a00946e4805123f6136a0bbc4f5106a22e44528177109d06be19190a8835b0324196800e83330cb4386900302360b0c07a89fd0c6a276c801810908e219343238df30dc21aa441a88b91c5206942a284411b91056e00c811a81930bd406441238042005c09040c9863a21a2060ca7d0bb22a6a007c321063a003c09180c1035a191c325864d0646074406490030212276c386824d02b60b443718777035e06d43f08198836b0b4437187770dc21aa436d872d1d26243c5698e2902ba06942a084f509a617c471241af94d63a4c4ad41ad855e0ac4159901d1401056e7f88321063a074400786470c96193419180c90182276c386815b03332b9c5348191a03a06161a8898682b7003c190831d02b606147908adb031b176455f4185955e16ac43b82f50f01056e2d190c90183154c00789db0246191c3268321063a074480181091b9215140d28a671be61b84060890a82470c8c19089c28193276c801870d08e218bc9119261079a0d4425a8d370b1a06ec8cb811b05f2053c164854503ba370c2eb400f86422b1c064864d0c8e150429e81d106460c84325800f11b202ec0cd883b1bae056c0c284510245061618286351bfe0bb41068f4682b718bc911835b07a216ec7a3400f86060c8418e832303a2003c0648acf0c9a191c2a081a5049a056c0c2818d12b627144208e290d4e1b7c8e9418d898a29744dc818782ba042c528415b83a2032432686470a82437c0a4815a82bf17b47b1415b8c8e193429e844f1bae048e1d1853909b503260e88323063a0c8427a80c9024621d2097d1671551048e438881f0246216a093d16714b9048e234815a81930c84572832103a22b3c09384f50642057c2fb8469120605740c384d507ba0c843ed812f05f22b240938513024613d4064830b0dd21e2482785df0baa17447b1823d06ba36dc7a340c987ba144411a85d501923c920c3c323064226f409782f91592049c09181d109ea1cd439986e90f0e3dd482782350bbe49cc2ea8dc923f614e40ca8fb082bf049c191812f05f213d4190815f159226f4481861b0566057426987310e6a1ccc3a986e90f0e151c7ba904f046a46a20afc12706460c8427a815e830b243426288fe82bf242c0adc9c302ba057a097c1d1063a13d41918321025e0c0c0ad417782ba11a46fe8df282b70c741918321049a049c48583371426056c508415f89a6042c7ca873082b711a40ae84d30e621cd436f86ab0dd20cdc3bc8f7514320acc0858f7d0502186c16987530066379a097ca1b121e29ac4e38ad315961404234815d09a6433c398412389ea0744191831d064219343238545034a048c17a812e82b328048f489a8825f049c1908686824f0c741908a668247243c53589c715a614040ae81c08193175c2ea860b05262bca060c6a91c522b3a02ac3b1138a2b44420887e801f003c17a80c08083042c545403186460c744c4400f81821934323800f0a8a06d429e851109ea0c740e8821102da127c1918321049a0154911814f0292054c80180310082032467d8c8919ea344c039818f00a6033c35c8e571bd20af43398d1b2526164479c8d0c8193032419880d9933223740858a06819326dc47e810b15190106020832d064e01664d388ed021628da020ccfb00820cb4193815d148500c602c8031066e237c4cd8a131422042c43f40c5809e15cc754405982da298447787c51352298c08580bf19f6322467a8d13184a09d40ad81591f910156323864d0a8a14f427a8055018a23bc50089a912b629ac158862100b103165058331136e2a9447e82b10c42401c08480c480ab01541938055034a0cb452189a711da05740e0814f018b) (ReplayFast.packedGroup 6 0x191c0bf803500aa022418181bd023a191c18191670352049c097810b02b2217442a815d0209056623484c109161c743558df110d104be18188a0824f06a41588127064e2182093c4690216061c168885d21ea1b82044c303106101560e88055060620a202ac6470c96193418e8323006205fc0e880550606226a02ac64703a2459c18188830646191c325864d063a00c40bf8303023a05b40858035008206a4190800f037a130467f403583a2003c18e8323006201040b6824d006a0c0c45840358c8e192c326817f006a0c0c4324035806a0c0c4154035806a0c0c44e403582ba127c234810b030e474c0d386db0dc21cb4354871b1ee2134c1968f7d091a10841fe80350112141c39b86788083003c1908ad703a20c840b68031000e0c8c18e864d0c96191c0208ad1120a298c0bf8ac300aa2b3409784c11501015602081d10642191c325864d063a0c8c018800715a205fc5618a63120a05b477f8aa90982225487b4041800e0c8457186470c961934190831d064600c4020817f158d0106007832102da0c743238055098201043178641024e05642e282e482b305740c391d30a5245d436d40418906001c00781d106460c84126895b121a05740208e130a861cc202ac16d000e0744191831d06420934241864d02b2063417c805512b506360c6871d0dc643a46f9885a831b43a47ff41598906056443f818d1081056647781b502b2071e7fc8ffe831b042c181881e82db0c8c190816d031a0c0c423418d863a0c8c0b689b3109a0be419389a282ff1d6c0e382f90c5e3d140bf92310319071e7cd8f4502fe07540c6c3cd1a6d05fe3178471031905b6191800713f500c6191800702da0c740188321136a271419689fe8083466457340318642001c0b68ae3000e05b418e80310082018e0318a0c80830c740b6800700621f5c0eb817f10d500c600381d102da071c018800f000e05b402081d7045e098e7028df0845f203c1938a4902fe22f20ebc041001e001c0e8816d00620c7411781d684c311a47ff8e131ee2123426084f907f615ac01d836c83af075c435422f8082003c00381d102da00c418e81d71532281417a919a83af37cc37086a9035a05740e3c32d170906b619690c717250106003816d00620c8c18e810b035a01040e0c32d16b5063693084b482ff193432584710dd60602018c007006220cc0b6c6470b9100c600383031279001e0c6817f02da001c0188263098e07043d5419188e206420e0c5a90b5607041908ae083830c8404d8ada832312540e68f8c831b05fc0e8803102da001c0c6822f1be61b8c3bb86e10d520e9428490c6831b05b4018800702fe003c0c681c1220a24ba0c6c16d0062001c6f986e30eee05fc1da84c7074a18fc71581c7127505fe0b6800700620744326864b04c605fc193818d0322075c6138f451f363c8413082670422208a133c7990bb21e42130c8e30bb2239a108c3710706044410841d788e21e3c4708267104106466f986e10d520cb46f88af90c9a309c790818a831b05b4018800702fe37cc37086a904c607440c88df103190646018816d04c6449448f418da24a0cb45a3417f84c605b4018832103ae44945578ac702da00c40038df30dc61ddc0e883210c9a192c7a283831f363c840bf8269031a1f741308876831b176488e87d9157a154c0c8417f9be61b8435486db0e5a0acc1908621200e06344848acd15760574714817f0a520ffc26a4269942a176450742679f1a060424a83510dd634da0ebc1d10642098c0b68007006219340eb8c27155d075e8928df30db61b9439682b31586240c0ae81d684c7003c1908ad7000e08be007889882f741cc72f8e6a800f0c740078a97045e0c740bd803102da001c2618a88800f0c7487e88f50352001a117c17b063a05b40188321224a29820e6c3511a6d05ee190831d02f6299a0c0c4711f361afc1a8849482f70c740b680310c9a192c0bd8181098e23c47908c2711e6176447b41818f1a11c440e8f9b0222045424a81810eda1b7416882af0562237431a83570421060670c88fc82f705b401881a9039a001e00383431d4a1bdc2f99040800f0c74117800721e2186c5514007835209ec2b382630c7a17cc16886e10d521d0c0bd818102fa452c29a818f083a101434680070d6d098e3b687750d4a1b743a1818124c614d420286b6845f06a413d831d049a18fc711876d0eea1a943a1817b0302452c29a818f0066031c20e84050fa2377a0e6c4c7045e193418e84c7039a21747908c27046f217c2ec8866845f0c7432687c71e42309c3e741cd88e2193424a8f9b063a192c13081cd140629ca0e6c64d063a3c846138a9b063a06ee2ec8a7c82db00c400781d106460c74190864d0c9605b40e6822f136226a44d781bb135a11c47cd84950f6209844cc8331136d06ee0d484c30e8206ea117c323001e27b40e88323064208bc4df832d13d508be0e6816d06460c84018815d045e06a411b8263137a130c7ff8e091c25098e1908323006205b40e6822f03521ecc326864b08e23e6c24a826113360cdc4e34261822a11c431a819106a2182c37a86be846f06a4130422f82ba38a435386a30d561aa438c872d0e8e1bec0d7822f137a08dc130c4fb138d08de29884d50a66131c1fb9178845f05741968343064e0cac194822f09ea452c2638236845f))))) (q (q (q (ReplayFast.packedGroup 6 0x20fa284c50915451c862a591bc8e3b131c45e471986f20aec29547038bba28a2346c68d13051bee84b89e882c70bac0b18f6a8def039c1d246f58b562e62375c363165d1af6262889e824b024420940e1824a168c2a690c91e5e03841c283810d7a16a44af85dd15d11af609285a30a9a43247f88f2f01c246e48a086bd070a2cd21aac4770d810be62ee89d681c304942d18f2f0a9a432417c80e116aa25cc2d48af106fa177458a40e1824a168c2a690c91e5e0d5437a85a90dd604942d18f2f0a9a432437b837d0b32038479746f7824a168c797835f23c22bd237ac2f9024a168c797835f173e0d548f08b6e8dd72c244ca837d0dd3177459d459992fa177458e42f9824a168c7978f7903e645042a683550c263fc431991530bbe0d444c382f905ea22d445588a11192140c25d85988d9748b4345435586aa0492364c9f11141100e895893886ab18d43098ff10b4615347bc8f2f0d6e43248a086c124263f141aa82bf08051b060f981e900491af62a5838b0add0db6263836c8d6f184c2a68ad88d63177458c46af898612ec58d46a387021a8a356c2cf13a617744a246ab8efe1222354c63523891a9e893826e8d47168c8dc8ff10aea18242a8831a8d3f0ddc2ba457d8afa0ddc7c443e387c6148234ec54f02fd06fe05880bb037d1a5e4c785dd1665165e2cb88a88d2325c42ee8b128b1f3eac2c78fb48d1b177459346899176130c44f468789d2193a0d6c1ad16ed19e623984eb0ed203dc2734383815a3fb2028c38300a117c625480248adf18546d691a48ac33ea43c1452f967e2d22295c1190be113f627984d3092e12541ba86be89a713cc23a8dad0d7e0e1c24e44a9a4ba125a231c8af09762292092c55508c615542d5812505ea221a092c3a30aaa0494231c5a505ea2312092c2f509fa0bc4092416f81ee05ba092c12505ea22aa092c55505ea0b2c319918d08c6075c2b78879116a14bc43488c9057e11bc28181250e5e176c269852b107d0496281846f041a1c8493a8125095114be19688c888c719e417a82cb0c6615842b7855508c64634836876d0ed61b74297820d0c6621a445a82bf094a23222b0c2f51c5e2282297d0050a5e158233fc46513991586744856123c519f62ed899088c70bd445e82f511560bc433c855505ea199c23144fd85de2132231c5ab10f2187c0d4906d1d4a118c3ba84fd0e8614d413d85db0bb2482a33cc2f51061199e45e84bd1155196e2ed88ce8c83176c4ca45f1822600922e5cdad0ee1165e25d889e8b1f0dc435f41ffa30207fa2b7c6151f561af42a991968aab0bd446044ff89fe1112280c31d23bd13ee2b7858f063215547f8800b09f6140415385968aab140451085550eda1b742c7856f0572273c158859f059d0ae612182b88b3f078490b4597848642842a985d703da0fa48b0458f94422c241988aae891f11c4277848f200504be285812e8b1b13c42a2457989de37b22b7ca7116120cdc51045558c763a4c3108a248a8717ac2f680be8a7b17ac2178f628a6737747b1452f88ca487a155cdad092d066e1518ee2827f066c09f41b9816202ec0dc42a585560a92295c1571f25141e7a884e48a032c042ed895e89f72ba42ec8b0089f3090c8a280aa814b02941c3901689ab15e470144cf8b6e3eba257c2eb242a0092051c3912246059c05144ab80f2408c0128dad091b0dd48f3448b852a046c757811c82030334080431f89e20c7a241c4bd0e0511f62758fa688f7393433691f088c313341f8445b80ee01cc68f444f83e247e2222c4bd08c511061be8724887b0e043924421a09a18247c7441f897637ea202c98b0bba2cba201c5d10bae0a4492243ff8b7e0e0432086451f710ff6309915521d90fee30a919709221b121ebd17712f212ec4b743b1800e09aa1d2c07b21a10e5e32186490a790db65c78afb16950d760038272867701c403b8ccc8657187c3ab43299b5a126a191cdff237d0c6e35f849885f3183c175c48108fe0092174c545033a14f2172c54d05c7057c26d42d3815610cc7bd42bd8a9a4332144c4bf11550a068e98b5084eb36c45c78b71096e2d5a134c9fd22562d62133c321121624fc19688f884c70b8414e827b0d3e1b4a130c55b0482174a0c7c193031e062468e422f9b56174a108c31d048609ba0ebc4bb114107460c982e121620a0a0e0c07d217106d605680bb08c106b65b18b8a834f15642ad86be831b380c2978f8e830f1854794417f9a6e375a0b6c96112e61314261895c82b300fc938412f88f212d2093c83102162132082c41f21cd0226074846080c7104c84d840e80ab176c2ec89688083078474440358482156c50e403188ee046a007c4770add001e01a8007127a003c00381d1006a01040b68031063a018c54c864d01122d3440783271492015445f408996f6057408591d30dc21aa40d6406383a200d40038b81006a001c18e806302ba2a82031c16d00c6042c24180410352001c0e88035063a163c35386a30dbe1c643968089158a2814130843c8113474c54a406380c60c7400380350082070454540638082001c01a806301120cb4511408980c6010400381d1006a05b432682f5116e49a41314063863a00d4003886b0c9a0c7401a80070fae0104018806300ab11c40c88f9b0422125201ac04102da00c400781d106460c74190864d0c96) (q (ReplayFast.packedGroup 6 0x131449848218bb22cea1f8ce930ed636d43b6872f0dce1b745c380c11be604247d5818b104238047ba921d1f0d0b4e1218b0f121e22f400b847d05a6182c87942d381560b4c1f84917922e24c458a42819d261db436e80c1050224ca2bcc6150af1258e932852092c3177c280495d8bb2275a075c60d01d501ee03d807f09c90a2e14585db12c9256e2629050920f241c4b5436d86da15124aac5df23d50c6e238831a928b13bc0c8894490bf0cb453e4205840a111a216c46f23c5032642f81b90a2214fc21680c890fb142443e465d85821972354c4711f3612a43544945a0061c3423886a983aa1aa408d488d911612ec446493b9706425c5ac49359526425c54446fb8df6277a17cc2f9128d24c60858ffd1a0218e2497caf706be11a4085917123d124b64b991e9119d2486712905d0566282a48fce0d05a243ec519471d8e3a221a48dc1091f55141e4f684c7139d0a26144888688730fac82684ed0156136c21c80bb0a0d09fe18e824304fd243e5878049044924360d080be92073de42db8902921718c487649099676241e2ee8994920b0fac82684db10f610b4031490387c215348fc887491ff2c8c2ee898091fb0f7447e42b79eea0c2c15b89a291fb177c7c846878cae1a1a47dc4c5212d23de2d18f7881072c5c041897486d30da44bd48ef91de254a47ac24104fd1fae7e7887f0fd6130c5a841df8c1e077c6d648f1962a17744b948ef8bba29f2471c94f0bba28aa422c5b5108923866db854491af235c59548df96d62d4a46ec4ef236123665c4893503522b7246bc4b7163d23562d18f2e917f22fc4c948d382ee36da431c86316710d5e12080da85af0b5c1ab48bf8bba2ce245ecb0f008a0892449c3db073e117a394c72911251a5e85686968fb31f6425d84c515e91ec623983eb0f623eaa45cc43909b522de21d8e02916339bc20748af8cb6176c0ae8980914f176c4a747eb8fd6176c261897285df2a6c2ed895283e30bbc0f848a58bb22b02437c5d90bb6259a3f9ca4f17360cc456e428b85162c82227c5d90bb6255215cc37b243107c615c87f3089e07c42a6887490a336cc1f584da85fb25642ed8ada85730ae417d886f05720bec42882fd114a0c9c42b48a585fa21a244fc5db0b4a264215cc2b905fa217244ec04d008a065241fc5db107d226e07482ac91330ab411948958cb2193a444c5db12e5075e0eb88c690eb3ec428e85d0841313a4104483390ea20ca0c3c659030d220e25c892090ff2e1c3f5c5db13091bae2ad86ea855b2a1c15646eb8fd63bf21a4c3490dd521f68b48b9083e307c41f04399873a0e6243dc0af016217ba348c6910bb2176c4b14835886e17ba1ccc3590732136a06dc0db04d5142e1cc839d09b5082628582088fd701f405a88348f471fac3d1424b8bae092c2e8485d90ba20fa3bec77d17411b2636488c690ef49fc4634875917e06a443d480f9126176446047ff8bb228aa38cc60b0e3215ea3fbce9916fd1fc63f887f7101e12dc3ff48718bb62932436d28f064520d62ac88351bc617ba435c3e90bad219e59c85d9172d21962ec8b3c90c70da45ab440580aa10123aac5db172d08ee585823b0eaa13dc5ba485d8bb6230242dca550c751bae3758b509063216c25a43c390ba20c41e483bd07863272430cfb1206e3e4242fd03309b52176418885d077e0edc653485d99420f146cb485b81763922418c83110b60ee41dd8caa90b732941e08da28f6b366c3da8caa90b337747ed8f9090ab13cc20a484f8b223d8a423cfdb0ba1001600285d2908b37742c88f9084970a4412548358ba6175403f8efc9063366c6c983c7193d20b602683929057366c65583bb24aa368a3dac3bb1e22368a1b6c42b0a8105c60e287b502d505860b88b651722140c0b04171a2d605c40b0413595f60db2097c635026a04ba1b6c36d15e11d2e3a5863a9053460429f482785d23a32411c4bf11512076228881c904324cc0ae8b7c903f1314894481d9f0a16f440dd22d081d1f866348bf91f32044408a8f828fbb11c48f347db962212f458647d9968212fc57847d781e20722365d1030d951f46634838524ce457c26947cf8cea199415047c7858a08fe11f90f28f8b1b0486e478f8f1e221a3e1c1eb0af51d162a587448f1b43a44384127824e22823b4c82d222a21da34fc60d0f191a762e187688c57152c34e45bf8c3e18aa251c623094501961da80648b1f3fd42c744f9863a13e207fc5bf01fd0f9e27683e68a9f153c34f433b80e60cea395c4750e551ed613c8df484ff09fc2e9405f80ae017a082c27d020902967fa80a480cb0f1c03247b398da2f5a3d8c4ed24dd1e6607389308e43456c8b044918b6e1c821c7c8610976218a1abc60f06ae12441c747918c6e1a242ed883886db18dc1b6478f898a22823c6c2bb0a56086480a4789a2fa22ea3b4c4510ed11df65cc85a5173d1de61d181d68ee3195c0db86ee83af075c455476986fa3e123b1ca47098628ca3b0c0e1149a1694529475b821631d2201c403230d1d665a884bb16d11d5e4f684c313bd1d4e30f862114711d1e13c92288d8715a43614741809612722f4cdad092e046c01283710651125e24b85e90d7d06b65ae81ac8a5f44bc29747379496130c51b46a78d4e09aa39ac10b1ff5100e5aa8403171913ee31b84fa8cf319e47d547298bba) (ReplayFast.packedGroup 6 0xadc19080b3024a0b4e1218f7707fe0b1c8ac809301e60892092c3210b56157427d8125074636c2092c63d0eda15942b3871712761bec1d989348167154c27681db05a60fac1f3815f1ec6028412080250166150c22981248643169420142b78642093419f83f30a4a13c432b85790ee21144327811d024e2fb41538be701aa0a84904844882df01242d581810aba0adc19284fb1e4205bc5c889fd16e612f42df416f856e01242ae81810b560c9427d80a51e4214640b08ff102de0c6419a866704ce383c08386bf0c1a0dfe124830e866b38643b685db0ace1b744a39131129d05be1bd855d020e05bc2b282ef115e352a192c32504d224fa192c0490b56157427d83251b620e8c44f426984d22e42192ce190eda176c36e8947125a253a15bc181009216ac2ae84fb0ee220fa024c1f1064a01244fe82b7088e296215bc049064a0c8419a818109e615e44fe918914b22a8c490863b090a04243b681e10ac61b9c39784311f360a9c232887d04d6448c11a8157056d0cd6192833507c601240c083f106fe111e2cf848487e313c46f686011eed0f8e0248b59231224fc085892086ff23b439b8931146d0cd602489fc864b0124320430b8bb6251a169c09306fe405a140ce0112aa40420edc3eb09f101260f88048814b0fac2398f2106f61c4489181a107c501260ed8181014a13cc02482811d261dac6da876d0dba186c169830b090a0ac470681e10ac604243b282a721420cdc549846f1f362a3a185c9e913da0cdc700896113650b4e749876d0bb6060427986dd0c36251c4c08485056238342b181090eca3e6c237897c83b7029402482810302229c0d7c4f31d261dac6da876d0e5e29043e088e9148e38042ef8857214a09840ed850114763a6c50540a580920a0474987750e861db439787170dba02941698167090a38340f082a721420cdc4c4416791b627a44ef81af13d901260c08e930eda1b9c1f5804902ce11cc388912309ea055c3c285df0a02175411a82b705fe21a20b3c049050202940c083eb1d261db438b86dd02ce182423c80ab066e36c44d98989123d059e7c784f5066e1e142ef8501152e23e44d9912b1511029647489a314661d8c4984049830201242a982b308e60c2a024c18109da241430485470ab2156c891830b114e3a4c3b5833709da1db436e855d0bb619f417789470c520c640b387b3014a012470e430b914e0b4e749876d0dba176c4968946835f130c0d78ac502e63eb2140c18105020b4c2788ded0bfa195c1908dbb056615e418f8e930eda1c5c30d855d054e0bfc08e812717e608a42de90a109f6248418542d3830213c41408ded0af20c7c31b82d2861727a411b89de85a709342ae82a705fe04740938bf317ce088411882290b8e2f8c5d28be1076a00b43a342b3a09a3e3c2ef8aaa8503060418f85db030213c4749876d0dba1dac30d894f128e24b433f8615065e254a0c0c55d030108de1b388fa830317644358a2b157e0cc459d40c1858a111a040c1f10502020415f89030d210206481808101820a040c080e10aae24cc159861f0c761db436e872f046e2a6c6f98109170e3a6c7d5818a856702044818b6883030a0448188cb12060204140818115360304070808112060b4c49989f716da0acc30f8e250c7604243b68fab139a1b9c3978b7f08ca18240ae84d706160f7411a85d683030604196890301022a6a169c081120608da140c1f10502240c0c08967120602045cc890301022822140c9030102030411bc6370eb22202060c1f1030208dc2ab890301020a04060832517320b4c070808112060fc2192c2f5106d0a0611b90030212240c0408181095e0304070840517320b4c8828a9a818302044818a4d064e101416980c0846f08dc07089030102155c202890105022e6211bc1810102240c31b823716a2293444084c509f60e8c198877c846f020448182370aae0c94085905f14990c96040890316a108de04089031265060632e890301022b6a082c007064902060f88081020a240c4b341059042217c04085d90ffe038432e8e9311e61dac3ba8db50e86113c44b818109d604141968abe820b186c52f87c90f9629ec53c81a90df238047d68dd5066a131c082418181c23a4c3b6872f046e0604196910515722adc0848e9b1f362ad20c0c7cd030108de0708ff50302246c882418181c2186c4818a5f14f606a437c8297030213fc53b4181800e09ac1208181046d217e42f88208cff19fc6f9485f8102240c42f896785a6101242fc5d901021ffc070865d10be3a4c3b686dd0ed6186c4dd8a5f220a19fe74481090ac619fc8f1408183e20202480c2bf1eed02062ec80811675232e15f86919eee1012040c5d90ffe03844818e930bb61db435286dd0e2e240415f88cb095e0204348895182160b542b5911a810308947c9808102ae3df458a48cb9eee232a480c7ff01c2176432e88f310be2acc4dd910714bd113e2ed8951089d23ce480832d11e5259626685388fff1764410865d0ffe0cc455f4951865a2542435c2ff101d197617f8903101d16fe4ca913514b1155e48184af92ba27ca223c55b088d02ce00980b28957155c32e448d893e16fa1ffc55910d5099e23a848c81ff03fc1ff4163863a099a02fc045095500de01b805e816702cc0b1448b808a122a03dc07b095d0b9605e82e4917b))) (q (q (ReplayFast.packedGroup 6 0x38431f876d0e2e17644eb86fb08f2154c15989fc83ff07bc17c41db83b60be40ff82bd13e507fe4ae81db83b6083c13381fe841f1ee43d889f3009212f44f687cd06f6228c29941db897a27b43dc87b113e601243e6918d13ca076c4f480e1070e083c45186390eda1cbc341809306151a0e42a84a587ba369c28189fc841f227408341ff8f6227cc02481db13d21ee425e89ed0f9a27948c680e103fe083c45186390ed61c7c25189fc841f1f342798451103507fe3dc87b113e601244c384bd13da1f348c689e503b627a407084f30aa615bc10784a5032a041c07d81ff13fa0254281868304c1129631989e501c2228c31c89fd094a1daa299c7b113e6012407084bd13da1ee43e6918d0c721dac6da81db13d227941bd8375075e14cc4fe85df229d1f3630a89db0e1a11c47908375239a251225ec7b113e601240ed89e901c218543dc84bd0c7e1dd43a187cb13ca11c43ee8375070e47340c8884c8f97236c8b281a905e2270a3d8c38511aa27f4094918d13ca0e1431d876b1b6a1db4397809d13d2140c237914f11fa13420edc30b03b61ec23e4c63f1b5e141e07089a2897b149425e85071e4227923a5c0452219161e30e874b0b0d07de011801703ed1f0e4e489fa840f0334103428d828231f2057c0af051a20ba3e0c053077e032c71a821286a70f4c09a41ab86a6422429c40d181a206aa109c02f04251ece2148e908a373c547da851a8ecf23042d288c681f7047408d80fb09291d960228f2d05f637da3b1cbf30c9d15f688f809d0a9a0284124838900f5153e2a786c10af9107e20f91e513c91cde86989fa83cb474c36d872d0dca3dc40f28f748e2313cc19446f990f63734353410382060b22379c84b0092231a36bd0ff0dab01243c046cd9e46150a149c2931b560012362c8eb021628d200ac01524951abe07080488ca3295c2cfc04914990af615e854d23ee026c43a44fb89f62522143c287084a3b1432886f281df03bc0804135922a1abc3628b07026a020457485d90bba2c040f7895e826b1b14583859f15e2042c09a89310f1e417c17a8a20826b1b14583859f01c228848c481348b3f1b34580838511aa1b34580838509e61b1458383e103c204a424e8af50212187c2cf413595e2042c3668b010d8a2c1c82e905b0b4604d43ec8f2f1eaa24ba366c6c5160e012458480e11d261db43488af10bb6257c3f18887006a13f2362c303110d1ade2dd8d3684ff153412183e104fe028448746af83e2273a348c7170dba2542346c1f503d6009233fc0ef210d19f646b8b168cbb09e483745a7847601240d6c5a7035a2db2225c86f0d1910e60e781f103ed1046276843912090b9678d82e51fad011e1be83e10a9a440c26d8f1b0162112c208804721011906238837907160ff2303cddd24aa460c20745d5863a153412190d907fe1c82044c007011209ca2dfc76d0ed61cbc6da82808b5716447ed45a7835a1fda16bc61705ad167e73c82d48af302044334567803e004c0fb45658aa21f0a218cfb70b1e11cc00a8de1086115861758f9c8a4713bc2e58dad06f21252031c45109e2169c17480630a450dce39291f90d6e0dcc360455f8b6e46ea19ac54d066a16dc8de433582520e1427987e122be07cc19483350d7d155e2db854b0a9e45321aac2670bc60d5493345478a9a4132284c42f0d9913fe1bb8389130d13ee4ba810b11a113560ea86d689a707543954035858200d224cc2a71f9d018e05883e5089a018a018c107113a00c224bcf1307221262229c5610e9d113e0238e6e888f377436a841482ff15640bf443183ba036a01ac1e700690e0e27988b110a906867c7904d0142448c1c181a10381100e7c783eb04d10fc635787da87c70fac7019017049600547374393809607da102c2bf0409064679084f303210046008801d0726472219acfdb214900c67078031020d0c9e6d68496801f13bc0f88f2106f6383c0838195103a003a192c55b11e90c860fb81cf1e050ade1f584d484d322e42e8422587d200920c6c479031906065dd876717a905be85285d304920092096c637025901260f8804881d70d7c2b640b389e6134c24b404981d616ac2ae84fb01663fc40c0804902de09a4169889f0bb626041d1897d0abe159c112426981663fc40c085db05a6251a0b7c0b31fe206042ed82d3129d012602480eb0b56157427d80b303023edc15b816f066224fc1348b591eaa38bc5b942b7830202cc0ed88a6809302cc7f880490302176c1698958844b11bc67e416f8bb6076c4a340eb8092060405980eb02de089424281e1035e1902112c049016603ac0b780490bb6060424281e1035e0cc44ac41af863a090c11283ff01261c820b7c9fd0662270a075ca59030202cc4d188e91d261db436e88a702de042c18e8e931466076c0d780eb148105be1688125855e3dda075c109200628ec07589cc816701240598125064e25fa092c93714cd02ce0598a0b065a2962059c049142d02961128f7701264562024c1f12312060402485ab02de15747f884fb01661854279837b014a090c1ff8f770c1a181c16391590936024c3628224814b060402485ab02de157427d82b701660294790851902c204945c1850917223dcc5b941258b56157427d8f2106f6049417f8666824b19ac2b285df1b3102ce0c080490b5605bc2ae8ff109f6) (ReplayFast.packedGroup 6 0x2248cb90ed0d3e0b2206dc09100fa3ec2048c0ab200601f400c80db00f202440b385110a2602fc171815f0c06069c0f883ac82cf02ac4ed840d200601f4238853f0eca12d46eb863110e9036e055800709de1854209853709de02ac209870d13b601f423888ad216612947f885d70482059a055c1bf00320c140a280db1f6a0b0c29c80aa85871fcc4328a2d06622292055c07d003201240bf80ab0f01036e06d81be844b23642ec8919158206a459541bf80fa3e8c7d5801906a214e41c8804f010213e487f40db80fa10d2044cde1064901f603e808907023c84407408983e2276c7d1807d0112012c08d80f507463ed47908227045214e44498def10f6375c2e840899e8a19148b38f210102179c433407d80fa11c43318f21000e02240df80db04820e6c18d41bf80fa3e8c088839b01e502267fb82231fe501f623886631e420dc417f807d09de13ac24980890586089486281bf1bc90b0e0988ff1004908961d1807d09d60dc47908dd7030a14e41cf823d026f17bc2e840898ab6022203ec37108e2198c7908f9b0222129409b858f004a01f40c2413786e23c840038615048209842eb818507da10c431886f8811309040c2401980320b041618089026e01fc1ac8024826f04dc00c860b0bae01f404482c1058600947c683a704d104de0448019058607c408d8136833301fc1124089826e013402580450e1a066479084f310aa105c1f2808883330bdc00c81370096182c8128578826f3eac00c81370c162ca423882190a7217447d1804f067a020423d8866830b174c0cc85d6826f0064305928f00320b043838185003300642388f1305ea40742a6880e8033407400c854d094a11c4026804b23ce15f200cd01d026e153423891e7003e0064010831b101d04de2f5849d05ea07c408e837b079a18d491181370586470404088c68bd7127400f82f50bd607c408e861509260e04912800705ee0bc444a45eb893a0bd40f8811d06f60e042bec08105ee219a24ec2f5058607c408e849306121aa2246c49d00860aaa0e6c625091a2dd201fc49d007e03ea09dc1cd24663c3409d91a2839b11c47d181cd09690ec61d88094875b075408e83ad1a6e11c4418413b8026005c8c9813a896710dc25944d589aa0eaa007c37b001d155e0f884dc801f1c2400780628a9337cc54b454784523cba2a1ce89152d0c160f883048a67038431d40fb81f6127216dc2db0d31071e0e38e0c81a30624068437397520dca283d1030aad05fe2a9817e840b156c1024213877e084a1aacc6906a9137604e89fa800717ac00144bd876a20aa1ccc559073112962a986ea85b30b6438c447b98163e6a239c02d08f61972234c1e11205107e0708e92880722f45a543fd865a2a5a186c4dd0619085e70689f680c70dec79084511f82018c10b84731c663a1c414405b9a3236446558cf11ad605e402d43e381c21d9c5ce437f8b5204d2185c5a911890ace24a849d0c1a11d41bf86be84ff0fcc040420f890a21320ffc0fb0c1240920f2d01708e611f43a5912283bb0bc402440d981b20b520edc2db1fa1063636289a482bb05740f2416784ce17c2097c54323d9018e7db8062813b04bc0818167120602741724167857a04ba04ec3dd13fa186c08189b3013a27a40ed89df11b605747b887310ede18ec19b85068207040c09781ef04fd040e0ed89df02ce21342628135020604bc34e82f882cf027409781db02ce038446a918906be1dfc37d416783b60274097863f0eda1c5c37d835f1e5e08a41f04103825e15340ed89df013a27a44f687570f920acc4fe409d825e02740ff8902813b076c0c689ed07d6059c09785470bbe153405084ed0c26277c3dc89fd013a0d7c1c4837708a6279423c8d9d10a21bc431883fd0c1e0774081418d9eaa27940c683eb02ce41b43b58db5025e151c2ef84ed13fa223c82784f50af9063609783eb0d16273c7aa89e50a8e1534050829109da184c0ed89df065e37b41f18fd706be23dc4ad4167825e076c4ef84c50eae1a2c09a412f831a059c4e189f3025e27940ed89df097641b43b687172232275c3ba874311b6107c1af820f13da22dc835420f93e604bc4f281db13be12ec836876d0e2e438c09a88db083e0d7c0c6911913ae1144701418d93e604bc4f281db13be12ec836876d0e2e44644eb80490eea1d0c39789e90df608dc1af81350f9627b42788451094a103a0b3c12f13ca076c4ef84bb20da059c4f6876b0e3e187c89b89fc82cf27cc09789e503b6277c25d906d0eda1c5c0b390e3139d059e09789e503b6277c25d89f320da1db438b911913ae1dc4426412f93e6059c4f6818d041e04d41d189f9223a27cc0b389ed031a083c09a83a313f2152430e81db13be1dcc3b5874d0092213409789e908d217e4157873f03f22bca107c1db13be13141b3863f0eda1c5c2ec86fb1eaa275a0c6c6af13e5059e107818d13e617644eb804913f244743ba87430eda1cbc38b89fd03b6277c0b3835f21ca0bcc093418d93e627e488e87750e861db4397871703b6277c2ec89d70986149431b89fd0cb2176c4a3800702ce0d7c37d8479080617f4705416783b6277c2618525031a059a107c1db13be130c4f9804901c2176431f89d7041e0d7c3ba874303b6277c261855313fa0acc0c689e8856711a42df420f83b6277c26189f30092)) (q (ReplayFast.packedGroup 6 0x1245c3436593da100c49542c987ae177416442f983e6240a03ac1e103e201d417c435b92e6176c5a8417d898a05f20fcc1e103f10d5e7a08da716810cee7a08da715050c6e24288e2862f168c7de837f16a90b360f8809c85930fc433e4287a17a0e4c0004253895e3a240dd42478102078436e84af1d122a6a10cc049118107e60fc82f8841343c417c420182de216a068c54313d902a60c4827b01a21acc05441bf86f208e20d3c20d05ea29bc93a409b837e026c15f81a683a7177448b41a78c2618cc1ad855e8137141c0d3816f0eda1b7404d890303c23a2453e409b834e05bc3b686dd12060784744809b037e1c5c5448a8f1a2a04d204dc1a71206026c10084f303a508060b7876d0dba07840fcce8911dd074e0df81a702de1db436e890303c20b54084854b236216dc8a641bf813605bc3b686dd120607840d382cf0bee16d4881871720163cbc1af81bf05ea23c44468488837f16d4797835f2206177448488f123c225f20d3c1f10a0e026c17c416f81c23a4c0b7918b0a6505be0b7801901c23a4c4ca81a701c23a4c7e941a782de04a40b7801901c23a4c48380e11d261ba20bec4c7169505be299861d01c23a4c5cf80e10c7e3a4c5ac84c507462c220b3c5dd1659002600487c082bf002434d4037801200da034c00900d1051e0048ec2827b00247a7413780121bfa092c0091fc10446004865e81530024054410180121a1207ec0091cc501e62ed904680b701e402d40db9d6e02ec09e40c996f203068958b44814b26042ed8b7c8147042c16a82011cf10286050825304aa314a050cc3104a230ca04fc6430c960d2c76c4077918e038437940759d16238a039c42b121901c62a980a080df0e14797400980de01cc0df80090eda01c4299861d1026187c070863f083e20040d3815e80df01bc039c1bf00121db4038841f0f5e06fc004876d00e214cc30e88130c3e038431f841f100200643fc84c507461f92038c7bf02ce0cc440c406f8bb62042004c0c900121b9c85d87d280130b2439786dd00e601dc052800900de01c40f082d5059e04242fb847d00ea177426b87e680eb01cc03b809e80e30024104406f801202941648071120601bc2ed85d90f4101c61af81bf05961b740f081d3226201d403783810222451c06d879f0f4a12fc89981bf01c215cc0388cf080eb06fc36e82cf0bea44c43a485db0ada03843ce406f8f5217743f44009814a06fc16582c90dba01c403a800903c244c40378387070a0dec190843902fa1a4c070822919c101be16486dd0012078416a81090e560b3c2fb806f09e6029424d847d08ee1b040514009859213cc05286dd00120e1c1f08e1d01820fac051c72f00e601dc05140c189e61b741c38e1d0e5e01cc03b8855008a11f4051c31b0bb6027e26b87a680130b24133806f0dba0b240df812509e6029437390bb0e5e1a943a4807300ee01c409b85f50bee0ac406082491b5a00245fc832902fa0d7c1bd80e10146027c00082cd0ada335c40185cd09b20a1c66d409f89e601bc060824906522fe46d6807300ee03f42058cf9059a34f2004c06f024a030412480250562002404f807300ee042407b80f505aa05bc7348f37028e116c64681011a8d051e30a85cf1206465c0be8635028d05be0378249004a03dc35f8167067e06fc31b833b0b9e0c142b791472459030615885f500de05bc10c81f90e1e03dc0128903018205f210cc06f00e601dc03a8d430bae03dc77e41f980de102c1f0817d0182009407b831682fb07e40df416f856217d427981bf00de2fe40b7817d08160ca406081f980921ef20bec07700ea35bc1668d0682df01c403a8cd5059a0002060c1bf01c201bc00f80c10ab612ac0b781f91026177c2c3413785921b7403782d102122fe409b8dad040a06fc0248810826f0b2436e82d102123c4a07ec06f0492009420582470c2a059c0df8077205a03f484d907d02fa03848e681370c060bb41108d8b068235a209bc0b1026d05f60b3833f037e18dc0378049060a1e5c2e5817d1015049630682af05a20424395821922b1029636e806f04860d5c1ff812501490d5e36e81bf024a0202192c1e101010c6e039807709ae200a092c1e1024a0b3a164c7f503e201cc352807105921eda104c081037d069e0df910302521f9426287f882cf06fc18d816710220c940244167837e0c6c0b38807034e3a4c40c41a783e21edc0df807300ee038447b88d50f7e07840f787ad2262177436d87ed0e5a0e140d34167837e1f7c1ab8049063601bc0b3831910221efc30986210d0e0824406881306ca43742db854b0c7a1ff40f481f30aea130c48583790fe908260df83570f7e18843ef80491022184c0b3831906361a1c406863d0c761e2c261837f0d461fd20b3c1f1041206fc1ab804900e601d440887d302ce240a1abc31b037e0c9620f881886371f7c18d81bf03ba204218dc1f10eda1b7417887b705861efa164cf7d0f350b0e2349130841302740df41d9823a185492341bf902e0c0c3c541a79ee21fd20b3c1e103b1057e2ee87ee82231e742ee87ba81b717743f640c983e21eda048c54913d901fe30a800700fa276c801870d00fe04a41bc854d01122f1c07c811121d60824064408997521a341ab802480ff024403f80ab04ce3d54386900313b6006400384710c2a036c31885530612) (ReplayFast.packedGroup 6 0x10542428082806705dc07883b507a22efc264802f000a31840668c7d00ba19bc33d8039093e17f41268033245a31c47af8bd904be175a019c00507a231f401c849f0992121c0848bbf18c203340178429076a15fc1ce819b021a00cc60481550942320429d919480670014630816902923f0c0198c2c8337192c0028ff701da03ca0bbc0f107a231f401c849f0c2218540eb41698292185416f82f305ce00445638341183d03c6114813501e205dc5df40f181e204d4090c3c1033503c61148135176a05cc63340cb809e02563098615079639d2008c27924f247c2002c011000a02541158135019606cc21b8eb703362ed2065c0cb012b004400286490bfa17ec0d08607012a086c7704095802204d407883c1000a377432481a1088e3c5c2078f11004217fc04a860104ba43cc0b482650266185400b861702420d34303857f0c96190c2d5859d189e1d8c60d87d718b103c600880051bba19240d084471e2e103c78880210bfe0254300825d21e605a413281330c2a005c30b8121069a181c2bf81b318aa2fa4608859d01e207246224095802200146ee86490342111c78b8095081d06ce00880051bba17f42e841a1845a184c30a8011071a05dc09a419b877a2eea04ac011000a48f409a809502ef03a40b9c3c9077e31aa074cc67078231f204ac00500223c4400b80e90c923f6404a8446826700bc0168c3481cb0f041dc8bb8819708b41158bbe80230f5c00840bb8a5e237a008c22d002102e630a8617024d004600880b90456088c30883b5000a231c05d8c2d177e02c40658eb50a4a19dc389827f010211442248c7681771844463861301c23b64153885c8173004410d8611068e0c142fd86010eba0bb2058c6110c2a0a32019c1731835004600880bb016217f4284401185fe17f40088849055a00cc0088643033606cc3778223010100ce008884905fe184c32186110066066c0d986ef10cd00ce2fe82ac802300440cd8033000a184c2fe85ff080a06840b040338022185400286130066148417a80490a5e31ea019c011033600ca008c2f505fe01ac1da821b0446001400880e5009202b405c86130c02192c3c0896306222ef46268fc3074a301c28f8c2a81cb004400286010c961844072926521fd0396300864b0c222ef46268c3b21fe00b40e2831100c23f0c3368c071c9a0a0a008c0050c9218442ff84f50022138c0b290ff1f1e020205fc3110dad004630986110b4d001600283a9002202fc7f882a4817f004417f80050746039405f86110c2a22140bb40e5845600143088615074604d405f81b5110a31cc1e38bba816b00e45f04011816a0044308861301ca01247e740e58c26033e56d8a4d017b0cc45cc40b58546004400285fb0bfe08b4111822b1db20e9c1d1837f0752066c94681b5026612d409a80050752184c30a8fdd078620b40aa40af8c221854564833116b500460088139000a18041069274802300142fe85fb002202d405e822d015d004600880e51ced00460028615074604d406780e100222c0c0be8177845a31f2008c6490c2618540748ee7016e004422e40cf800a0bd41d186490c26190c30a80cf06da15042a280e908ba004477240cf8c2218544428833185100161168004817f1924321928513cd026630986150f2100ce30986111f9d00163098611000a126405f85fd01320e4c1158bbf005a086c62780330c22320c2e88285085e033c7d88305076a0b7c1f683f1084e030c5ec40cf893e19242fe85fb0c96190c2ff84db1f620ed40308c7d0cda00e43478763028a302425a86b909be306a04cc611000a0f5c30985fb0c02192c2ff800b0efa026410d82231db20e7c6e680cf033604cc25a926514d1033e3088b9d0c26185c3e18993019e1604617813d83c62e5a067cc3f03c60e4205fc4371b99026604c82a305520f5c2fd8601019e02fc09c91b4819f184c308839f001502663098611000a3f3a019c3d70c2618442ff80330016033c76c8177027a0aa41518098827b184c308800b0bfa2a1c32486431ba22382067c6110c2600cc00585fd251a21241cf86811b9a174a019c49f0c92192c32183930436313c0e2803318fa00e43b181d1028a3022019c49f0c92192c32180090ec600e463e40098c2a185c08e4005800a002401986150c22185c100876d09ba0f945aa4033800a184c5ca40098c2603840248b94800b00cc00286130c221df43b0833110ee0bfc56d4005806617f4543800507ae184c12c85cd1906086c62782851f620d6406780e91cb613246e28799030631f45df8c2d001217845cc40cf98ee0ed42e68c83050a184c30e863b0ed60fb452683930b06184c30a861713e62d44314822b08d611b45df80cf02790fb663b83b505be0fb21f8c1c51e7a3d2a1f6c393045641bc5df8e4d005a19b491342598bfa136c21b85d0806717f454385a5006620d464140338bfa2a1c00285df0ba2096430a85a50bb600cc4b942598b4a09643b6820084b316942fe85df0ba22a1c00283ed0067097412c8bd9006630f21f6c6110c2e13742ed8691119d00ce01985a50456086c5df8c4f01860a140e28fb1076a01743368e4d03f60b7c02443e58d2224e21ebc5fd251d0e4e1118c3c870331dc5df838102690e4630986110fe50e0628e83bb18d50dfe3258ff318290a662348484818f031c12a829886e3)))) (q (q (q (ReplayFast.packedGroup 6 0x17fc02c828f1b560bd436488d303ad01663088613172e00142fe864b0c2a185c1358993147a016461a88630812175a04ac5fd01c20a4c117405780e60ed4006808300220334019805d0cea1ce43328c3918ce15a402b80950c2618445cb92a301c236ac62b4095876a15fc2d64083879601ce01985a3001a001430985fd0c2204d4005823300e6048404184070b3a1742041cbb50792319a039c0330b46003400286110c2608cc00586490bfa1804325864308b210a42ce859308ba037413985d30ba236f4815831080c32eb42b48bb480b300140508bcf1792093c5e640578066168c0068082809b08845df403b876a0182019c059001a184c30a842900660f4409a803b175a30e41df8c351d6e0d44416849f016900ee02c800d0066184c1e881350b2a1644214857f0c2a00ec026845d071a037402b800517660efc62d404d826a01642bf8005009a2ecc6318c43077e40f462d8e4d081a19b47958bce809b0fcc02c81350afe19243098615009a111c24f83a7007201cc416805780ae0efc5d78171174501ce5f181710001015e622817117a10136006813508023c5c008804d188a0efc5d7404d8afe185430b8057038a05ac35d8e4d0d6a19b49358bb5176e0d3c08880ed009a131425f836f007201245d282f5023d0136308861516ae121c25c8ba5118e067c0a28ba68077001402c800d00660f442c885950afe2eec62f8c7f1896014c066827b207a05c435d8e811c7a2f5438280dd08023c5c3d98c6f18ce0fcc1a7842307be0494080815f099a31ec0c18c0509623b42019c0050c2218545df8c61187a31f4066802d009a0ed426483a300ba19cc33a86b30cca00cc05887f105fe08cc01d820b0b3a30b476a80ae806730f4016800518c203341da805d0ce61c04359866f0cf6192432586430a4a114403980330ec6121c04084ca806700cc29d8143190212846044033800a31843258643006501ce0028c610c92192c32180390ec601cc14a8033869600cc6164073987a001463086130c9618541398bd904aa41cc1b4896c809b10a4324864b0c8604d40b98eb7012a127c02680390ec50166039800d00b22efc61e800518c231f46e48173015e12cc1038c58815f00145df8c61187a320464180cd005a09ec0cb8425028d020e002823280e717f4947842b001a00146e4801100b231ac5df8c61187a033403980e71ba614ec22f83b507e60174337867b0d6a41cc5ec842718e20d3c1b586490c96190c30b8c7d090e1d8c03cc14f091501ce002805918c22efc0068c3d019a37246358011185a01e433a866500e608ca03cc05d042603a2039c00518c20d0413d86010c9640a414e80c718b209345ec828f1b7a0374039831080b3184c30883d10b8d00ee06686130c22185430b818906820a740d88ac7098623640f189c48067033430986110c2a06241a081b1158e14942618224802304cc5da803b1759003606586130bfa17ec300864b0c2203c400685a300660044084821505fe0bd402c80790ec20e8c2d0853d0bda020c05f4079801a016401982f505fe085400881090b4603c40f086130bfa17ec300864b085201e41d185a10bda020c18886d481073f0c37b815480f3168c1cc86110c26185c3e18ebd093e00e4745405980660bd417f86110c2a01640578a3480b300cc008805905ea0bfc30886150c2e21040c683311281016617a82ff0c22185430b810b1082063419889fe802300cc002821500b2053c0a48ba517ce2f8c0088bdc80b3003402c803301e20ed403c80f30962127c309821502aa012c17a82ff0c2e0014300864b0c2a076c86180ed0ace0c440c7824d021a043c0918bff18022fdc1a080828247184430982e10ec243fa087c00518862fec0668202821b001408640f38b46185c30a8ebd0042048c079410d97662ebc5d58263174d03ce86281a30ff501e6019800d00b23fc407880790b460e6475e40798c92184c2fd86430bfe0e6c25a8541028a04c45f78bdf17e203cc294887e80b300cc00680f1076a001410a8079028a053c02c8bb317fe308428f8c4280b300cc07883b5001a085403c814f028a15fc02c8bbb17562ebc5d380050bf6180432586430c221854176834b21ae0b840cf8ac70976286202cc03301e20ed4006839d042a01e40a78145009617f42fd85a30b420e8c7f886490c26184430a80cd0e7a19d4332810d049a016408781cf04be009417a80f702d2173420a886700921d620b4cc2903022f540ba8c16821f0334620908517f901661268058821b184c30a86170ace076a03cc5fd0bf6168c2d0857f000a184c30b8ba517ce2fa45f18f6504f219b43378e4d0cf639940fe8be50386043414385cd17d601e47af410d800a2f9c126825f00023d7c2e68bea810703343e78f64806700cc00686150c2e020c08e8bee8107184c30886150c2e01da019c00d01e2184c308861510ee1de4463400d81e20ed40f080050c92192c32186110c2a185c1e884c9177e3184017800d0ec647c4336868f00660ce407a80f71812306c718820f118d00ce0028c61028a302410a8c4f00230334842400d81e20f445df800518c20334264802f18fa0ed40f086490c2617f42fd86110c2a185c243803900ba127c336866f1c9a390401981f7042a3af462785a10afe09e4732801103fa31640e1800d0b9a42f4086810f17b2) (ReplayFast.packedGroup 6 0x140068059122200cc02680110c2a00a413c802d067e0bfc14f86d30ce201740158eb5023a2f7a016c04d001a00440198059001200a40168ed905be11cc017834110f100be60e8229010e30b2016c04d001a00440198059001200a417a8005122209e475986750cca0a6c0168005122209e475986750cca0a6c14f861306623f4a016c61310e100a600289111892307c016802f005231145e587271d66312c62386770a5a106c79a402d843a0172004c005001a01644888033009a00443098611005a0cfc17882ff0ca2014c126800904f60a7c369867100ba00ac02740098c26185c13c829f0da619c47a5805d005600245f0856705c23a8c5ee4053800a244402982a10da61b3c338805d0056013c13c800917da0b840348bdd17e212c409f404f8c2a185c041402d800a003402c8911006604d40268011009e08cc2d185bd00ca00b402e8747245219dc62480a704fa09dc389844318a231042e683f7188d00b630b802b005200b45f0807917910196002891100e6019413c86110c2e137430982010bb61db456d8b990dba072c198919e80e7095c617404f802208a40398c4f009e0934045800d00223124114800500b2244401981350c26184430a8617029e3acc5f18c4b07b619dc01c8eeb0e26127c1f982750a4a1122027c229002201cc627800d1892001402c8911006604d402686130c2a022c0a78eb317c60f6c33b802b009e0d443899229072a029c767408b9db2021e0708aec810704745f14073800a003402c89110066013413c90450c22184c03987550c26038402480ce80e7184c30b861109ba078403284850bb6155452640658c22184c3aa405980b22e94032814f175601940068bb90c92184c321861105ea0bfc5dd85450a1a14b41b8406580b200245d2405980b22ed40198135001a2eec243807307b616f4032407397762ee430a8bbd072e149c5a540658bfa2eec01c849f245a09a202cc04d00b2013c0328ba300e600445d78279001a2ee406a80330c26185414d86d10db219ec389808303ce021c1f983f91de6484c5db40878c9600140328033001a2ee402680d500b22e8c027807300222ebc13c829b0da219ec36c8713010609bc905873b08362f042e68bb68107184430b84dd0c261854775897313260fcc045912b089101ce309824d04a210e45d8406580ca00345dc8727176e106c02c804d00222ebc13c80330c26185490583f306a240ea032c72700b2013c3098617049a0c8202cc011006604d400283cd0465015e24f81d68067013400880050c2618441da8033175e015c5da805904662eb42e3857f02e23c5c5d14059876a184c30a803300ae2ed41a8913a80af00340198bb9076e2eea019c00d0066015c0438c7280af00cc1da86130c2a0e3400680111892013432483511e2e44ec6018bd3186e15fc0b84033876a013400886130c2a0eec1e38057189e31141c68f17018a0cf41f98bcb185e00cc628405780ae08a40324057809a0f141da8011000a184c30882330b8e30e42bf83c507760ed412286bb0cf6319c3098615071a0fcc8398f1717a90136026800d000a2ecc0088c430c2a185c08e8005122205148428bfe809b00145f386110c2a185c026873705ea012430986110c2a185c26e8b51021624ca026c00501722f9a01dc4bb00710046008800d0c26184430b803b044231dc3e1809500ae04f4002800d0022184c308803b044231dc10a864b009a09ac6d582f507c500ee002803b00221924300864b0c86185c10a822100b209340398dab1b7a0b7c17a82e70622020c6308c3d181209540c98bd90e9603bc3b140838c2618441f14073849a0884309861100c202547e74061800a318461e824f18b10166110821500760044309861100b236ac17a82e707c60014006891100a6318461e8c09005a09ec0c98137190617341c08c71076a106c0a3405984420854002800d00762444008864b04d601346308c3d1cda3162026c611012a264a01dc215002208845df80950c22184c0028bb3001a2ee45cb88150c2e1f0c06a864b175a018451e81e304e609ac3938dab176e0b9c20d8ba704f6064c07e401180760044006804d0b2a167463b8c8300b2085461e405984fa184c30a8059076a0eec635838d1e2e0fcc0bd8bd880b300b413e825724510136008804c80770044002859518c1004610a800500222ecc0068c5d078e15fc61984570cea083439c8072802315fc008800d007608341da805900e716c402485ac80b31d4433b873c80af085461b403b8c26185409a80e5078e319473a859d071a3c5c0278c7907e62f4c0198c36802300343098615002204d40728bb5071a3c5c73a859d07e62e8c0278bc1175a00ce13e817a80232eec7f8800d0c92190c308861507460e840eb827505d22124910400d8c26184430a800d006601cc04180111776018401d83a30eb22e5a01dc00d000a00cc2d180830022018411986130c220282008c0330b4601cc041800d00220014309861100ae317c6198c5b0ad200ec33a873904660164050c095172d01661da8ff10c92184c2fe86430c2218542bf859d073a0e8c10585af017636dc2cb845110a61744287921a80af00cc2d1800d000a08cc03983b5001a020c00880cd0066017433a873900ae15fc1da85b10b5a0834024405780660254308805700e6020c7f8800d0c2a)) (q (ReplayFast.packedGroup 6 0x15c01981e103e2013202bc0290f1d013631b84dd1d16215a014c02903e2013402b8061006613bc02c838b0e8101860ea88dc80b300a4019804f0a9a015c02c80611f560612030cba909de073c15540598002013c019805d009a00a40f880590a9a078408492470c32082202ec02903de00ca02cc04f009a00cc0f88029109a01640f081ef0635016609a805700522ea402685a3061646e414487c50e8a03e48014057806600a40f7804d0e3a013c03a8032809f0d54014404d805201346348334809b00a45d48033009e0de42b8804d10ea014c1fd853d03563adc78d82e30c820af47eb40539bd6166c2178f90809f00a42a38032809b00cc0f980288087211442c403b898a19a447d403980021044038904d04920bac2c5403793c6248c8858a8c8067240c014402f89da0042016c5f30c36188416789a680570cc447140298092006c0028a4c804f38644cb401b85fe0862008c01117020c0c45a4011916a0044013816f003624a4014876d16fa1a445a24029804e24a400d8b4501c2004423480a2804f00b4015801100362d1401489292252131434e8134803707c40168027009205bc070876d003602040f089d50dba1d2482a82cf021217d407587088037006c45a880909f9006e45a8033004e0124160801b0aba00dc0524027804e00bc2f2802f005a02040fa81eb1012148c45a402f91fe1f4445a4027814a00ac4598805031613f41608027159a00dc0178a90806f08fc27e402d805a00ce5498027159e00be1968b82805b2e0c0178331005900be0138ace805b290401682f7170100b601680a50002009c31b8659005a24a40f88f7f03162de408184f3018100b60f889e91706009c49480c916f205bc3ba8743159e15340d491471f422d7a013c2f10602009c5c0802b80922df2013c3011702004401380298102078452084850b4647d447f40278022290414c88d511ee0e141be81e1168a04d42628e8a802307c44f4400d80c6041a005c08103c205bc3b58db50eda1cbc36e89010d2e112c14582810bee11bc356400984920b14187400585be012456d82df009202f2000c005001201ac30a8617023a0024002806b0c22185401380570012001400583b5004e0004324864b0c8600e45fa8be9044e087c1188be117c61b0c3b1400b80120f3c002c0010012184c2fe85fb0c2200140058009001a1a8401380010c9217f42fd864b0c861d8c01c849f00224952006c001001217f42fd800500220032013c0050002002430985fd0bf618440138c7d00d6087c2d08876804f000400486130bfa17ec3088c7d0017002c008c21f0b41003601481350c92184c308861500163ec4635840f0691001611880088003184400888c7005a0024324864b0c8604d40158151046200045f78763077a00a45f4400180224a1c0158009005e0014000821f049a052c0138135001a30a462f8c0504c6312a017c227001100060048e69001200ac0a88027026a00443088615005e00040198c1d179230e40bc8883007100ce004802b02a2009c00889f5005e04d430886150c2e078c17f89e1138a003402c4001800a2f845f38255000100be09a80090c26184430a8617131a25d427d836725162fa2015c01115d9009e00880090c22054c4634011802201340138011001200ac11381530c26184430a86170d5e00bc019807900ee2fba019c0050c9609cc002861318be2f5412a883c805f00241138c38804f0044004802b044e054c06f8135029a01b401e8013004e010c118821f005e3bec02480330b5200ec61c8005009e316c5ff8be718860d8401b404f84f6013c6228bcb06c605ea027c1c502d61aec330908a806700145ec8c61187a313c3bd8c08805f002400285fb0c020b7c070808505d9004600880090056054c324864b0c8600bc0298397009e1a8409a823100661d8a029c0090056089c0a980050c96184430a814101324a14139826b086e0a447b6404f80120f4c1cb402f80121924309861501c21abc76c86890d7a0d4c7cf4011801200ac0a980df0bbe13d40ce802f00221e12017c0050c960024015822701be06740e0826b02a6184c46186af108608c4030402b8c2a177c30b802b09ea00bc0298785215200b40274059800a317c1a08c2880a7013c004800501c201ac04f404f805e00ac27a85df0c2604d4019804f0cd61bd2027c02f026a00cc026c009046231f2019c4bf007100be00486490c96190c0178135006605445f784c5007608c43b1403b8c26185488840338012001401e822704fe013c5f3800117c2087c5f1827902f500be019804f17de184c30a802f25021abc1d185968067013c0198008805f013c00486490c96190c01d402b801200ac1e9802e8067052c862402f809e00ac0178615000a185c019804d00a6317c6148c7b18e6035420e8d61169627b408587950151014e30a8487124d0136027800900d62fbc00486490c26192c32186150d121abc01dc3d50ec500ce30a8033123a2d2c026803b17d1013e00486150c2e054408e404d879e0022019c0090c2631cc6338d6107b231f40708370805700bc30a80090c2604d40be802b00664a2c63340338c2a05f4309861718e635841dc8b4b06ce0d92015c02b001100be32486430a8100b603580088057038c28240298012184c30a928a80231b34940400d897200e2004c0090c2e) (ReplayFast.packedGroup 6 0x28cc234806480df08141968a8880cb05bc3b686dd00aa153417c8ba9059a3a2416782af1682018417a804910d1015602a835a80b313c402c405580de019402a406f859a042c001893280cb101431b87eb10ba131409a80030ee2001402fc2f51499015687e82cc809309248db404180062cba01ac081008200d2023c3dd008d00fe8988e8901b100c6001816f0eea1d0c3b4803100321e240d6853100dd00c6001876900221a24018403d89e2017a01bc003173100d60018a9a8063230c7d6806e804f000c1968ada80271064008400f82de1dac38f87730e9a038416f84bf1c3e16142c484a7050a07ec34a867e801b00fc0324003809200340078003037500360f8830702de1db436e80030aba0c941294003801a000c0f68049006a01e409a80e102de1db416681e112260d9c1af905502121b74744801315121f5438840138092003e4808002801b0124001890100920bd4006800f1fea00440138868801f21a4166800d0092003c0098003006a13cc0b7876d0dba37cc08482aa804f0034024816f0eda1b741668e89000600643b5856300aa22aa007c2cd059600342698049000600d40b7876d0dba00941c388691be60424929400d80920bd400181dd00f2157403b800f035e00341f382b6801b0b341658079026a01240b7876d0e2e1b740088237158e2a240068df2801f000c7f881dd00ee06bc22a8079026a0b34165804902de1db439787170dce038431b8035001e009c11a823d22fe00f401883dd07d6004411b8ac7006e0cb4542833a807b001c09c851304e620ec6eb809300c500c631b8003009201e403b82cd03ba003c16581af02de1db438b86dd095a00c4139812702c637cc041403180f204d402480e1007a1c2c0188233041a12f2018c0790aba18dc42785c6804f04d41ff826d012600f41d884090e1612b42eb812b0f69003e001844d035e13c409a82cb02de1ddc37e876d0e5e1c5c31b82a3004e191c082825b1fde0f741f58011046e00c42a084f5001e0cea013c003054611340d78027010a09c42048fee810b13c40b7876d0e2e1b9c11a808500220fac2108f551f1e13946e6860d034d02161658237158e00dc196886880f301e417a80488063069414b803106862b1a03cc079001201240b7876d059a415436e8df300060b442fa85f7055e17cc2b583f51eee2a22041c951151101e600482cd0596049a03bc2cd0596049c166804902de1db438b86dd00ee2d2c4a88637104a43f203bc8a1224a0b32001c1dd000501a627080108007176c2ae800305f9015630f842c8007157400182ef065a2652001c83f00ee2224024800301023fc410284fc800701a402481f10aba07dc15f8055001201e41848003075501e62ae804903e207dc0048191075d01a60f8804903c205bc3b680770bb6250c466806920a901de024816f0eda1c5c36e82cd12a2196a03ac637059101ce004840480e3196402c406f95aa0ff45c5406d86c604d2035c4b9026901a64a3810b12e5019e413854480030004186406580024732031c00110d90186000832280bf000419740598002193a02bc00115b101460008d9c809700047bf4045800237b201fc0011d2d00c60008344804f000429b40158002183a007c305118e213407080570f561e34006c32d215100260f880090606000400481071c1e18143049247009611dc00a805f09e60dec01f83011e4211d407f82b910aa003431685b90c8e003c10d827310b9003e729823304e2226a006c5c51d7900260f8802700623c84007800d00921d4c7db80090f1200441bd84f30b4e014431e402780120dec279849503fe041a006c8c700130114018800f004e01241bd8107022a00341c183dd001213cc24a846502123edc0088f2106aa169c26887310dbe445a022c027020e045c04e402786aa3f3c006c4f306f64724059800f1e4200c47db837b0aca041c08b84f3092a18242328109048209842eb85df07ba169c008800d039a134439987870ca62e82006c0110092167c26887310e661b7c3c3904f042d00261bd8027020e00347e08267063a06543e384770012017a013c03106f613cc8e4802700b2011418280b30f8e3f3a022c1f10089002627991c9001214aa022c4f306320164013837b00c2041c07d804b008a43847e7406189e60dec8e482b280b3170c0374027800213cc1bd8fb700623c840248027203e1c9400281ad11ce291451c8a1503521112013c64700620124279837b23923edc790800901661c94195801109e606b43c4802700a31db4397878911762d3c21d840f07ba369c4544031806205bc3ba87430eda1b7407084f306f647240f88f2100b210ec22882f503ca0bc40308011006a240403181f106f613cc04880d102120784194848d01260142031c48310e6199c29a4061887a217202ccf2106f613cc20783e923920ae40308059103501863068987008a426202cc00109e60dec8e485bd1f0a0bc4319820d081e394c2a982b90c1e11dc02c81df00ce023c049889880b30b6c083403183e20dec17a81e505ea041c01881f106f613cc7908059008a03ea02cd22d082900c600081f105ea041c00a84d31e4213cc1bd91c905e20bdc16f83b50afe154c319820d0ade056401885190476012c0228833037a324c6ad8d5719a6030c06940578c6e0e3c57e832d08c501367458a328067))) (q (q (ReplayFast.packedGroup 6 0xc04033c2ff000901960ec847a80c700846d4802c80c3002401a401f80b600bc125805d00d2007c91c4011805e016c008405f898204d2008c4e500210176273801080b70fac008405782ca004202ac3ef0021014e28a801080a3145c008404f88fe0042026c4810021012e2748010809311e4008404180a6218201fcf23025d00f625b84528007000c448403b80062e7201cc00321a500de00188be806b000c433403380063f3a018c0030ea900b60018b708057000c571402980062ce2013c0031279008e00189928043000c5c7401b80062e82007c003154100360018a568017000c5ab4005918e000e007801b0052003c0058355000a0afc00d800b0006003c04087a303d207cc2a68dad228e003442c401b8042002e007800b009e000c17a885c8017000c20240058006003c0028029009e10f42024005801e00141aa801b000600dc01382ee800b05bc3b686dd0046000e0f88003005602040f7800500ba05bc123876c800b00c400784eb0066156400d802b010207bc016800f0c6e02ac00281f10016167a019c02b0102090c18e81ed0e4100c6016831d003618dc038402d805a00ac04081ed03ce003c0f884ef1fe20c9c2f482ab1e0a03dc7c9402d805a003c014816f0eda1b74015808103de07c401a84ae805b006c015808103de003c0148637015607b40f3831d062a36b40189183005a1252018c00f005602040f681e7063a00a418a8dad057e0032016c01b001e00ac31b808103de02ac014816f0eea1d0c09a84ef09d61e4c0b0843f008100ae01581ef001e002409a804f0032000c01c882303da079c07082df09e607c410a82230452089c016875f1e62016c155402d801e013c0048019007213cc00d81f103721352015c00f09e6013c0048019088e0bd40f8800f006613cc07d803b005a012c015804f0012006c03386930cf200c201dc00f04ce013c00480191e2100ce007804f001200642798093088d00b6007804f00660834611802d070e0dd44c381f100763cc493a403b801e013c0048019184600b41c38375130e00cc10680390056125c23b80db24e900e600782f5009d00ce00784f30012013c00c8606805b003c0278009003213cc6ee840f04ce3c42015c355001d008e0f881f90101006e178801a804310f4007401b8036003c21e8028801f008415e800e8043008400188c08043003c15e82ff000a000c02f400f8c6e0154010802b001e008c03b816c801f00840158055001e240c0f082cd1d1605f409a8441005a1774445402d804200ac00782cd00aa240c0f08e8b02fa04d422082ff158e0cc4358402b801e015401184c5026a1104261802100560cc401682ff12ae177455c402d804218dc09685dd107100ae01184c5026a015422084c3004218dc0b3897680470154007890303c23a2c166400f80aa003c47b81f303d2078401080e10a9a3fc41668023169628dc4a5861b00560b3c2fb80650c7a1dac2df85dd1b6a00442b08a268057003c0708a371296008402a86370dc61ddc2ee8e19144e11044ee402380aa003c46a835f0042038431b80230dc21b8c38d87770666130c4ee894d08821c0a011c055001e23dc0f088d506be038416681f1005a0b3c16a85f702161aac00780e10042130c472400f80aa240c02a8023001e05bc3b687170dba008416681e100560dcc392844106be0b3c2fb8075091100ae0f08023001e05bc3b687170dba0b3409a84c500560d7c846402b8a8e0152007cb59004205bc3b5871f00aa23c42a68ba905e2110402682f9158e0cb409a817d001e07841f08f7900de13fc0318a89009200e400840239466015448181e100420b34474810b22560b5486a8a4a8043008c02a802105e2240c0f08033059a00ac09a84c5224223a2015c05500420bc4011844111c5008e02a80211206078401982cd1d16131409a844105fe1ca2010c03d00aa0b340158e930eda1b74161803d00563a4c3b686dd0066015416680570042004448180230a9a0be45d481e103d20b3c15780610136166427884410c0d008e48188e3088204d401d835f0a8d008602b803d00563a4c3b686dd00aa0be45d482cd03e213a403c84f50042014448181e10d82447c01f40218046008403d405180aa153417c8ba900a2026c208859880f3015c01e802b1d261db436e80550a9a0be45d48033059a1e142ef8a1f1206078416a810b11d201444924057806612ec166803d00563a4c3b687170eb6127c3b5871f00aa153447488cf03a6026c208893915620042015c03d01c200ac4ac8331129d00ae01982cd00aa038401588e311d2110440f8134805700f40198055059a038447b81e10bba3a2c2628135088200ac55f404d8a9616dc04d80570a9d00f61668055007a00cc48181e1224224fa01ec0550066131409a8441121100ce5ac804d158e00cc01e88f0806701540268ac705e2240c0f081f10a9a186c166803f0dc61ddc31d8033062e23c2019c0550c360b340f8804d158e0bc448181e1007e1b8c3bb863b11aa0b942a6865700f200cc26781b7080e1632026c055010611a4007404996aa2ac45a0400f809a01e409a8e190eda1b7402a854d05f22ea4166861b21e20ecc16785f50bee0abc15a8a890092018404d8b41001e2d52026c055059a240c0f0804c81070cc4032c065026a01e602a8077888223c2032c055097e) (ReplayFast.packedGroup 5 0xd7c1bb83890c46177c11a8dfb0e2a36d4372865309ea00440348157009a0094124800f00063dd418f84dc802f00b400580130042005c02d8f910bbe00241af803d0035002602d854d005e15ec004844f0829005e13a800b0a9a110400b835f008615d200bc021005a13dc6fd8715009600ea009cba9001617540f88027001e004c26e40158092007a009c01302ba00ba009c54d21b2474c0ae86db00b61b942eb823504823dd40ab804f00ba0134012400584860c7427c850121e60c4c2198005048643cc16282c70a0213e4219831d06263fc4009801500ae005c0498198802f025c00b8460802b090c87982c70a0213e4219831d062600fc9218dcd00b61a9a009c24321e60b1c18e831309f202b4046924300aa4562002cff10422373415482d30c16090c2eb803f12ca015a000c005001a000401583310035000618c80010cae016401b4001804600c42ab8037000a003400380391c1a1b6c39680210016006c00081c721de011c02f4009805e016c207400585ea0012000c033006e1534009805b005e01440298e391e3609a43188000800f01bc00a80090066002400a80ab000e01fc0c3400980323de40048fa503de007200cc0091f36002400c85731f45006600c801500cd006600a80090c9a06fc7d28019060a3e8c1c5804101ae403c363815502620222020c22d06ba00540048fa5006d00260948015006e07bc020807300ca00247a2883b06f2437469b404180e601947a2837908e200243a28041238501ce2f18073000e0072039c073070a0e2c07a8379011200540398385006d01ce7a280658012006424980650af608e430185510a963fc435f852b07590196799806509e60072032c0090c56124c866400980fa002400ec037002b0c0c00a8f9b0c8a11ec8b385bb0039005600a807300ee019421a4077860601cc0f8862f00323d141d686450b91019623884f30952479c317830303e201cc00a8065096a42cc08d406584ce01cc69b85bb0c5e099c03b84f3060601cc28d8471095207c40bf806480ef006431780730caa484435b848e80e7005403e8072803b414c7d180150c5e006409d401580ee01e400a8f9b08f63e8c3268f3907160de42b980b705b9005603c807701fe18bc238811902261bb400a82bb05b2007481c407980ee0c0c07f862f00320eb42e0847a80ef0c0c09480ff0c5e16cc2a583a708f640942ba857705ae056c1fd401985ee006409480768033006401b407785ee0064019403b8076189c70340758006003a031c02702ba002a027c04f00aa0172025c72d1b6a154c010802d00c60f742e885df0e9e006a022c04b008901c6248803280df)) (q (ReplayFast.packedGroup 3 0x48fb8034800b001400785570002018c01a4009800a00ac196800e8003006c0008033000a00240068337001d002617880010066240403a40018aae0004033800380060014007400180120004007854d00c60052004c54d0026002c0168467002e13c400480110af6006c28180190bbe42d43c1872f09a20f7420a844f081d0066009800b005a005c004801b0a0615342e883dd06ae1cc439186cb00d6128a008c013001600b400b800906be0df40358dfb0e2a1cb400883dd2226006a008c02d06be002c1be806b1bf61c546da8013002e00247c885df216a006a004c4f10a9a2ea402d84410012006c7c885d700d6) (ReplayFast.packedGroup 2 0xc000800510ae0cc4464400580de21e2000c3030001000e17b800180de006c0048003000201c401b40038002000c21e80608007000400383af0006156428580030ab20004003884680070004003922c8003000401b800305e200040028045004200a4005800d001e01b402f82fb09ba0ac439a8026801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27837 : (runProg 6 (evenMask 217) (s27837,get4 s27837 0) p27837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4619 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),Z5418,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u54 Z1936 54),Z6202,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u121 Z2953 121)⟩,⟨⟨Z247,(R Z4840 u12 12),Z247,Z247⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5541 u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2128 121),Z6702,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),(R Z4980 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5695 u56 56) u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2412,Z7079,Z2412,Z2412⟩,Z3633⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5289 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1752,(R (R Z5835 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2620,(R Z7674 u108 108),Z2620,Z2620⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4739 u12 12) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5451 u56 56) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u7 Z1992 7),Z6306,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4865 u12 12) u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5584 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2196,Z6861,Z2196,Z2196⟩,Z3446⟩,⟨⟨(R Z491 u78 78),(R Z5019 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u126 Z1541 126),Z5726,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2452 u127 127),(R Z7184 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3718⟩,⟨⟨(R u71 Z746 71),Z5320,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1797 99),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2661,(R Z7839 u108 108),Z2661,Z2661⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4782 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R (R Z5485 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2052,Z6402,Z2052,Z2052⟩,(R Z3118 u108 108)⟩,⟨⟨Z334,(R (R (R Z4891 u12 12) u56 56) u120 120),Z334,Z334⟩,⟨(R u121 Z1276 121),Z5606,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z6897 u108 108),Z2253,Z2253⟩,Z3505⟩,⟨⟨(R Z545 u67 67),(R (R Z5056 u78 78) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u31 Z1614 31),(R (R Z5758 u56 56) u120 120),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2503 u108 108),(R Z7328 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3760⟩,⟨⟨(R Z810 u78 78),Z5345,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1834,Z6026,Z1834,Z1834⟩,(R u84 Z2707 84),(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4816 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1110,Z5511,Z1110,Z1110⟩,⟨(R Z2081 u120 120),Z6526,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3323⟩,⟨⟨(R u71 Z366 71),(R Z4954 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1358 31),(R (R Z5644 u56 56) u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2342 u125 125),Z6980,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3569⟩,⟨⟨Z625,Z5256,Z625,Z625⟩,⟨Z1714,Z5794,Z1714,Z1714⟩,⟨Z2564,Z7463,Z2564,Z2564⟩,Z3830⟩,⟨⟨Z864,Z5380,Z864,Z864⟩,⟨(R Z1894 u53 53),Z6114,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2842,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4640 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),Z5425,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1954,Z6226,Z1954,Z1954⟩,(R u121 Z2961 121)⟩,⟨⟨Z270,(R Z4847 u12 12),Z270,Z270⟩,⟨(R u71 Z1158 71),(R (R Z5548 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6744 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z440,(R Z4985 u78 78),Z440,Z440⟩,⟨(R u31 Z1461 31),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2427,(R Z7114 u108 108),Z2427,Z2427⟩,Z3670⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5297 u127 127),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨(R Z2637 u35 35),(R Z7719 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4743 u12 12) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5457,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6334 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z317 7),(R Z4870 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),Z5590,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2215 u35 35),(R Z6878 u108 108),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3456⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1555 31),(R (R Z5735 u56 56) u120 120),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2461,(R Z7223 u108 108),Z2461,Z2461⟩,Z3727⟩,⟨⟨Z774,Z5327,Z774,Z774⟩,⟨(R u99 Z1808 99),Z5966,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2674,Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4790 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),Z5492,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2056 u56 56),Z6430,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1282,Z5615,Z1282,Z1282⟩,⟨(R Z2264 u12 12),(R Z6913 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3521⟩,⟨⟨(R u92 Z578 92),Z5206,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1652,Z5768,Z1652,Z1652⟩,⟨(R u57 Z2509 57),(R Z7349 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R u1 Z823 1),Z5353,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6046,Z1838,Z1838⟩,(R u117 Z2757 117),Z4377⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4823 u12 12) u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1119,Z5519,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1376 92),(R (R Z5660 u56 56) u120 120),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u126 Z2377 126),Z7026,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3596⟩,⟨⟨(R Z646 u78 78),(R (R Z5265 u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1729,(R (R Z5804 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2576,Z7477,Z2576,Z2576⟩,Z3854⟩,⟨⟨(R u84 Z894 84),(R (R Z5394 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1903 117),Z6138,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2851 u53 53),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4683 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),Z5433,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1973 u118 118),Z6262,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z289,(R Z4853 u12 12),Z289,Z289⟩,⟨(R u71 Z1171 71),Z5560,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6789 u108 108),Z2171,Z2171⟩,Z3424⟩,⟨⟨Z470,(R Z4995 u78 78),Z470,Z470⟩,⟨(R (R Z1496 u95 95) u125 125),Z5710,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2432,(R Z7159 u108 108),Z2432,Z2432⟩,Z3694⟩,⟨⟨(R u7 Z720 7),(R (R Z5304 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1761,Z1761⟩,⟨(R u99 Z2645 99),(R Z7728 u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5466,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z322 71),(R Z4876 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z5596,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2233 99),Z6886,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3471⟩,⟨⟨Z523,(R Z5042 u78 78),Z523,Z523⟩,⟨(R u31 Z1560 31),Z5741,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7279 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R Z783 u12 12),Z5333,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5982,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R Z2691 u20 20) u56 56),Z4260⟩⟩,⟨⟨⟨Z87,(R Z4799 u12 12),Z87,Z87⟩,⟨Z1079,(R Z5498 u127 127),Z1079,Z1079⟩,⟨Z2067,Z6446,Z2067,Z2067⟩,(R u31 Z3231 31)⟩,⟨⟨(R u7 Z342 7),(R Z4935 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5630,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6942 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u92 Z586 92),Z5224,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5776 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2542 121),(R Z7392 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3799⟩,⟨⟨(R u65 Z845 65),Z5361,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1850 99),Z6070,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4409 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4828 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5529 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2112 121),Z6666,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R Z4967 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5669 u56 56) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2388 126),(R Z7032 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611⟩,⟨⟨Z651,Z5271,Z651,Z651⟩,⟨Z1740,(R (R Z5814 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2596,(R Z7518 u108 108),Z2596,Z2596⟩,Z3861⟩,⟨⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1919,Z6158,Z1919,Z1919⟩,(R u57 Z2940 57),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1000 84),Z5441,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1977,Z6282,Z1977,Z1977⟩,Z3018⟩,⟨⟨(R Z298 u78 78),(R Z4859 u12 12),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1203 u20 20),Z5570,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2186 u108 108),(R Z6835 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3430⟩,⟨⟨Z486,(R Z5010 u78 78),Z486,Z486⟩,⟨(R u126 Z1530 126),(R Z5716 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2448 u127 127),(R Z7168 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3710⟩,⟨⟨(R u71 Z733 71),Z5313,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1792 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2655 99),(R Z7812 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u53 53),Z5475,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2023 71),(R Z6386 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4882 u12 12) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),Z5601,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z6890,Z2244,Z2244⟩,Z3498⟩,⟨⟨Z538,(R (R (R Z5048 u56 56) u78 78) u120 120),Z538,Z538⟩,⟨(R u31 Z1574 31),(R (R Z5750 u56 56) u120 120),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2488,(R Z7289 u108 108),Z2488,Z2488⟩,Z3754⟩,⟨⟨(R Z805 u78 78),Z5340,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1830,Z6010,Z1830,Z1830⟩,Z2700,(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4812 u12 12) u127 127),Z141,Z141⟩,⟨Z1103,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1103,Z1103⟩,⟨(R Z2077 u120 120),Z6486,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z362 71),(R Z4941 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1322,Z5636,Z1322,Z1322⟩,⟨(R Z2321 u61 61),(R Z6955 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3551⟩,⟨⟨Z603,(R (R Z5244 u56 56) u120 120),Z603,Z603⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7419 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3822⟩,⟨⟨(R u65 Z853 65),Z5371,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,Z6094,Z1860,Z1860⟩,(R u62 (R u54 Z2789 54) 62),Z4428⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4835 u12 12) u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5534,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1430 92),(R Z5686 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2403,Z7062,Z2403,Z2403⟩,Z3616⟩,⟨⟨Z663,Z5278,Z663,Z663⟩,⟨Z1746,(R (R Z5820 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2610,(R Z7619 u108 108),Z2610,Z2610⟩,Z3866⟩,⟨⟨Z917,(R (R Z5409 u56 56) u120 120),Z917,Z917⟩,⟨Z1928,Z6178,Z1928,Z1928⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4627,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z5419,Z943,Z943⟩,⟨Z1937,Z6214,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨Z267,(R Z4841 u12 12),Z267,Z267⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5542,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2136,Z6710,Z2136,Z2136⟩,Z3384⟩,⟨⟨(R u65 Z430 65),(R Z4981 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5696,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2413,(R Z7091 u108 108),Z2413,Z2413⟩,Z3635⟩,⟨⟨Z705,Z5292,Z705,Z705⟩,⟨Z1753,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1753,Z1753⟩,⟨Z2626,(R Z7682 u108 108),Z2626,Z2626⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4740 u12 12) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5452,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1993 7),Z6318,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z310 7),(R Z4866 u12 12),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u35 35),(R Z6870 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3451⟩,⟨⟨(R Z492 u78 78),(R (R Z5020 u78 78) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u126 Z1544 126),(R (R Z5729 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2453 u127 127),Z7185,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3719⟩,⟨⟨(R u71 Z749 71),(R (R Z5324 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1799 99),Z5954,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2666,(R Z7844 u108 108),Z2666,Z2666⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4783 u12 12) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R Z5487 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2053 u56 56),Z6406,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z4893 u12 12) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5609,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6898,Z2254,Z2254⟩,Z3506⟩,⟨⟨Z573,Z5198,Z573,Z573⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5759,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),Z7337,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3762⟩,⟨⟨Z811,(R (R Z5349 u56 56) u120 120),Z811,Z811⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,(R u84 Z2708 84),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4817 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1113,Z5513,Z1113,Z1113⟩,⟨(R Z2082 u120 120),Z6530,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3325⟩,⟨⟨(R u71 Z367 71),(R Z4955 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1369 92),(R (R Z5650 u56 56) u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2344 u125 125),(R Z6988 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3570⟩,⟨⟨Z638,Z5258,Z638,Z638⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,⟨(R u54 Z2567 54),(R Z7464 u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3833⟩,⟨⟨Z882,(R Z5381 u127 127),Z882,Z882⟩,⟨Z1899,Z6118,Z1899,Z1899⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R (R Z5428 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,Z6234,Z1957,Z1957⟩,(R u121 Z2962 121)⟩,⟨⟨Z271,(R Z4849 u12 12),Z271,Z271⟩,⟨(R u71 Z1161 71),Z5549,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6760 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3390⟩,⟨⟨Z459,(R (R (R Z4988 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5707 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,(R Z7124 u108 108),Z2428,Z2428⟩,Z3689⟩,⟨⟨(R u7 Z714 7),(R (R Z5300 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5842 u127 127),Z1758,Z1758⟩,⟨Z2640,Z7721,Z2640,Z2640⟩,(R (R (R Z4039 u12 12) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4744 u12 12) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5461 u56 56) u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2012 71),Z6338,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4873 u12 12) u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),Z5591,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z2226 99),(R Z6879 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3458⟩,⟨⟨(R Z517 u12 12),(R Z5036 u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u31 Z1556 31),Z5736,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2463,(R Z7234 u108 108),Z2463,Z2463⟩,Z3729⟩,⟨⟨(R Z779 u12 12),Z5329,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5970,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2680,Z4232⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4793 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R Z5493 u127 127),Z1070,Z1070⟩,⟨Z2057,(R Z6434 u108 108),Z2057,Z2057⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z339 7),(R Z4926 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R Z5616 u127 127),Z1288,Z1288⟩,⟨(R Z2268 u12 12),Z6920,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3522⟩,⟨⟨(R u92 Z580 92),Z5212,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R Z1656 u95 95),(R (R Z5771 u56 56) u120 120),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u121 Z2535 121),Z7374,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨(R u1 Z825 1),Z5356,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1845 99),Z6050,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u117 Z2758 117),Z4379⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4824 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1124 u118 118),(R Z5520 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2091 57),Z6622,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3341⟩,⟨⟨Z386,(R Z4964 u78 78),Z386,Z386⟩,⟨(R u92 Z1377 92),Z5661,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u126 Z2380 126),(R Z7027 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3606⟩,⟨⟨(R Z647 u78 78),(R Z5267 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1734,Z5805,Z1734,Z1734⟩,⟨(R u54 Z2579 54),(R Z7484 u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3858⟩,⟨⟨Z897,(R Z5396 u127 127),Z897,Z897⟩,⟨(R u117 Z1905 117),Z6146,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2863 117),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4699 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),Z5435,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1974 u118 118),Z6270,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z292,(R (R (R Z4856 u12 12) u56 56) u120 120),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5563 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6790,Z2180,Z2180⟩,Z3425⟩,⟨⟨Z476,(R Z4996 u78 78),Z476,Z476⟩,⟨(R (R Z1497 u95 95) u125 125),Z5711,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2434,(R Z7163 u108 108),Z2434,Z2434⟩,Z3696⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5310 u56 56) u120 120),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1762,(R Z5852 u127 127),Z1762,Z1762⟩,⟨(R u99 Z2647 99),(R Z7808 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4749 u12 12) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1019 84),(R (R Z5470 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2019 71),Z6358,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z324 71),(R Z4877 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5598,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 Z2235 99),Z6887,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3472⟩,⟨⟨Z526,(R (R (R Z5044 u56 56) u78 78) u120 120),Z526,Z526⟩,⟨(R u31 Z1562 31),(R Z5742 u127 127),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7283 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z791,(R (R Z5337 u56 56) u120 120),Z791,Z791⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5986,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2694,Z4264⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4800 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5500 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2069,Z6450,Z2069,Z2069⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4937 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5631 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6943,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u92 Z589 92),(R (R Z5232 u56 56) u120 120),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7394 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3800⟩,⟨⟨(R u65 Z847 65),Z5364,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1851 99),Z6082,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4829 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5531 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2115 121),(R Z6674 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355⟩,⟨⟨(R u1 Z398 1),(R Z4968 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1426 92),(R Z5671 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u126 Z2391 126),(R Z7033 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3612⟩,⟨⟨Z653,(R (R Z5274 u56 56) u120 120),Z653,Z653⟩,⟨Z1741,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1741,Z1741⟩,⟨Z2602,(R Z7553 u108 108),Z2602,Z2602⟩,Z3862⟩,⟨⟨(R u84 Z906 84),(R (R Z5405 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,(R u57 Z2941 57),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4735 u12 12) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5442 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1981 7),Z6286,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z304 7),(R Z4860 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5574 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2187,Z6838,Z2187,Z2187⟩,Z3441⟩,⟨⟨(R Z487 u78 78),(R (R Z5011 u78 78) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u126 Z1533 126),Z5718,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2449,(R Z7169 u108 108),Z2449,Z2449⟩,Z3713⟩,⟨⟨(R u71 Z736 71),Z5314,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1793 99),(R Z5862 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2656 99),(R Z7813 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4777 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),(R (R Z5478 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,Z6390,Z2030,Z2030⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4883 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z5602,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,Z3500⟩,⟨⟨(R Z540 u67 67),(R (R Z5050 u78 78) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u31 Z1577 31),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨Z2489,(R Z7303 u108 108),Z2489,Z2489⟩,Z3756⟩,⟨⟨(R Z806 u78 78),Z5341,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1831,(R Z6014 u108 108),Z1831,Z1831⟩,(R u84 Z2701 84),Z4327⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4813 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1104,(R Z5508 u127 127),Z1104,Z1104⟩,⟨Z2078,Z6502,Z2078,Z2078⟩,Z3317⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1328 92),(R (R Z5640 u56 56) u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2332,Z6958,Z2332,Z2332⟩,Z3563⟩,⟨⟨Z606,Z5245,Z606,Z606⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5788 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7420,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5372 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u108 108),Z6098,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 (R u54 Z2790 54) 62),Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4836 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5535,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2123 121),(R Z6690 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z4977 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5690 u56 56) u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2404,(R Z7064 u108 108),Z2404,Z2404⟩,Z3618⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5279,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1749,Z5821,Z1749,Z1749⟩,⟨(R Z2611 u118 118),(R Z7627 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3868⟩,⟨⟨(R Z938 u20 20),(R (R Z5415 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1930 54),Z6182,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u121 Z2949 121),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4628,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5420,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 Z1940 54),(R Z6218 u108 108),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z2956 121)⟩,⟨⟨Z268,(R Z4842 u12 12),Z268,Z268⟩,⟨(R u7 Z1148 7),Z5543,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z6713,Z2140,Z2140⟩,Z3385⟩,⟨⟨(R u65 Z431 65),(R Z4983 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1443 92),(R (R Z5699 u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2423,(R Z7103 u108 108),Z2423,Z2423⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R (R Z5295 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R Z5837 u127 127),Z1755,Z1755⟩,⟨(R Z2634 u35 35),(R Z7684 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3883⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4741 u12 12) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1009 84),(R Z5453 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1997 7),Z6326,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4867 u12 12) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),(R Z5586 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2212,(R Z6874 u108 108),Z2212,Z2212⟩,Z3452⟩,⟨⟨Z493,(R (R (R Z5026 u56 56) u78 78) u120 120),Z493,Z493⟩,⟨(R Z1547 u78 78),(R Z5731 u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2454,(R Z7198 u108 108),Z2454,Z2454⟩,Z3722⟩,⟨⟨Z758,Z5325,Z758,Z758⟩,⟨(R u99 Z1803 99),Z5958,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2668,(R Z7845 u108 108),Z2668,Z2668⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4785 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,Z5488,Z1060,Z1060⟩,⟨(R Z2054 u56 56),Z6418,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4895 u12 12) u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6899,Z2256,Z2256⟩,Z3517⟩,⟨⟨(R u92 Z575 92),Z5199,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1646,(R (R Z5765 u56 56) u120 120),Z1646,Z1646⟩,⟨(R Z2506 u108 108),(R Z7339 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z5350,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6038,Z1836,Z1836⟩,(R u84 Z2712 84),Z4372⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4819 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R Z4959 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 Z1370 92),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2345 u125 125),Z7022,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3589⟩,⟨⟨Z641,Z5260,Z641,Z641⟩,⟨Z1724,(R (R Z5799 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u54 Z2572 54),Z7465,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3835⟩,⟨⟨(R Z887 u20 20),(R (R Z5387 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1900 117),Z6122,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2849 u53 53) u56 56),(R Z4511 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4663 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),Z5429,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,Z6238,Z1963,Z1963⟩,(R u121 Z2963 121)⟩,⟨⟨Z285,(R Z4850 u12 12),Z285,Z285⟩,⟨(R u71 Z1165 71),(R Z5550 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6773,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R Z462 u12 12),(R Z4989 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1490,Z5708,Z1490,Z1490⟩,⟨Z2429,(R Z7148 u108 108),Z2429,Z2429⟩,Z3690⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,(R (R Z5844 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u99 Z2642 99),(R Z7723 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4745 u12 12) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5462,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u71 Z2013 71),Z6342,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),(R Z4874 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u120 120),Z5592,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u99 Z2230 99),Z6884,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3469⟩,⟨⟨(R Z518 u12 12),(R Z5037 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 Z1557 31),(R Z5737 u127 127),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2472,(R Z7244 u108 108),Z2472,Z2472⟩,Z3733⟩,⟨⟨(R Z780 u12 12),Z5330,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5974,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R Z2689 u20 20) u56 56),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4796 u12 12) u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5496 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2058,Z6438,Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z340 7),(R Z4927 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,Z5626,Z1296,Z1296⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,Z3524⟩,⟨⟨Z583,Z5215,Z583,Z583⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7384 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),Z5357,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1847 99),Z6054,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u117 Z2761 117),Z4380⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4825 u12 12) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1125 u118 118),Z5522,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2093 57),Z6626,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3351⟩,⟨⟨Z387,(R (R Z4965 u78 78) u127 127),Z387,Z387⟩,⟨(R Z1393 u95 95),Z5665,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2382 126),Z7030,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3609⟩,⟨⟨(R Z649 u78 78),Z5268,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1735,(R Z5806 u127 127),Z1735,Z1735⟩,⟨(R Z2584 u58 58),(R Z7485 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3859⟩,⟨⟨(R u84 Z902 84),(R (R Z5400 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1911 117),Z6150,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2864 117),(R (R Z4543 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4721 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5437,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1975 u118 118),Z6274,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z294 u78 78),(R Z4857 u12 12),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1177 u95 95),Z5564,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2183 u108 108),(R Z6802 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3427⟩,⟨⟨Z481,(R (R (R Z4999 u56 56) u78 78) u120 120),Z481,Z481⟩,⟨(R Z1498 u125 125),(R (R Z5714 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2438,Z7164,Z2438,Z2438⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R (R Z5854 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u99 Z2649 99),Z7809,(R u99 Z2649 99),(R u99 Z2649 99)⟩,(R Z4093 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4750 u12 12) u78 78) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5471,Z1023,Z1023⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6370,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4880 u12 12) u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z5599,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2238 u108 108),Z6888,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩,⟨⟨Z529,(R Z5045 u78 78),Z529,Z529⟩,⟨(R u31 Z1563 31),(R (R Z5744 u56 56) u120 120),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7287 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3741⟩,⟨⟨Z802,Z5338,Z802,Z802⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,Z2695,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4801 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5502 u127 127),Z1088,Z1088⟩,⟨Z2071,Z6462,Z2071,Z2071⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z344 7),(R Z4938 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5632,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6947,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3548⟩,⟨⟨(R Z594 u108 108),Z5236,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z7407 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3818⟩,⟨⟨(R u65 Z849 65),Z5365,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1854 99),(R Z6086 u108 108),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4830 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5532,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6678,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u65 Z415 65),(R Z4969 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5677 u56 56) u120 120),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2401,(R Z7049 u108 108),Z2401,Z2401⟩,Z3613⟩,⟨⟨Z654,Z5275,Z654,Z654⟩,⟨Z1743,(R Z5816 u127 127),Z1743,Z1743⟩,⟨(R Z2607 u118 118),(R Z7561 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3863⟩,⟨⟨Z909,Z5406,Z909,Z909⟩,⟨Z1925,Z6166,Z1925,Z1925⟩,(R u57 Z2946 57),(R (R Z4579 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4737 u12 12) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1003 84),Z5444,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),Z6294,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z306 7),(R Z4861 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5576 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2188 u108 108),Z6858,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3443⟩,⟨⟨(R Z489 u78 78),(R Z5012 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u126 Z1535 126),(R (R Z5722 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2450 u127 127),Z7173,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3715⟩,⟨⟨(R u71 Z740 71),Z5317,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1794 99),(R (R Z5866 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2658 99),(R Z7814 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4778 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),Z5479,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2035,Z6394,Z2035,Z2035⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4886 u12 12) u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5603,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,Z3501⟩,⟨⟨(R Z541 u67 67),(R (R (R Z5054 u56 56) u78 78) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u31 Z1579 31),(R Z5752 u127 127),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R Z2501 u108 108),Z7314,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3757⟩,⟨⟨(R Z807 u78 78),Z5342,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1832,Z6018,Z1832,Z1832⟩,(R u84 Z2702 84),Z4347⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4814 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,Z5509,Z1105,Z1105⟩,⟨(R Z2079 u120 120),Z6514,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3318⟩,⟨⟨(R u71 Z364 71),(R Z4952 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1339,Z5641,Z1339,Z1339⟩,⟨Z2334,(R Z6967 u108 108),Z2334,Z2334⟩,Z3564⟩,⟨⟨Z609,Z5251,Z609,Z609⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5790,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2560,(R Z7430 u108 108),Z2560,Z2560⟩,Z3824⟩,⟨⟨(R u65 Z856 65),Z5375,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,(R u62 (R u54 Z2792 54) 62),Z4448⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4837 u12 12) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5539 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z6694 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨(R u65 Z424 65),(R (R Z4978 u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5692 u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2406,Z7077,Z2406,Z2406⟩,Z3619⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5282 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R (R Z5825 u56 56) u120 120),Z1750,Z1750⟩,⟨(R Z2612 u118 118),(R Z7628 u108 108),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3875⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6186,Z1931,Z1931⟩,(R u121 Z2951 121),(R (R Z4611 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4639 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z947 84),Z5421,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,Z6222,Z1951,Z1951⟩,(R u121 Z2957 121)⟩,⟨⟨Z269,(R (R (R Z4846 u12 12) u56 56) u120 120),Z269,Z269⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5544,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2151,(R Z6727 u108 108),Z2151,Z2151⟩,Z3386⟩,⟨⟨Z436,(R Z4984 u78 78),Z436,Z436⟩,⟨Z1447,(R (R Z5705 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2426,Z7112,Z2426,Z2426⟩,Z3665⟩,⟨⟨(R u7 Z710 7),Z5296,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R (R Z5840 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2635,(R Z7708 u108 108),Z2635,Z2635⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R (R Z4742 u12 12) u78 78),Z35,Z35⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5454,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2007 71),Z6330,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z316 7),(R Z4869 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),Z5588,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2213 u35 35),Z6876,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3454⟩,⟨⟨(R Z514 u12 12),(R Z5027 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u31 Z1554 31),Z5732,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2459,(R Z7211 u108 108),Z2459,Z2459⟩,Z3725⟩,⟨⟨Z761,(R Z5326 u127 127),Z761,Z761⟩,⟨(R u99 Z1805 99),Z5962,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2669,Z4223⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4786 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R (R Z5491 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2055 u56 56),Z6426,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4901 u12 12) u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5614 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z6900,Z2259,Z2259⟩,Z3519⟩,⟨⟨Z577,(R (R Z5205 u56 56) u120 120),Z577,Z577⟩,⟨(R u92 Z1649 92),(R Z5767 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2507,Z7347,Z2507,Z2507⟩,Z3764⟩,⟨⟨(R u1 Z817 1),(R Z5351 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z6042,Z1837,Z1837⟩,(R Z2713 u120 120),Z4376⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4820 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1116,(R (R Z5518 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R Z6614 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328⟩,⟨⟨(R u71 Z369 71),(R Z4960 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1375 92),(R Z5652 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2346 u125 125),(R Z7023 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3591⟩,⟨⟨Z644,Z5261,Z644,Z644⟩,⟨Z1726,Z5800,Z1726,Z1726⟩,⟨(R u54 Z2573 54),(R Z7475 u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3837⟩,⟨⟨(R u84 Z891 84),Z5388,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,(R Z2850 u56 56),Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5432,Z958,Z958⟩,⟨(R Z1971 u118 118),Z6250,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z286,(R Z4852 u12 12),Z286,Z286⟩,⟨(R u71 Z1167 71),(R (R Z5556 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6775 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R Z464 u12 12),(R (R Z4990 u78 78) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5709,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2431,Z7158,Z2431,Z2431⟩,Z3691⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5302 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1760,(R (R Z5850 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2644,(R Z7727 u108 108),Z2644,Z2644⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u12 12) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1015 84),(R Z5463 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6350,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4875 u12 12) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5595 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u99 Z2232 99),Z6885,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3470⟩,⟨⟨Z519,(R (R Z5041 u78 78) u127 127),Z519,Z519⟩,⟨(R u31 Z1558 31),(R (R Z5740 u56 56) u120 120),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7268 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R Z781 u12 12),Z5332,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5978,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R Z2690 u20 20),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4798 u12 12) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5497,Z1077,Z1077⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5629 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6928 u108 108),Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u92 Z584 92),(R (R Z5219 u56 56) u120 120),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u1 Z1666 1),(R Z5773 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z7388 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3795⟩,⟨⟨(R u65 Z843 65),(R (R Z5360 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1848 99),Z6058,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u117 Z2764 117),Z4400⟩⟩,⟨⟨⟨Z194,(R Z4827 u12 12),Z194,Z194⟩,⟨(R Z1126 u118 118),Z5525,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2095 57),(R Z6658 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z4966 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5666,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u126 Z2386 126),(R Z7031 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610⟩,⟨⟨(R Z650 u78 78),Z5270,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1737,(R (R Z5808 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2589,Z7506,Z2589,Z2589⟩,Z3860⟩,⟨⟨(R u84 Z903 84),Z5401,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1914 117),(R Z6154 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z2876 u120 120) u127 127),(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4723 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z5440 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1976 u118 118),(R Z6278 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z295 u78 78),(R (R Z4858 u12 12) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,(R (R Z5569 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2185 u108 108),(R Z6825 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3428⟩,⟨⟨Z482,(R (R (R Z5009 u56 56) u78 78) u120 120),Z482,Z482⟩,⟨(R (R Z1499 u95 95) u125 125),Z5715,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2440,(R Z7167 u108 108),Z2440,Z2440⟩,Z3708⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5312 u127 127),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1764,(R (R Z5860 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u99 Z2651 99),Z7810,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4773 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R Z5472 u127 127),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6382,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3071⟩,⟨⟨(R u71 Z326 71),(R Z4881 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5600,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6889,Z2243,Z2243⟩,Z3491⟩,⟨⟨Z535,(R (R Z5046 u78 78) u127 127),Z535,Z535⟩,⟨(R u31 Z1566 31),(R Z5746 u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2482,(R Z7288 u108 108),Z2482,Z2482⟩,Z3750⟩,⟨⟨Z803,(R Z5339 u127 127),Z803,Z803⟩,⟨Z1829,Z6006,Z1829,Z1829⟩,(R u84 Z2696 84),(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4810 u12 12) u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1089 54),(R (R Z5506 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2074,(R Z6478 u108 108),Z2074,Z2074⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z361 71),(R Z4939 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1317 92),(R (R Z5635 u56 56) u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6953,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z599,Z5240,Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5786 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z7408,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3821⟩,⟨⟨(R u65 Z851 65),(R (R Z5370 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z6090,Z1857,Z1857⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4832 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5533,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6682,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩,⟨⟨(R u65 Z418 65),(R Z4973 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5684 u56 56) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2402,Z7053,Z2402,Z2402⟩,Z3615⟩,⟨⟨Z657,(R Z5276 u127 127),Z657,Z657⟩,⟨Z1744,Z5817,Z1744,Z1744⟩,⟨(R Z2608 u118 118),(R Z7574 u108 108),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3864⟩,⟨⟨Z915,(R Z5407 u127 127),Z915,Z915⟩,⟨(R u54 Z1927 54),Z6174,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u57 Z2947 57),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4738 u12 12) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5447,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1987 7),Z6298,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z308 7),(R Z4862 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5580 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2189,(R Z6859 u108 108),Z2189,Z2189⟩,Z3445⟩,⟨⟨Z490,(R (R (R Z5018 u56 56) u78 78) u120 120),Z490,Z490⟩,⟨(R u126 Z1539 126),Z5723,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2451 u127 127),Z7182,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3716⟩,⟨⟨(R u71 Z742 71),Z5319,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1796 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2659 99),(R Z7833 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4781 u12 12) u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5480 u127 127),Z1054,Z1054⟩,⟨Z2041,Z6398,Z2041,Z2041⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4887 u12 12),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5605 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6896,Z2250,Z2250⟩,Z3503⟩,⟨⟨(R Z544 u67 67),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1606,Z5755,Z1606,Z1606⟩,⟨(R Z2502 u108 108),(R Z7316 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3759⟩,⟨⟨(R Z808 u78 78),Z5344,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1833,Z6022,Z1833,Z1833⟩,Z2706,(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4815 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,Z5510,Z1108,Z1108⟩,⟨(R Z2080 u120 120),(R Z6518 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3319⟩,⟨⟨(R u71 Z365 71),(R Z4953 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5642 u127 127),Z1341,Z1341⟩,⟨Z2336,(R Z6978 u108 108),Z2336,Z2336⟩,Z3566⟩,⟨⟨Z620,(R (R Z5255 u56 56) u120 120),Z620,Z620⟩,⟨Z1712,(R (R Z5793 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u54 Z2561 54),(R Z7440 u108 108),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3825⟩,⟨⟨Z859,(R (R Z5379 u56 56) u120 120),Z859,Z859⟩,⟨Z1893,Z6110,Z1893,Z1893⟩,Z2825,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4839 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5540,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6698 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨(R u65 Z427 65),(R Z4979 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5693,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2407,(R Z7078 u108 108),Z2407,Z2407⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5286,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,(R Z5827 u127 127),Z1751,Z1751⟩,⟨Z2613,(R Z7639 u108 108),Z2613,Z2613⟩,Z3880⟩,⟨⟨(R Z941 u20 20),(R Z5417 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u54 Z1934 54),Z6190,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z2952 121),Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27837 ok27837)
