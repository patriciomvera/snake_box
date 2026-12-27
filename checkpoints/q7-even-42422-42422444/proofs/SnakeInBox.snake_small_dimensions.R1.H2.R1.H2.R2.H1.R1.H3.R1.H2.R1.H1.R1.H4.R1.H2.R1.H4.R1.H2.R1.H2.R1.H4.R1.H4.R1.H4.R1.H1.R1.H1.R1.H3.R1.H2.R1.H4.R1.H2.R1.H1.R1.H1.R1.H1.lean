import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s31729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 7453205266386399789082) (lf 57349)) (node (lf 12819095707) (lf 8264961085922410414108) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 8412697182392592056374) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 138001461198870) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490069641) (lf 85770967695388) (lf 96764003221552) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 954862082686615596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 8043681241621995257920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1949872) (lf 138001998397510) (lf 1949872) (lf 1949872))) (node (node (lf 1543675923) (lf 100064887291958) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 116556688949292) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1026930673317609544) (lf 14430134467) (lf 14430134467)) (node (lf 2105593) (lf 7305658325498614562824) (lf 2105593) (lf 2105593))) (node (node (lf 1515671) (lf 1035945571368353878) (lf 1515671) (lf 1515671)) (node (lf 12953526455) (lf 8412670159695316156468) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 9150621006130030886998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 7305604284502109274124) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335429) (lf 3244399) (lf 8191102054232423186464) (lf 1335429)) (node (lf 106113677910173) (lf 864776897476165660) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 981890277923356730) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214782563847118798918) (lf 1130512368456482842) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 123151745122315) (lf 111063023288394) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 1026920777309929516) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 954868681233039424) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 16845176912) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 9060728890) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1035953265466703916) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 8265123241897275113548) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 101164197216264) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 1117015861950873696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 981883683269722164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 8486529217773582450784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 855780695619272716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 8191246171619522560036) (lf 4630585349)) (node (lf 2886000675) (lf 918820094346887196) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 1035940071326974010) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 138001058660388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302673) (lf 918833289358835764) (lf 891820485338775620) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 963875879145439276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8486529200181396406336) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 105562176995392) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 918833285130829876) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 8265105231896812109908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 891787498379329544) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 136347495776267) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 981884780365168694) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708973726) (lf 1130494775062216712) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195205) (lf 7453178241490100633620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 85771235459100) (lf 882796791798988838) (lf 73735)) (node (lf 12148056227) (lf 981870489130188828) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 119853881704506) (lf 57729259986953) (lf 57729259986953)) (node (lf 827437) (lf 138000118448170) (lf 827437) (lf 827437))) (node (node (lf 3288473613) (lf 98965107228724) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 109959619084332) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 9150539933640156676168) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 206716307161192) (lf 6272586614173472079880) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10671546515) (lf 981896878281670732) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 8265042163909842763828) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 1117009263874359380) (lf 16711950537) (lf 16711950537)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939732) (lf 85769020866588) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 8412616117599299239990) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 138001058463756) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 81370840432660) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3342687) (lf 765696604417376282) (lf 548869)) (node (lf 14966841503) (lf 900805692213379100) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 1008906379203444790) (lf 112713432342723) (lf 112713432342723)) (node (lf 134155788370116) (lf 137998776270870) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 221195) (lf 100064886702124) (lf 12752191568) (lf 221195)) (node (lf 15503581351) (lf 1026919677798285356) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 900825485704495168) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 16845881448) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 116557561364538) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1035945568885194796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 9150620998433449492552) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 855777396815904776) (lf 3162371) (lf 3162371))) (node (node (lf 1220745) (lf 117657073336406) (lf 1220745) (lf 1220745)) (node (lf 16711622839) (lf 954862085505450036) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 8486511200076538052698) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 855771899526119436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3482023) (lf 101165808025632) (lf 1597575)) (node (lf 10805813393) (lf 8265042150715703230492) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 105560230330426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1130534358689366042) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 126453166161964) (lf 891820491110137924) (lf 7526974222789667537028)) (node (lf 101166882275492) (lf 105557411708972) (lf 101166882275492) (lf 101166882275492)) (node (lf 121509793849485) (lf 8412679173491640680512) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 5460866824533992112136) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509573) (lf 954868683179196480) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 126450951569452) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1008918473831350348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 882809989696618504) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 123154631475296) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565801316508) (lf 9150593965840568942644) (lf 105565801316508) (lf 105565801316508)) (node (lf 69825498701903) (lf 1117015860944126048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 891817189219811340) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 8781415882289246978086) (lf 2483200005)) (node (lf 12013838499) (lf 8043744272225569259548) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 1008922871206674490) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311496) (lf 134702523793446) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1433739) (lf 963869285632622644) (lf 108858631127110) (lf 1433739)) (node (lf 11678343306) (lf 1035933474257109036) (lf 11678343306) (lf 11678343306)) (node (lf 7449731143) (lf 9150620994035402981440) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 6124994647185017716744) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295670933) (lf 963880277192015879) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 98964502691892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761493) (lf 8265123246295321624660) (lf 1761493) (lf 1761493)) (node (lf 3227925) (lf 909801896888844296) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638235) (lf 136348502573176) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 1116992771199549494) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1130512367248523272) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 7231844334202947633172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 909818391173873702) (lf 1122439)) (node (lf 15369412773) (lf 8486529180390187106332) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874249) (lf 1035951066443415610) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324327) (lf 138001461411888) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 100064886734902) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 1008918473160097836) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 8412679177889687191624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056411) (lf 7453178234893030866952) (lf 2056411) (lf 2056411))) (node (node (lf 14429905047) (lf 112159515197516) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322647) (lf 900818889976905780) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867253227720) (lf 8412697199984778100822) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 918834386655871030) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 1130525561656688652) (lf 6913024035) (lf 6913024035)) (node (lf 3342673) (lf 8191102048734865047574) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 891817190159335450) (lf 548875)) (node (lf 35736342732817) (lf 85769020981276) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 1035927976967716918) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 112159246352428) (lf 891820490707484740) (lf 1269899)) (node (lf 8486322024707295297670) (lf 98964502642732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 7896125303430559924288) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 138001997496390) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 125351036928011) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 1026940568519524396) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 1117002667207360584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 8191120055436793167880) (lf 3227907) (lf 3227907))) (node (node (lf 1515657) (lf 119855828156506) (lf 1515657) (lf 1515657)) (node (lf 16711622837) (lf 8486466143189543338036) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 8486529214475047567450) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 720652911562194956) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3506547) (lf 891800694129475616) (lf 1335443)) (node (lf 123705863938193) (lf 9150485866255372320796) (lf 123705863938193) (lf 123705863938193)) (node (lf 56629748359235) (lf 1008916274136809530) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805189808295) (lf 138001058627616) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 136347495268363) (lf 999907981678854214) (lf 647185)) (node (lf 101166882259080) (lf 119852807700524) (lf 101166882259080) (lf 101166882259080)) (node (lf 120960038027404) (lf 8265123235300205346880) (lf 120960038027404) (lf 120960038027404)) (node (lf 2040053) (lf 6124949611188743929864) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 981890281211904064) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 136347898544172) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 9150611993433217990732) (lf 14967038151) (lf 14967038151)) (node (lf 3195149) (lf 999903580008464392) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 1117018061242564708) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550638) (lf 1026919679543509044) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195735) (lf 1117018059967381604) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 8191246158425383026700) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 891813892429758502) (lf 13221568645)) (node (lf 15235080355) (lf 963856089278496796) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 1117009263874179130) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181459499) (lf 1130512369261789222) (lf 7181459499) (lf 7181459499))) (node (node (lf 1695879) (lf 1026919677798285319) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 918844280247222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1116998269160849472) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 7231799291609604079624) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 1026930675263766600) (lf 117110136283269) (lf 117110136283269)) (node (lf 1396180759362289702) (lf 7896071253637961613364) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711868617) (lf 9150593983432754987092) (lf 16711868617) (lf 16711868617)) (node (lf 3227927) (lf 74773770665992) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 85765799641116) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 8265006136212335362102) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 1103463281961631756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 828753600833699860) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 981870486713761799) (lf 855780697632538666) (lf 1122313)) (node (lf 1368103) (lf 1116978477548781596) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 125351439925306) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 16845881528) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 1117004865827602476) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 963880279876485192) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 828750301493461000) (lf 2105589) (lf 2105589))) (node (node (lf 10805764245) (lf 1117009264881107028) (lf 10805764245) (lf 10805764245)) (node (lf 9076626847213796245654) (lf 8265060178308352278580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 8412724221582542372950) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 8191020978444014092300) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 8412526031313100505116) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8486457137089800208438) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1130512368053829652) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8191246163922941165590) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 891797395594592282) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 7896071240443822080028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377247941) (lf 100064014712886) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 1130500273828397082) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42333143932933) (lf 116557561364524) (lf 108863999836230) (lf 42333143932933)) (node (lf 12416589991) (lf 918834384642424876) (lf 12416589991) (lf 12416589991)) (node (lf 5436448843) (lf 918839885556187200) (lf 5436448843) (lf 5436448843)) (node (lf 2007219) (lf 138002265931850) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 7114014731) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1026943867054456876) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 8265105227498765598796) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 104465953783816) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 1026943869671735392) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039993) (lf 8265123228703135580212) (lf 2039993) (lf 2039993)) (node (lf 14832803997) (lf 1035947769519194202) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 855775198061051916) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3424633) (lf 855777398694952996) (lf 1089541)) (node (lf 8265006124671624773776) (lf 8265060165114212745244) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 109959619084346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 137999447359520) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 98959939239947) (lf 1071978769856446558) (lf 647215)) (node (lf 32438747488291) (lf 136347495383084) (lf 32438747488291) (lf 32438747488291)) (node (lf 5436465227) (lf 981890280339488832) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 630578721601978376) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 105562445267008) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856916) (lf 819754095341912116) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430036119) (lf 1117004865827848268) (lf 14430036119) (lf 14430036119)) (node (lf 3162383) (lf 882780299124572168) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 126450951569419) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 98964503085108) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099727) (lf 136347898544234) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440961) (lf 828747003763834900) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 101166210678822) (lf 11074183301)) (node (lf 1351717) (lf 8412697168098940895260) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1035945568885194810) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 138001058709546) (lf 876645) (lf 876645))) (node (node (lf 7600842271574581133446) (lf 98965375500340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 1026930672914726956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 8265096218100487585864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577650871) (lf 8191029983444245594120) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632915856606773254) (lf 109960491778120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 8486367063997741006900) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950549) (lf 1026937271729553492) (lf 16711950549) (lf 16711950549)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 963856087935975452) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545776) (lf 7527172402059630149686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321377) (lf 1130493675819008012) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 8191237155624174780436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989884648439812) (lf 85771235967004) (lf 909831589742592042) (lf 1188989884648439812)) (node (lf 10846928735012479320070) (lf 98959939239980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 136347898544186) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 138003608961118) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456905) (lf 100064887128118) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1026937269984591916) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 981894678385999944) (lf 14698586323) (lf 14698586323)) (node (lf 1153058959936684220) (lf 855774098280972296) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10805764233) (lf 981902375839809622) (lf 10805764233) (lf 10805764233)) (node (lf 12416639157) (lf 9150503893848021368884) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 8486529212276024311894) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 7084369465202851627036) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 8412679167994082541622) (lf 15235375299) (lf 15235375299)) (node (lf 7047258211) (lf 1130494776001740822) (lf 7047258211) (lf 7047258211)) (node (lf 3424599) (lf 828750302701420570) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 720660608143589402) (lf 90117)) (node (lf 14966579355) (lf 8486322014807327686684) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 8486484158687564480566) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1130511268676403222) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646729) (lf 98959536521227) (lf 107764891713604) (lf 1646729)) (node (lf 12282290339) (lf 963869282075574316) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 8265042170506912530496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181819056) (lf 138002266832970) (lf 17181819056) (lf 17181819056))) (node (node (lf 1812111379) (lf 105557411708939) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 981902372551442476) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9150611991234194735176) (lf 14430134419) (lf 14430134419)) (node (lf 17249018049) (lf 747672310303211528) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805747849) (lf 1117010364392734806) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 8486457135990288580660) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1035945570495938646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3285391) (lf 104465953980448) (lf 1597573)) (node (lf 123705863954589) (lf 9150449837458353291292) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 1008911876090232890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214755541699262988326) (lf 1130514567479771162) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000834017453136398098442) (lf 123154631229484) (lf 12348883024) (lf 81000834017453136398098442)) (node (lf 12416491657) (lf 1035927976698888236) (lf 12416491657) (lf 12416491657)) (node (lf 5436448781) (lf 954868682575216704) (lf 5436448781) (lf 5436448781)) (node (lf 2056419) (lf 138004682096720) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465171) (lf 9329164346) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405347) (lf 125351439925292) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 981896876067078220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 1117015860944044043) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559221) (lf 8412724202890844700724) (lf 12953559221) (lf 12953559221)) (node (lf 53332690001999) (lf 1026943867457142880) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408183) (lf 104465953816588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 90166933454884) (lf 1409392645)) (node (lf 3422871587) (lf 8412670146501176623132) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 112157300195386) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 138001461313572) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 954862086109429812) (lf 107759119499332) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 981890277923356716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 666607517010395144) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295474325) (lf 105562445430848) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759972) (lf 1008905279020417076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 8412679184486756958292) (lf 15101255893) (lf 15101255893)) (node (lf 3326223) (lf 8191246156226359771144) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 136348770959466) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 1008906378532044854) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 1130500272620437512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 693635711844433940) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 7453376409769309945894) (lf 188423)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 1117012562409111610) (lf 57729796874309) (lf 57729796874309)) (node (lf 630829) (lf 1130525563669954602) (lf 630829) (lf 630829))) (node (node (lf 5435957261) (lf 98964502642699) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 954875276826345516) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 954873080621727816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 855768600722751496) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282159251) (lf 1026932871938015243) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 8412616116499787612212) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 116556689129556) (lf 1843401) (lf 1843401)) (node (lf 3375389) (lf 6493920523659648335884) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939724) (lf 1116978477548273692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 900819988146356278) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 138001461116940) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 828747003898052630) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 8191120065332397817882) (lf 286727)) (node (lf 8191210140627843104918) (lf 918820090991296540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 8486529194683838267446) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370084) (lf 1130525562327777302) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 352267) (lf 9328607276) (lf 122058542874718) (lf 352267)) (node (lf 15503646887) (lf 1035926877187244076) (lf 15503646887) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 9150485886046581620800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 138004682752110) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 117656804573242) (lf 5570256915) (lf 5570256915)) (node (lf 1369121227842879504) (lf 117654858416172) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647172) (lf 1035937873914544200) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 7231889363602151653384) (lf 3187075) (lf 3187075))) (node (node (lf 1515669) (lf 1008926172627337306) (lf 1515669) (lf 1515669)) (node (lf 12953526453) (lf 8043744285419708792884) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 1008926170412744794) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 7231844329804901122060) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3359091) (lf 909831589071503392) (lf 1204363)) (node (lf 12953329821) (lf 8412616103305648078876) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172896167501956) (lf 918844280247222330) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 1130494776672829472) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918813498284261508) (lf 7113900039) (lf 107764890861636) (lf 918813498284261508)) (node (lf 96768164659336) (lf 109955995090988) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793800333) (lf 8486466149786613104704) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 5534653800828964536328) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 954868679756480523) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 1117019159478976556) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1008918475173527628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 891817188951375880) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 1035953267949748324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372719) (lf 1008905281033994292) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701855) (lf 123153758896224) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 909831587729326092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 828759099599880230) (lf 4630683653)) (node (lf 15235063971) (lf 8265105201110486532124) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 1026937269984591930) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843598295112) (lf 138001058676774) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1695883) (lf 981883680853491723) (lf 999907975907491910) (lf 1695883)) (node (lf 11476942986) (lf 105560230330412) (lf 11476942986) (lf 11476942986)) (node (lf 7449862223) (lf 1035933475868033088) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 6272568599774962565128) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 963880280480464968) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7379562419573154644020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255881) (lf 8412697198885266473044) (lf 15101255881) (lf 15101255881)) (node (lf 3277077) (lf 8191264170624869285896) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 136348771008632) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 7379562420672666271798) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 1130514566271811592) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 7305631310497920057364) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 900805696441352220) (lf 8781559997477323096102) (lf 1237127)) (node (lf 15369281669) (lf 1026906484061798428) (lf 15369281669) (lf 15369281669)) (node (lf 12101532530700077023300) (lf 123152416636986) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61030076833871) (lf 1130514568956166192) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1026932871938015276) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8486466154184659615816) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 8191047997842755108872) (lf 2105595) (lf 2105595))) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 7822338320538517733428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 8486484176279750525014) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 7896017197248293535772) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 918834387998048310) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130485979774369812) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 104465953898518) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 909831588668850202) (lf 286739)) (node (lf 53330676293661) (lf 7379562406379015110684) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 9150620988537844842550) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616163) (lf 1130493676758532122) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1400971) (lf 112159514787884) (lf 107764488208452) (lf 1400971)) (node (lf 11879637157) (lf 100059450884140) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 8043699256020504772672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 1130525565549002822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 125353654517818) (lf 14161191059) (lf 14161191059)) (node (lf 1581233) (lf 119853881704492) (lf 1581233) (lf 1581233)) (node (lf 186922681532436) (lf 954875278302806092) (lf 186922681532436) (lf 186922681532436)) (node (lf 3252619) (lf 855780695350837256) (lf 3252619) (lf 3252619))) (node (node (lf 828750302433935496) (lf 119856096591962) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581241) (lf 963869283418030132) (lf 1581241) (lf 1581241)) (node (lf 15101305037) (lf 1026940568922259546) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 855774098549407756) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3252619) (lf 87967910199328) (lf 1597587)) (node (lf 123708011454621) (lf 900805695837372444) (lf 123708011454621) (lf 123708011454621)) (node (lf 47834058006599) (lf 1026930672914726970) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846534) (lf 138001461280800) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385035) (lf 136348770959404) (lf 108864402686022) (lf 385035)) (node (lf 32438747504683) (lf 123151745237036) (lf 32438747504683) (lf 32438747504683)) (node (lf 990904631520952460) (lf 8412697187890150195264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 855760904141242376) (lf 2007269) (lf 2007269))) (node (node (lf 10537312403) (lf 1008911878707740736) (lf 10537312403) (lf 10537312403)) (node (lf 819754100241744018) (lf 7084369478396991160372) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577716439) (lf 1026932873683042380) (lf 16577716439) (lf 16577716439)) (node (lf 3244301) (lf 104462732296200) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 125352782102535) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550622) (lf 9150620987438333214772) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195727) (lf 125352782151780) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 909804097522712588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 909828290939273254) (lf 10000375941)) (node (lf 12013887651) (lf 9150548916650155622428) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 981902372551442490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1130514568285077542) (lf 7181262891) (lf 7181262891))) (node (node (lf 1433759) (lf 98963160465415) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 954873077803057196) (lf 3288703019) (lf 3288703019)) (node (lf 14966972615) (lf 8265060189303468556360) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7305586267904576503816) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 1035937872303685639) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396180759362289686) (lf 8043645206227906461748) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1761481) (lf 1008922873220038740) (lf 1761481) (lf 1761481)) (node (lf 3277079) (lf 999873891047030792) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 900805692213264412) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 8412580088802280210486) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556703776) (lf 1130484879725854732) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457353) (lf 8191102047635353419796) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1188959098322862084) (lf 1026906486276390940) (lf 104465954062378) (lf 1188959098322862084)) (node (lf 30239724199971) (lf 85770363551772) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512009) (lf 125352782102586) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 138001998348358) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715085) (lf 1008906378532012043) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 112158642372652) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 8265123239698251857992) (lf 5839151171) (lf 5839151171)) (node (lf 2105565) (lf 7305631303900850290696) (lf 2105565) (lf 2105565))) (node (node (lf 10134659209) (lf 1117009265149542484) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 8412634130898297126964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 8486511197877514797142) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 666609717644263436) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 810733701947621404) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 954863183674900534) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1130514567077117972) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 891795196571336726) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 8191264180520473935898) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 8043645193033766928412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 1116992771602710582) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 138001058578458) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 119852807585799) (lf 999907981276201030) (lf 42334217805837)) (node (lf 11879637129) (lf 954863182198259756) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 7896161332227578953792) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 9329000506) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1035951066443415596) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 8412679180088710447180) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 50029859659795) (lf 1035951068658057312) (lf 50029859659795) (lf 50029859659795)) (node (lf 172627285393450) (lf 8412697181293080428596) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832738461) (lf 1117012562409242714) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 828755799320117260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3449251) (lf 855780697229885476) (lf 872488965)) (node (lf 1335331) (lf 8486421093999130017820) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 963882476215304250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 1130525562998865952) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 98965375107124) (lf 7453376426261984362564) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 900825483422728236) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 5534689829625983565832) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670547) (lf 1116998269764829248) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 9150404814656219037748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 112158642618444) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 126453166194790) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1116991672091082804) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 1130485978969063432) (lf 122610245099679) (lf 122610245099679)) (node (lf 3506497) (lf 855768601528057876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 136348770959367) (lf 1071957877524906022) (lf 13221666949)) (node (lf 55528894275619) (lf 8486484144393913319452) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 117654858416186) (lf 40136939708425) (lf 40136939708425)) (node (lf 876621) (lf 138001461362730) (lf 876621) (lf 876621))) (node (node (lf 1187857) (lf 1116991672695062580) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 1035937872303685676) (lf 3288703013) (lf 3288703013)) (node (lf 53331750412361) (lf 8412670170690432434248) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117028512710705334) (lf 675614717875765256) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777031044682629126) (lf 1117002667811340360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 864790091615698996) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843413) (lf 1035944469642133588) (lf 1843413) (lf 1843413)) (node (lf 3195163) (lf 5903624713299868942348) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 1008892084880769052) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595480224) (lf 7822320307239519846454) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101304993) (lf 1130494775330652172) (lf 15101304993) (lf 15101304993)) (node (lf 3244363) (lf 891794095449096212) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989885118226438) (lf 1116978478555529244) (lf 8781541985277836836906) (lf 1188989885118226438)) (node (lf 10847144907794593103878) (lf 864790088797028396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 7527172407557188288576) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248936113) (lf 16443179112) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879587985) (lf 1116992772206690358) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1035944469373550636) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 8412724213885960978504) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 828753600028393480) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416458903) (lf 1008923973335646294) (lf 12416458903) (lf 12416458903)) (node (lf 12416639157) (lf 918833288486420532) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 1026938369899003990) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 828747003226963980) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 7379517370382741323804) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9150548930943806783542) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 1130496975025029142) (lf 6778806341) (lf 6778806341)) (node (lf 3490135) (lf 855771900465643546) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 828753601236353050) (lf 155653)) (node (lf 12819095703) (lf 819740901202378780) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 981884782781349942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 1130512368188047382) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 98965375057964) (lf 108864403341382) (lf 1138699)) (node (lf 15503515811) (lf 981883680853491756) (lf 15503515811) (lf 15503515811)) (node (lf 113813212455107) (lf 8412616123096857378880) (lf 113813212455107) (lf 113813212455107)) (node (lf 2097328) (lf 16845881424) (lf 2097328) (lf 2097328))) (node (node (lf 3422724115) (lf 109960223064122) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622125) (lf 1008923970718318636) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 1026930674659786824) (lf 14698569923) (lf 14698569923)) (node (lf 2105569) (lf 8191102041038283653128) (lf 2105569) (lf 2105569))) (node (node (lf 12416458901) (lf 1117010364661170262) (lf 12416458901) (lf 12416458901)) (node (lf 1515703) (lf 954862084163272756) (lf 1515703) (lf 1515703)) (node (lf 9224362949183415074970) (lf 117656200757334) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 693631313797922828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3309935) (lf 882806692772347936) (lf 1204359)) (node (lf 12953329823) (lf 7527172387765978988572) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 1026926274868150330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 137999044706330) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 125353654517804) (lf 122058139566174) (lf 112710479093893)) (node (lf 12416589961) (lf 100062672109612) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849541) (lf 8043744292016778559552) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056403) (lf 138003608305758) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122323) (lf 900825487650652224) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840803) (lf 1117018059967332396) (lf 3959840803) (lf 3959840803)) (node (lf 65426780905495) (lf 981896877409255500) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 101164197412872) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 1117015862219309152) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559197) (lf 8486511179185817124916) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 1026943868799320160) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 909828289194442764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 828755801064947750) (lf 2483134469)) (node (lf 11208532131) (lf 954848890023739420) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 112158642372666) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 1130525563267301412) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 963869285364187188) (lf 909835983359918150) (lf 1695889)) (node (lf 95668988559498) (lf 1008911876090232876) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 1026926276613275712) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 666607518621007880) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925125) (lf 918844284475113544) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 1026919677798334516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150857) (lf 963886875604074580) (lf 14430150857) (lf 14430150857)) (node (lf 3178773) (lf 891787499989942280) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397525) (lf 8456585227) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421881) (lf 1026920777309962294) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926440472734) (lf 138001058430984) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 828750302298767380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 8191246172719034187814) (lf 319495)) (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 119855223881786) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639368545190641708) (lf 1130534359763107882) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 2214731785) (lf 98965375664180) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 963882476215304236) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 8043744296414825070664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924200) (lf 7231817306008113594376) (lf 25233924200) (lf 25233924200))) (node (node (lf 14429642899) (lf 112159515033676) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 900818888634728500) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040033) (lf 1117009264277127252) (lf 2040033) (lf 2040033)) (node (lf 3391773) (lf 828743704692031500) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 85770363043868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 9150485880549023481910) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 828750302432985110) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 104465953931290) (lf 155659)) (node (lf 1318945) (lf 981870486714007580) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1026920777712959542) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 137998776467478) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 614411) (lf 109960223064108) (lf 12752191592) (lf 614411)) (node (lf 127005875298467) (lf 98963160465452) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 900825487046672448) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1130525565414785092) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 119856096297018) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430800) (lf 117656200593452) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 1117002666804592712) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139))) (node (node (lf 1319049) (lf 119856096428122) (lf 1319049) (lf 1319049)) (node (lf 1515701) (lf 8265105214304626065460) (lf 1515701) (lf 1515701)) (node (lf 14832853197) (lf 9150593986731289870426) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 7305631306099873546252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3391859) (lf 891800692518862880) (lf 1335435)) (node (lf 15100813469) (lf 8486403079600620503068) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 954873077803057210) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1130496975696117792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918820095354028164) (lf 7113900043) (lf 107764891058244) (lf 918820095354028164)) (node (lf 101166211170440) (lf 112155286781996) (lf 101166211170440) (lf 101166211170440)) (node (lf 120960038027460) (lf 963875880487796800) (lf 120960038027460) (lf 120960038027460)) (node (lf 1728691) (lf 5682227753418909384712) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 963875882433953856) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 136347495776300) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 8486529206778466173004) (lf 14967038163) (lf 14967038163)) (node (lf 3326217) (lf 909831587460890632) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 125353654567012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 8486529193584326639668) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451415) (lf 1035953265735155812) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 999903580276899852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 104465954029606) (lf 9463472261)) (node (lf 11476983971) (lf 8412679153700431380508) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1035944469373550650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 138001461329958) (lf 7449960523) (lf 7449960523))) (node (node (lf 1302663) (lf 981883684142137396) (lf 111057654382666) (lf 1302663)) (node (lf 95668988559498) (lf 1116998268757737516) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 1116998268758081600) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 981894678989979720) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 9150566961834990714964) (lf 16711950551) (lf 16711950551)) (node (lf 3162391) (lf 909801898499457032) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186389) (lf 810733698323677212) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 7822284278442500816950) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 1130525561388253192) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260743) (lf 7453205263087864905748) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 954848891969896476) (lf 999890383050244134) (lf 1368199)) (node (lf 125906229436549) (lf 1026906485403975708) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532526851584983048) (lf 1117015860944044090) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826438324303) (lf 138000521101360) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 963870384875814966) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1035940071326973996) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 963880278534307912) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 693629116385280008) (lf 2056413) (lf 2056413))) (node (node (lf 118209782210711) (lf 1008922873824018516) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 7896125296833490157620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 981902373625217110) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 8043591149838238384156) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8043735279319965663286) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1130491477332590612) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 101165136936982) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3228009) (lf 891797393983979546) (lf 548883)) (node (lf 53330676293649) (lf 7527136358968959959068) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377215173) (lf 1035927978309894198) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482311) (lf 1130494776270176282) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1663115) (lf 116553870049287) (lf 107764488405060) (lf 1663115)) (node (lf 12416508069) (lf 864791188308672556) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 8486421113790339317824) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 138001997692998) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 126453166161978) (lf 10403111059) (lf 10403111059)) (node (lf 1450129) (lf 1117012562409111596) (lf 1450129) (lf 1450129)) (node (lf 14295916741) (lf 9150539935839179931724) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 7305703361494888349704) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 9150548929844295155764) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 9150612001129799385178) (lf 15101304989) (lf 15101304989)) (node (lf 3326257) (lf 738667310071709708) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 3375481) (lf 828753601907441700) (lf 1597603)) (node (lf 15101075617) (lf 7896125283639350624284) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 109958276907066) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 1130512368859136032) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385055) (lf 8456077323) (lf 12751536208) (lf 385055)) (node (lf 58827026571307) (lf 125351036928044) (lf 58827026571307) (lf 58827026571307)) (node (lf 120960037978252) (lf 981890278997311552) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007253) (lf 630578719991365640) (lf 2007253) (lf 2007253))) (node (node (lf 12147925139) (lf 1026926277485690944) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 8043600170231632674868) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 1035940071595622476) (lf 14967038103) (lf 14967038103)) (node (lf 3260685) (lf 1071961174046523400) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 125352782102539) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 1035926878798266420) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 126452293779558) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375425) (lf 999876089399083020) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 109960223064075) (lf 101166210482214) (lf 11074117765)) (node (lf 15235113123) (lf 963856090620674076) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1008923970718318650) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 137999850012710) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 98965107064884) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 963880277192015916) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 918844282260521032) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7453160220494521352200) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1035937874518523976) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8265006135112823734324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040023) (lf 8486529211176512684116) (lf 2040023) (lf 2040023)) (node (lf 3293463) (lf 8781650052977196253192) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 918820090991181852) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321437) (lf 1130485979237498892) (lf 15101321437) (lf 15101321437)) (node (lf 3490121) (lf 104465953882132) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205138888510980100) (lf 1035913685531148316) (lf 101166479114282) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 1116978477951549468) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495625) (lf 1117019159478976570) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 138002266783818) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 963886874261880876) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8412697192288196706376) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 720650712538939400) (lf 2105533) (lf 2105533))) (node (node (lf 12416376981) (lf 116557293273172) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 8486421107193269551156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 9150593984532266614870) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178789) (lf 8781316788803793485836) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 810733703289798684) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 954863185017077814) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 1130488178931875862) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 82470352060438) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 828753601639006240) (lf 1138821)) (node (lf 10625756967207516225552) (lf 8412580074508629049372) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840311429) (lf 900825483422728250) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365639) (lf 138001461231642) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 119856096297004) (lf 108864000032838) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 963870381587218476) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 8412670166292385923136) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 136347495383051) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 123152416636972) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 963882477557563468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 123154362876000) (lf 50031738707987) (lf 50031738707987)) (node (lf 172627285393434) (lf 981883681927544884) (lf 172627285393434) (lf 172627285393434)) (node (lf 1826911) (lf 119855224012890) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 855777397084340236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 101166076461092) (lf 1409359877)) (node (lf 2617548835) (lf 918820093004709916) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 981896874993221690) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1130534359092019232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 864790088797028363) (lf 891820483728162884) (lf 1187979)) (node (lf 58827831861283) (lf 918839882200645676) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 5682263782215928414216) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 1116998268757737483) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347742228) (lf 864790088797077556) (lf 169328347742228) (lf 169328347742228)) (node (lf 118211661586583) (lf 1117004866230616140) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 882780300735184904) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 21475369008) (lf 864791188308705334) (lf 21475369008) (lf 21475369008)) (node (lf 1008928926708973774) (lf 1130488177992351752) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522881) (lf 7231817312605183361044) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 136348502523915) (lf 882809991709884454) (lf 13221798021)) (node (lf 55528894341157) (lf 981870487788011548) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 117656200593466) (lf 57729796874311) (lf 57729796874311)) (node (lf 876589) (lf 1130512369530224682) (lf 876589) (lf 876589))) (node (node (lf 1140957193) (lf 1116991671687872523) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 109958276907052) (lf 3288702989) (lf 3288702989)) (node (lf 53331750395977) (lf 8486457146985404858440) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 5903651732698609958920) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 1117002668079775816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505339063) (lf 864790092957876276) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745097) (lf 9150621005030519259220) (lf 1745097) (lf 1745097)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 1026906483658686492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933327044768) (lf 7896107283534492270646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564941984) (lf 1130496974353940492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260747) (lf 8191246162823429537812) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122437) (lf 1116978477548142603) (lf 909820590197129258) (lf 1122437)) (node (lf 10847144912192639614982) (lf 900818886352863276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 7822320312737077985344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2097390) (lf 16845832296) (lf 2097390) (lf 2097390))) (node (node (lf 792721505079361672) (lf 1116992772475125814) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226791) (lf 116555346772012) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8486511190180933402696) (lf 14295916691) (lf 14295916691)) (node (lf 210015244697710) (lf 855775197792616456) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1319063) (lf 1008923970718318603) (lf 1319063) (lf 1319063)) (node (lf 136901614297269) (lf 8043735278220454035508) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 1026938371241181270) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 855768600991186956) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 7527091322972686172188) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 963870384271835190) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 1130500273559961622) (lf 6778806309) (lf 6778806309)) (node (lf 3359067) (lf 7231844337501482516506) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 855775199000576026) (lf 286725)) (node (lf 14966579351) (lf 9150404801462079504412) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 8412724203990356328502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 1130514567211335702) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 100059182366731) (lf 111063426596938) (lf 106507)) (node (lf 12282355879) (lf 1008905279020367916) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 8486403099391829803072) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 138003609010270) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 116557292929082) (lf 5570207763) (lf 5570207763)) (node (lf 35737416605713) (lf 1026938369496236076) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 1035937872572366920) (lf 14698569875) (lf 14698569875)) (node (lf 2105537) (lf 747672311913824264) (lf 2105537) (lf 2105537))) (node (node (lf 1319061) (lf 117656804900950) (lf 1319061) (lf 1319061)) (node (lf 16711622839) (lf 9150539922645040398388) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 8412724223781565628506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 828750301761896460) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3342703) (lf 891813892027105312) (lf 1335431)) (node (lf 15100813471) (lf 8043681221830785957916) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 1035933474257109050) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 702640716170477700) (lf 126450682658827) (lf 130854232637544) (lf 702640716170477700)) (node (lf 828759099600830600) (lf 100064014286892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 1130534363252768862) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465157) (lf 918839882200645643) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959840787) (lf 125352782102572) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672326) (lf 8486511192379956658252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 1071957875511640072) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 123154363039840) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058205) (lf 1008905279691817012) (lf 12685058205) (lf 12685058205)) (node (lf 53332690001951) (lf 1035951068054077536) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 101164465848332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7305676356389798494246) (lf 4630618117)) (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 981901273039798330) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621353597059760200) (lf 1130534359360454692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1302667) (lf 963869282075574283) (lf 8781560015069509140550) (lf 1302667)) (node (lf 95668988559498) (lf 1026926274868150316) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 1035933474525855808) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 5682272789415183171592) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 954873081225707592) (lf 14295408773) (lf 14295408773)) (node (lf 9002839869819446395028) (lf 98963160514612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 9150548947436481200212) (lf 16711868629) (lf 16711868629)) (node (lf 3195157) (lf 8781541966586139164680) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 9329164394) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 100062672142390) (lf 106115691421857) (lf 106115691421857)) (node (lf 1004422578034032798) (lf 138001461084168) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162439) (lf 855771900062990356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 85771235573788) (lf 909818389563260966) (lf 581639)) (node (lf 12148056197) (lf 1008892086894460956) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 1026943867054456890) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 138001058758704) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 100059450884107) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 981896874993221676) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 8265105225299742343240) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410315284664) (lf 7305604282303086018568) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282224791) (lf 1117004867103031372) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 9150485879449511854132) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040009) (lf 8265123247394833252438) (lf 2040009) (lf 2040009)) (node (lf 3440925) (lf 855765302456254476) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 6715425576528734748700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 900819989488533558) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1130514566540247052) (lf 6913024067) (lf 6913024067)) (node (lf 3260753) (lf 828753600967917590) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 909828290133966874) (lf 286731)) (node (lf 53330676293663) (lf 1035913683047759900) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311491) (lf 1026920779055136822) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788124324) (lf 1130534358420930582) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1155211) (lf 109960491499564) (lf 130854635896942) (lf 1155211)) (node (lf 127005875364007) (lf 1116991671687872556) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 7822338327135587500096) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1130514570432561222) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 123154631229498) (lf 10403094675) (lf 10403094675)) (node (lf 1450159) (lf 1008926169741606956) (lf 1450159) (lf 1450159)) (node (lf 1531270608053633044) (lf 109959619362888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 7453250292487068925960) (lf 3219847) (lf 3219847))) (node (node (lf 1515681) (lf 1117012563684425818) (lf 1515681) (lf 1515681)) (node (lf 16711622837) (lf 8412679166894570913844) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 1008926171754922074) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 7453205258689818394636) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3424627) (lf 8191246169420499304480) (lf 1597579)) (node (lf 106113677893777) (lf 900805694495195164) (lf 106113677893777) (lf 106113677893777)) (node (lf 47833655337027) (lf 963880277192015930) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143297191) (lf 1130500274231050272) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 9329000492) (lf 108864402489414) (lf 253969)) (node (lf 101166882275464) (lf 116553870164012) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713499443340) (lf 963875881829974080) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224480056518695862450) (lf 5903588682303826657288) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836931262867980292) (lf 963875882702389312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388643) (lf 8456585260) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 1026932872340865100) (lf 14430134471) (lf 14430134471)) (node (lf 3178765) (lf 104462732099592) (lf 3178765) (lf 3178765))) (node (node (lf 981871590655615114) (lf 1117018059967332363) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 1026919678201331764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 1035953267077333092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 1071961174314958860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 882806693175001126) (lf 11074084997)) (node (lf 12013854883) (lf 8486466129995403804700) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 116555346772026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 1130511269750145062) (lf 7449960491) (lf 7449960491))) (node (node (lf 1433735) (lf 1008905281637974068) (lf 1071967769371410506) (lf 1433735)) (node (lf 26941055131685) (lf 105561572507692) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 105561572851776) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 855766401699463176) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 1008916276754251848) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 7822284277342989189172) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843415) (lf 1008922871877861460) (lf 1843415) (lf 1843415)) (node (lf 3211543) (lf 999873890375827464) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230805) (lf 819740897712635932) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744801) (lf 8043645207327418089526) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818464) (lf 137997836943368) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293511) (lf 720657309608706068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 963856091224653852) (lf 91266445082662) (lf 1630343)) (node (lf 1026919682161262724) (lf 1035913684658733084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 1035953265466703930) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 1130525564072607792) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 112157300195372) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 9150548940839411433544) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 6125039683181291503624) (lf 2056381) (lf 2056381))) (node (node (lf 7896026205551422750854) (lf 116557561544788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8043699249423435006004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 9150566962934502342742) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 666609716033650700) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 8264952078723155656732) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8412670160794827784246) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 138001461182484) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 891795194960723990) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3309929) (lf 8191246166121964421146) (lf 548899)) (node (lf 10625612834976808796176) (lf 7822284264148849655836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571875973) (lf 1116992771199942710) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 1130496975293464602) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 116553870049291) (lf 909835988728627270) (lf 1155085)) (node (lf 11208532105) (lf 900819985864507436) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 918839884214009920) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1130534361642156102) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 7114014727) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 119855223881772) (lf 12953460881) (lf 12953460881)) (node (lf 14832804037) (lf 8043744298613848326220) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 792708306576998408) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 1026943867054456843) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 963869284760207412) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 1026940570264436826) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 828753600296828940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 855775199671664676) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 8043699236229295472668) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 1117002666804314170) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 1130514567882424352) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 9329164332) (lf 122058542219358) (lf 647199)) (node (lf 58827831877675) (lf 7114014764) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 8190984947447971807240) (lf 2007221) (lf 2007221))) (node (node (lf 14295408787) (lf 1035933476740448320) (lf 14295408787) (lf 14295408787)) (node (lf 169328347856932) (lf 8412535051706494795828) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650887) (lf 1035940072937799756) (lf 16577650887) (lf 16577650887)) (node (lf 3326221) (lf 7305793433487435923464) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 125353654730852) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1116991671688314932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 1117019159881777254) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408193) (lf 76972793921548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 117656804573195) (lf 999900283486847014) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 8265123215508996046876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 1026938369496236090) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 1130525563401519142) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 98963160465419) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 1008916274136809516) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 918844283602698312) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 675614716265152520) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 109960223342664) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091763) (lf 8412580087702768582708) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101239497) (lf 1026937270387376212) (lf 15101239497) (lf 15101239497)) (node (lf 3326231) (lf 5534689831825006821388) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 954848888547016732) (lf 121506840682637) (lf 121506840682637)) (node (lf 7121298999747529801888) (lf 864791191127326774) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17248821471) (lf 1130488178260787212) (lf 17248821471) (lf 17248821471)) (node (lf 3162443) (lf 101165002719252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 85769020735499) (lf 891817191233077290) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 819754091852234796) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 136347495776314) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 16845832272) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1008922871206674476) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 9150566955237920948296) (lf 14430150867) (lf 14430150867)) (node (lf 1810621) (lf 720650714149552136) (lf 1810621) (lf 1810621))) (node (node (lf 1237141) (lf 981902375571374166) (lf 1237141) (lf 1237141)) (node (lf 106115288719541) (lf 918833287144243252) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 1008923972731666518) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 828744804203675660) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 819740897981153308) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 8043744286519220420662) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130491477466808342) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 6272613645666841002010) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 747685504442744864) (lf 1204357)) (node (lf 10805829789) (lf 8486367050803601473564) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 954868679756480570) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1130511268944838682) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 123154362794028) (lf 1071965575314260038) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1008906378532012076) (lf 12416589989) (lf 12416589989)) (node (lf 5436448837) (lf 8486457142587358347328) (lf 5436448837) (lf 5436448837)) (node (lf 2023635) (lf 138003608223824) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 136348770959418) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 123153758814252) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 963882478899740748) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 123152416636939) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285327898) (lf 9150566944242804670516) (lf 172627285327898) (lf 172627285327898)) (node (lf 53332690034775) (lf 1117012562812010586) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 7305676342096147333132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 891817190830424100) (lf 2483101701)) (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1008918473160097850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1130496975964553252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187975) (lf 900818890580885556) (lf 8191246189211708604484) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 954868679756480556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1008911876761583680) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 5903624711100845686792) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1116998270033264704) (lf 10537312389) (lf 10537312389)) (node (lf 103915996995733) (lf 900818886352912436) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 8043744303011894837332) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 7453376393276635529224) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 126452897923174) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 21475368992) (lf 954863182198292534) (lf 21475368992) (lf 21475368992)) (node (lf 8265145767599913156766) (lf 1130491476527284232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 85764859985931) (lf 999903582021730342) (lf 1105927)) (node (lf 10773348923200854310916) (lf 9150566931048665137180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1008926169741606970) (lf 44535120453641) (lf 44535120453641)) (node (lf 827469) (lf 1130514568553513002) (lf 827469) (lf 827469))) (node (node (lf 2214731789) (lf 1116991672963498036) (lf 2214731789) (lf 2214731789)) (node (lf 3020201997) (lf 1117002666804314156) (lf 3020201997) (lf 3020201997)) (node (lf 53331750363153) (lf 954873079279550536) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 6125012661583527231496) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517546408279781031942) (lf 109960223506504) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 7896107282434980642868) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040021) (lf 1035944470984310868) (lf 2040021) (lf 2040021)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 1035913683047645212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602263833815416992) (lf 8265042165009354391606) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 891794097059708948) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1187977) (lf 1116978478823964700) (lf 8191246178216592326704) (lf 1187977)) (node (lf 10847144912193109417990) (lf 918833285130780716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 7896107289032050409536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181819056) (lf 138001864179780) (lf 17181819056) (lf 17181819056))) (node (node (lf 1204243) (lf 100064618856502) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1117009263874179116) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1008916276150272072) (lf 14698602707) (lf 14698602707)) (node (lf 210015244697694) (lf 7231871349203642138632) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1237129) (lf 1008923973604081750) (lf 1237129) (lf 1237129)) (node (lf 12953526455) (lf 8265096207105371308084) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1035945569153761366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 7231817308207136849932) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 8043600157037493141532) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 8265123229802647207990) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 138001058545686) (lf 7047258181) (lf 7047258181)) (node (lf 3391835) (lf 7305631313796454940698) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p31729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x494e70d925186fe0e2c59c524fa49a377e37786ed0dd2024410091b1035e1e9c91783b51bbe025c0f391c31ccd493618082f323ed377e18982010dde1bac8fb8ddf0602474491783de8f4f080418191f706021e9c1da524b86420e72424c84b109245b2924c747108a1c92923ce170caa388a878d0f11b79490e91183030dde1bac8fb830124860ec41dc81fb07bd490e9119243060647dc18086ef0d4e1a6c3758371040a0ed41ef8179055d491631c8678a4870c0c8fb87a723070ec41459182a48308141ad83b8a46703c490751b1821e46c28c9c0c1018e464a913c31d246538fe9138df503d637da337c0650e7e1df405d866f0501377616080bb238a1e126ecce3f1bb2377272ec6e91cbe447472e523f817647ac8cd523d90661dea71fc2d905a238fa91dc76f247320cc393522580ca489291bc063017647b40af523581761ce4385c70b0f1a0c32919c33722820e72918c84b0f5148be1da922d86fe0ee2389c7130e4e01ca915c6e9223a3a426dfc0eb01ce36fa911c393244548a68b486e0a44f07b40f88e108f1f1e143c7830a9bb30b3c6ec5225807a01ca911c385076145ae8b586e0a44303ac8fa521f8d4e1a6c0fd91b506e20ee290ece530c3e3a3a90dc8450e6148663748e151c46187c88e8e20a42f01540535215908a1e128f5d1eb0ef5484e0329200a423015c055520f811e01340534783898a132474747178ef21dfc38587170e461f3c3c1520d8e7a02ea905c0bb0e721cf438587130e461f2c3c1c78300ed482605d843b0e7a481e41987caa40b1dfc40387cea40708ec1665201848209ea8f3c10923ce1df28ffc6ef0dd61a9c34d837107be0ec28fec3e70a4610fa8fdc61f087547e601882cca33302448cc51f78dd61a0a8fac0bb0e721c2c3c6830a8017022c16880e1001547ce88e8e92a3e301cc00281588f1f21143c751e9a3d202ea8f7c8330ea147b63a891eb90661cf28f4c73f23cf44440ac47938e2e1e4a8f2c1f103e6382a3c1c0090875002e17386e90612465c3c6800b00c6019c3858dfb1c0a1e0c88e82c123c7195470351e18112022c70b51df90861d328d9c06323654776031803f01ca476e03991d9817646568ca87228ebf208c3af518b8dde1bac06080f32315475e1e48359076146a68d48778a3ab07c40ac51d385fa0dc28e8c1c72375473e4218778a39b21143ad51cb848e0b328e4c8430f8d471e25d806703e602ec39c873d0e161c4c3f087cb09c6167c21c51c5908a1cea8e1c1fb05e647061e683b4a37f1dac10c470f8212018c38751bd876a03641dd84b7042e02ec8ca876aa3771ba48dcc091035d4636353869b00d601b41b8918ca36f1c2c3918072a36b07ec1e583b4a367042405d870f8e721cec39e870b0e1e1c4c3b5875b0ea208640d0859f02b546c61009184a35f1d4c411877ca35b056403991ab8e9a46a64218722a34f21143a351a586260f7a8cfc093233d442e04a910aa3471c5c3bf51a18efe02ec38b8740a3331ba48cc519f85f20b228cec0912331466e1208278a33304540d95197861202ec3c6919590861ce28c9c053014d464637484c70986463e74b911d1d39463606680cf0771462e1ef83b4a3131bac33e51878d461a6c1458634a30b1ba4874c09103650ece35d90e887630ecc06983b0a3070c0433c80d507691e9e37583130d091c7e38f87a6a28345043d4424f849e094435751818a1a45fe3f886e30e3b1c7441f517d8e4245228bdc6bb22da1c863908848a2f30c4c8bbc7070d0945d61ce86910ae145ce0b48370a2e30fec25a516f8d7a190c36f479d8fe20c7438e879d067145b635d86fea26f44dc3d4516b867245a641b8799908e1e628b3c8370dc5457635b915c8e3720e438d87b907791fd63fa87218e4220d4371516586060ef28b1c70b0fc213928b0c4ed0a19457e36484350a4d45761948344a2b7048419c51598d621c0437351578d220ce28aac6bb0dc5454e10985cea2a31c843da514f8f761c7440785cea29b173c407871d0f760efa8a5c4ef0ae1452636386fe8f43212c3d0514784260efa8a2c229028607823cdc79b077e1c6c3dc5143909245064258796a27f0c6c19c513d8b1a1be2417c82f0d251fbe41d87eea277047489cc11b0d5d1ff63f5884b0ff944de4258834a26b1a4c400883b105d44ce29387eb2263212c3fa512f90761e6a188c31706220362896c031006617d2162c2f905890bde17b82c6a257165c20c84aca2531b7c893c5cd224b20e441d880c8c131acc30451238d8e0d42890c4ed0a15447e00f8033084543ce1f890f2a23b025426683f10925446e18591198ef2210c3c6511789a6081c29f85bea22b01bc22686d50895444e3e6911190461d4a887c0cb01a200da125c24904961aba886c06f099a112a885c4cf0925442636885bca20f19f434282f5220b135c06c51038b2612c2880c1fd0b7d43fe25c84e6a1fb164c25a50fb817e033411c50f981a608e287bc7c721eb210c3f050f3812a133424550f19b9615b46e645c18d6e09a430745bd8b8203542de50ef84da099401b50ed85f60b22875c5930df143a637090e78dfa439641a90e390962122870c6bf0dc5437e08e81aca1bb1b0437150db89f613f401b50d98dc61a2c19b50d786420e6a85cd0b92162187c82f50d58b3e434e278856ea1a31374235c43508d5) (ReplayFast.packedGroup 6 0x46b48f882ed100e38a43bf8e549ca7039417291ac9c8f01840f492830ea6208c3be874d10861c8c07280d501a6394c8d6807305da001c01f8e471cab09f430886789c8f39949488e469ca707a40728e5185d246b2727ce4f0dde1bb41068def03c601840f48e5125061d3442187230ea6208c3be80e503d203540698061235a01cc17482ed000e09f494786110cf23992728c0e51bde07a406991ad05d24a3c70b4e4f8dde1bb41068def03c606d407281e901aa031c03086e91c2a022408492830e9a1d4442188330e461d740d08e5d1ca6447424784a71ca23954727845f24b539762b68e57041239326f7c2011bde39348c181f70406466406a80d325124a944be9191255125f637686e90d361bac352808b011a38b472f8e5d223a148c2a085dd1cc2172c4be52a9a512080472d820124ae4aa2956c06123b54aa69529183032a06bc0fb8203040246640f480d501a60184376869b0dd61a9495491b701760bac15d8e331d1619e431785dd1d0a150474092ab8b96148c62a51b780c246da954c1f7254f03940748e38a54b080c1008e869d4f035406984c1098a3a4c75392a38c5e19e28c8c4cb097a131c8c892a18cf218bc748529f8caa396a94ec45b08754a6e2e584e8a337034c063919b04f2480e9018e2ca35b01848f888070efe09e40098007235947c6030872b0eaa47c294cc4cb232147ae8f5827ea52f38dc88e8e349bdf37bc8c1c201230546de8db8738a4ab1ba426184c71c0e44747024def83ee080403092571c660394039872310861ce43a68def05d2497472d4def840207dc71980e504063a1c0f480610dd249546f7810102b6148c740911d1d06023426180baa4ab08040fb8e3301ca080c74381e900c249546f1808724d602ea94ad1ef0eb9471600c80bb238a1c323c4c8070f11472e04991caa5270bd433c5291848e0b2a3e1c8330f851f463d987d0a51f023c164528d8e7602ea87ac0bb09d243d439c528b85ea19f2924c03d00c203940db8075249204ba944c09305ed4a1e93783c29bc306d40dc92711bc10b2e04982ca813b018406e809d00ea4a1691c8732a50704240ac528189e2167c2b8527f8b3e369293ec20124f70bcc1da42bf81160afa93cd1990d4e1a6c0c991b106dd49de42687ab908e1eaa93ac06101ca07b410b815923de1dba939c7e90f661cda938c08f01ea485a937c8390f710bde12682f6a32b02ec8ca8074a4d313bc8c0471d8e3a1fc2892d1250b9d49961e483b0a4c31aec370525f909a1ffe42387fea4b347bc3c34839907620e2928c7410175474670e9183a33238028b4cdff22a3466470d4e678ff6204442847ed908e1fb26efc31d067106be0d787a89bb3124c74147a98dd61a123d3c2cd1cb51c4e17d867e85670e141b641af835e0acc92687a7035e0acc38983b10792386a389c313035e0acc92686a70d360ed4102869524460dc234ad18323110ace70e86a30d2a39c414f860b23321a9c34d829906ea390c74487130566180460642b3956e0c0c19082b307391c4e1898aca85670ef48a887a8835f1c4c0d7924d05661e9e100920e8567497c0d7c71305663874738919906061a9c34d829906ea2f1c0d78313185106be92e9199077a380472d8e4d0f6e0ba41a78799035d1c4e15987a71bbe39a4738925d0dde1bac3898c2906fe0e541c583db178e31dc5a381f7063647446ec825924b1245e8b483368e2739c4183830524ba246448b8e5b24d20b3c7268e4304820a8c1618dc70f0e495c3894ddf9c3a1e9e92f924d04021e9c9178e6685670acc9268ddf24c1483e18983b48e8f1b142d286fe8567499490787a910961ed41598e691ce20a7c72183bd24a10ace9328e1d2332380492e8e5b0566483c3d4884b0f2e0b3c1688de324aa37bc080874724db0c7419b5265a41e1ea44258797069a0c84930926524ba396c15981af1c9a39c4934c2950532390c1678e68835f0d34932925d1cb6022c8cc8e011ce206bc16782d51cd2378c1528dc724d207a410181f71d0e38cc8ee926b8986131c25e922b1d0549a607a91991c02024437481b323a200940198e3303da477425b80d909260bd4933ce83098a3a2a92ec09124b906be73880911c860cdc151829f1b8e39a40d78de305a2396c12382ca835f039c92b91991c0249546f78101244a49240d75265a49a498e10083b8a4c3387492fd2231c35497616582c90062034c8c24779a3361c2e3858778a4b7010403b52518d2a1a8c305925b17ae303412e9250a4b70dfc1bc8b5b04ba330a92cc3370f3e1efc42090dc87b30c4c1ec5253866e493e3cf87bf10821b8a907c39d073e0c9c190831d05661d1e3a3920f249e36f470d82a5054638641678e12a41f38746e392531bc6466470080f1241e071c71981ed24aa37bc03181590e9a1d4c42188230e8a1df40d7919b0092393414b8e42a4a70b541688e43054239a23a3d2531c3a496471981f723a2378c06e8746a4b303943a3519983fe46623a3d25700c201cc3918725108621143bc8747233639340d78de305aa0b4472182931cd106be04886e924aa37bc09781b5035e06c4060801f014d495604886e924a9495e04886e9007600f46f18def24ab043c0e581b0a4a70184045924d249e494c1da81e9040a08240fd8df51c4e384407281590ea6208c39f80bb098e130c25e922b1c45)) (q (ReplayFast.packedGroup 6 0x38748eb8e1a8f4f035406986790c2207a43d38e891d420814104845f1c1a375c75247a781aa034c33c861103d201842308dd91bc237e471981f91c0204243d34df98f52002c8eb81fb1c6137868cd8e8703f638ea6ecc46101aa034c33c861103d201843748dd90b3a08243a08e850212378421d87c70f9a210c41187e10ea613a4728815a9bc3002400b91f09bb31ea40058dd91d0e475c73c4dd988c2035406986790c2207a40308dd9040a37846ebc1091bad376606a80c70dd23a142e584e90fca20cc3e5843b07c20f9c6ec4de1841a1ea40058def0416475c6ff4ddba4721f926ebc0610f4f148c0ad911308791e0e2308061241501ee26286e900f6132c26481fd0e1d1dfe88e8e9a8ef71e0c74b84c11d391d0674382071c01061639c80ba80170614102800b1c991c2e2e5846909d10f4e120822080171d0406a80d30e1619e4308818503f208141e9800b03d201848e88e330f4e3a1c04480e524d608823a0c0d3030a08140638e41030a0814726470b830a08143858e8b05da3932385c185040a3a2c0c2820507a61c2c743470fa3e63a6a385c4cb0e1e37bc0f480d5018e0184374870b035e38543a091e11c2e491c05d8655223a124c39e92191c420f841f588331c3e1f2c94e47419bde07a406a80d3019a031c03082cd251e00d411d8dd7010e00ec05d82210e72184430f88431c421c8c73f470b8e16061410280d3018e384a385c70f018e03543748185040a07e426581e900c2022405d873b108a1e143ec870b09260f8488e873d10661f2c3a08e2b1c7238d422f91fa8e83061406386e901aa081426581e900c2022405d873b108a1e143ec870b091e125488e873910861f847428e810b96117c271470b8112132c72687a71d0615b432a870a8e1f06140fc92a6830b002c06380d3030a0b246fd4221a34209ea0c2c00b07a6382c92a8df9044237bc6fa808903d20354069806105d2061470786790c2209ec3bf88070e8202ec0748e08830b002c6fc82e907a6382c92a82211bde37d404481e901a601840c28e070ada1954700921f1bee039405d873b108a1e143ec870b8582198c2404185844237bc6fa808903d2035406380610dd244742498e0507c20fac30f8e030082116c21d87c90f962114419870d0e7a006405d810301ca37ac6fb81851bfd0f6e3348bc687a7002c10382091c01088606980c7047609041668dfa80f71ba426284c9252d002e6f7877b1c3a01ec71983db02aa034c8cd870f1cca39c400582211d1603540698679018e1ba4351869b0c724474741856d184232d41648ac3056e396a110cdef1c3a02243d381e901a6018437482ed0996088413d877f100e1d043e780bb1ca603747418de30ada4a3c94f8cb484431864744400b9bde387404487a703d2030406980c700c208841e98e6901ce0b943858e8b0996465c1648e5b00160b3c6f192171c851c2e17280d501a619e4308870b04f51dee069815500f639941ed8def243e38446ed8de101aa034c06380611c620f2471780e723b238f433c8611061a1e44419877b04f6480490151d98cce47da732c07b02aa37bc0698e651c3a487c708519b83fa08247194e6580f60eec6ed8e649cff113422a80769ccb38cc0c78e709ca7035406386e9223a124c74083e10a46131c21f482d908e20b43494e4781d23a12720c2e91c270b2472d4ddb87b601ec0aa80d3243e0ec41a68ddb1bc30ba48cf8e2c9bb701840f491e723351c3e743921f1c750f6e03d815501a638ac90f8e4c80f701ec1ed870f1bc2376c1a692651c9537861ed820d02aa488c8ff470f8dd6384c1a683b10dde0834387922307bd1c3e709834d041203940f492651cf21c3c720874d0e4e20cc3b7821d0b9639da387cdef1c36022407281e900c24a446f08e590e1e0ba405d84bd0986131c9158e748e9b018472343db80f603946f781e900c20f6c7268e531c3a39a4084928324ea1d340da81b91086460c6f1872300ea49c401f8e4287b701ec1ed8e4c9c9f48e43c843db841a37bc07281e901aa034c06680610dde1bb43758e1d1ce21e9c04481091c9e06d40f18e65042e0f6c3b78771251e20cc4118e5b0e221c9c3a8873f05d2056c05d851f1cfe01d400c845508660f842258e809cff00fc14f8e429c9f1e9c06080c7230647c401c803b014e378a03dc0e51bde07a406080c700c20eec6ed834d0762393c70e80891cca460c3d38e8523e200e401d803f0082378c7218e7f015249c42538e691d060b9425c91d900f547c66f78e1d0212022407281e901aa033406380610dd201d439188430e121d3400c815b07c2147c2498e8307ca0f9c73f8e8108de112a3d3c0d3018e08ec12087a6a30708340aa8def04163a1422f9183232314c47404e659bde0d341d88e1d021203940f48061036a399410c876f10661c9c3a88e6102b6147c742918388aa0354066845f08ca3a0473f83e9089539961068def069a0ec470e810902aa082c0f480610dd217242de851f02b61d3442187231cc214c4740845f1d0939860728e5d80c201ea72ac2191ca3147c2e485bc9c9f0eec6ed834d076239326edcdef03d201847278e131c2a4a0c3a688430e46376a723c03f00e5376e07280c1018e018403980390076029c6ed4e1381ca37bc0f48e471caa384c9488e511c2d39560728def03d203540698061047a) (ReplayFast.packedGroup 6 0x1ea26f3c0bb0e721cf442188330e461f2c6f2cde50871378617f8de6890737846f784829be706540f58e3f1c6637c61b283b89bdf3784178800b0dd2004c62e85c30b92171c28f806108be46246f3c4bb0cf218446f34deb8dd237a604a84929bcf1f1c21e4de1885a31743bcc77923111f1e3e388430fc213a262ec0130ea7135c8c4473180760f9c24d809f0e661cc441988450f961f8c3a9490f80da0bc406c47798d461a6c3bc47a788ca138a3c2c0950dd2124c1f58029091e0bc406c80f521f91dfe17f92a28ef71724274477985ea49123a9c0610dd2117c21c8e5109c51d062e386a30d360bd433c85310c711316177928e89073a141e9d1d71ced0bde07280e701d23a1473691c31c710b361e48e728027004c8c4407b80760282009c6e9002601ec04a911d09a2123c2498e93092a0f841f58e8d08b63a7c3c284bb01d219e430884e521ee0b220cec0e709821e0a03dc0130f0a004c74f80e90016018403d870b1cc6067405a91e503d63a1c71d83b9076a470c1a68365077639bc3bc8e56833b19e430880131d3612e407480890016018474383b9033a066c74992a31cae0ba41e9419b897201841f3819a859301840cdc45f087501ee0098e9b1d3e032c06284d51d260f9c22f8e870336398c03d877f23c901ee00583b508be004c74d80e90112018403d82e31cde0f2473c407b897201ea0cec34d1d3612e4074808900c21f2c3e6883310461cf43a980bb05d2395c1b292830e81066e00583b9069a3a7c074808900c20bdc1668e570476091c722803f00ee1c8c42187090032066c3bd407b81761ce442187e109ca125424b849b1d1a48446f4401380260c0417080d7019215b43748e091d063a142478493092a0f8403d401380161bb437482c9002602540ce40138592004c2b6800b0dda1bac7418e99076a1ea48e183170bba38dc2e5890e862f0c441e4918c8593004c164856d03e6022400586ed0d361bac35284b709aa13447478e8309063a641dc85410e823174074834d0212148c2d0923718aa0b8c2ee91c31cd50b262b6800b0dd21bac1648317012a0b0c2498e5b00520ed41888684862f1c2c72f42c9819613441648e5e833b123c249802901b20fac3d384b4802706640ce8317002613143c2c3011d0d1316705800b1d0e0ee41da834d077649d471d91b51cf1004e04486e90f0a0254268848f092612541f084c505c20c0474280131c1113163c280950dd2134424786ed09260fac25a802909891e9e07a87a88f0b15b418b819d0332002c3a08e8306020ee41da834d077649d471b91b51ce90c5e18b8e8706021dfe9208e788ef73a7c04484b90e16398c174923e8e17024c164431780d61c2c704830100160ed4920856d0dda1ba4241809509a2123c24980d907d60c5c8c584b48e1715b43748483012a13442478493092a0f8438582e1060201ec742470b8ada120c04a86e909a2123c376849307d612d403584c580161bac06c80f50d09120e7418301248239d2161c09305f60b3401a86e909a2124a03dc089002703a422f91c68017002c074801303f63a12009d2a70017002c6f780d501a61ba43d380131c4244749518de080271e9c6f7800b251247840f480d501a6018400982c303f607f403d877f01761cec42287850fb23a0495186e91d02447472d8e8b1d0619542418481002e198c16042c385861c2c10487a70dd213143bd911d24cd1dee74b877b097e48aa262c4c50586034c06a800b0f4e1c2c104807b040e004c6f7928923c207a403086e901761ce439d8843108a1c8c3ec8e8b1d0244747008e331d06460c2418de5801201d2262c4c50e150b0e06980d500161c2c95182c28e171c2c8c4475ba5123962385c00b0f4e1dfc6f7928923c207a406a80d300c21c2c71587e9040a1ecc03d87438e8602ea009c7a7002607ec0fe8e088e83382c2b68e0680271e9c00580d501a61ba4709820900f6004c161911d2546499a161c2090f4e3a0203dce4105d63a049518e8a802701ec709820704121e9c6f7800b251247840f480d501a6018437480bb0e7621143ad87851d02447495184c50e82067c00981090586478c70747419c2601ec39e88330ea21ce4421876b041216740f486e9033a1d0471944c58412390a03dcdeb1bca131403d8e3c898b1e9c0da81b7037237c425f84c5245637cc8c98de69be3383425c8ea29bcb1e9c00580d501a64a8c6f24deb9c26082400592891c5e381470982091c5e37bc005928923c207a403080bb0e721cec42188450e461e14721919b033206d41038209036e06e46f58e8b0c9e37bc005928923c201841618007230601d26f5ce031bd537960da8e35036e06e46f891931bc9390e0058e41a512396a717c7a70016035406992a31d01384e70991891c571ea40058def0416475c3d380d501a64a8c7394e138f4e0814704477f81aa034c3748e1325323a4c753877e9c274a8c74984bd1d213836374918e8e171e9c00580d501a64a8c7498e351d2a1c2c7484e098dd23a04743911d0ada3a0a702ce5b05d63a2a3a0c7411caa37fa3d3c7a72311380e8c98dd49bff01840ad4df980c200e403b4c5d8d4a167434d842d0a821ba46328c5d0ada148c7034de180164a246f78dd9835e491c71444838caa120a3d3c7a7098e12ec74f82091d09375e2e590f48f4f1ea40058def0f4e))) (q (q (ReplayFast.packedGroup 6 0xd0a373c6b10dcd1f2e04890de835b02440d641ab812206aa0d8c0910361161e3748586889f01bc227445180de1142225c06f08951f1e1f8910c8f53002c6e647858016372a3bfc00b1b911de60058dc28eb3002c6e04753801636ea3a8c00b1b791d2e0058dce833f022408181b7033d1c9e39388330f220c320efc0e7244907760ef86f703b91cfe39f81b9036e3db239fcf8f03763f3239ec7e109cd114e037845287bb170c2e284ff0b090f5e1ee86f507ad1ce6009873906260ec239dc7b30fbd1ce600982f30d361a9c39c8371040a483a39cd22300251cc642187588e1f04040ac44c5801637120fcc1f901b1124e01a8428862f058c08f42f788ba482215ac09321d909ee16791f48027004c3d440bb80ca09ea03bc73f0175004e00982a51ce1004e6e3800b8e1e490c3bf870f00ee47dc00587c701220bf403691bb076a1bac37783b906b20f7c11780d909ae0d940098dfd03ea39ba03bc7c70e1e1dfc00582fd07720d341da83bb23861cec3a980768367208c3a540778dd2024400581b301fe46ec0da9199002601dc93a81f51c7501de6fb81ef1c15004e3d4870f056a004c00582fd05ee01dc39d42f780161c3c3c28013856a025400586e9002606cc019849300ef13448c44013856a1ce40098e151c320b9403b91f6856b0bdc387877f00160bf41dc836506b24a2426287a9056a002c38783b900e2470c93c42b58e1e002c1da8013035e1de470b82e305760ad470c91c30e62222c18b47319c4a38446fa86ed0d361bac35284d709aa389c2a085dd25563882262c70f0efe002c17e83b906b20ed403680610dde1ba437587c7012246ec0d980ff0e620f7c11780d9096e1cf405d808b011a131239ec70f00160bf41dc834d00c21cf4419875102b21c3c00582fd07720d6400991688e631ba4048800b036603fc8dd81b50e1e46c417e83b906ca0d341da83bb251201b403091c30e761cc406284b7011646f405d8ded007a46da3e3c70f0efe002c3c2c2fd07720d640098e1a8eff1ea439cc70f0026002c353869b05e60ed41dc83c922a20dc2387c70f0f5101de374911d0026002c03084d1058637ac01983eb230a387c70c8e2123c2010422d80e700ee1c8c4218739017612ec712470f8e1e462239dc6ef0dda1ba439d477980263762398cdfb24ea38b2387c01300161bbc37686e905ea0bdc70e8e85012246ec0d98025021e1cc400991d11c3a495c03084b709a2135c26a8e831d0e3a041f3870e8eb70c54487473b812246ec0d98025021e1cc606c80f501f6079a387c45f0a4601d421c853fa3921c8a262c01300161ba47118e5f23f206ca166c0bb22c61ce2009c01301ce03a473682cd002603943bc43d3861e0362166ce470025065e002807380c201ca009c7a9001613141788013096e065c16692a123110b360cb84b70982131c3748e9f1d321e142e14197896e1ba425d84bf09721c3c70685c30efe1e147474013802613141e98e8500271314178806d0026022400586e90e760b340f88df3238603ec7098e0101b2171c29f808f012a24347408de31d06065c39842cd8e76131416687c7098a1cec3ad918923ae1f6473c475b8f8e1d6c21684c500160bc41dc8365076a470c39d80130dda1ba434d86eb0d4a16742ee85410f960c5c4c682b711391f1e3e391890e7613143bf8e808f8f1cec3e39189098a3a1c3ecc45f0016018437485c70b86147c2e48de08f8f117c39d84c505e24a2403680130112002c03086ed0dd21f1c71980fb01b2023c04a8de309623a0c24d89608f8f16743e38dd68e77131470791d70e76462426a8e728e771cec8c4475b898a475c3ad473b9c1e13148eb84d71cf21a9470784c500160bc41dc83650d3610b426b854123861bac37685dd1be64a24009808900c21ba46b3873b01761f2c15d8d9d1b1616946b647cb8dd2319462f85a518a51cee2688e0f098a002c17883b906ca470c6f980610e7a20cc3a8873b1c0e0424291815a8e771cf441987cb0e7621143ec873910861c8c22f8e0f098a002c17883b906ca03140658013011201841f3843908fa148c24a849b1bf202ac6ea4d678d4a1a6c21685410dd61bb42ee86e91c5a37ec2e585231acd384e0f98e868f8f1bb4375820d0b9617743e34e0f9ce20a6426247c78dd2317c6c582bb1cb5131626282f30016483a3bcc00b05e60ed41e491c31c611d068f580ba898b3a142628779096e12ec25f84b90e8238323bcc4c500161ba43a985c70b861d0428f85c92322117c3e387789c131f24701c8450fb1317604982ef01b1123e04a848e8ef3018422f8c5c898b022426287790e1e3a1c72681f323120bd433c870b0c223a2472d846905d237ba387c6e9097a12e43874def80c202ec39c88430e4601dc00382208ef3131474084d52311131621684c50ef1379624a84e498bb10b421c843d07c20f9c6f5921d1d3913167438e4d03e6462425d8013011201842688e8307ce13140cd861b1d1113163e487cb108a20cc3ec873d08fa02ec24d82e91bc6131472d448380c23792009c2f718ba120c00982cda312002c37582ff0efe3a041da82cd0d09004e009800b18ba380c6f791f70dd2171c353869b05e60ed41dc83c90a6a0dc2702c0bb23da056a701c01318ba1d043d44def8906004c374800b18ba46442e347418dd2002c3a044838906) (ReplayFast.packedGroup 6 0x6ec7ea523f811e48fc920cfa30372408a91fc091201948ee8d5815885bf015c05542558f320b7c19e425384a60954357522b81160b8c92852258bb21712911c065047a1c2290ec61f087948660848e04a42f12346f4858d2315484610081aaa41f1b0c37e520b81f648260fd80d8a40b03ec901c1fd01b1480626a8450a3ff0f341d751fd9f4e010c7eb50d98f6e1ee43cc883921b147ee382867e9093212441a51f98936125c7b451f78462437272bce57087147ce0798f6ea3e319543c351ed8076126c04f51eb8ada11f23c5c81d0f15479e31782908e6b1d7c39a809ea3cb01d48f1cddb09c9477604982f901b147663868724a3af00f40394e0580c638128eac05d006d47462f886d70d5d471e2648617087546fe29c91bd83fe04540b751bb8a6246de26984508857133421551b586520e9c1a251b384020be41d751b181ea02aa8d2d0e30df546462769190a34316948cdc747232f173c8c9c80f10a146463a3850d0fde213a8c7c141068946362c886f8a31713fc2c05189821e06aa8c1c4130c1145a6358916888570fc422644218842008c21551698e021be28b1c057094e45461f58422a28b16842e7510d89da44163f6850aa1eb13e428e50f182d243b636c8540a1bf1b641b74fcd86360d4a7c7c6a90c16182402e83ed08453a9e19483469d4b0e8c1a24ea388321832750c6d902d20dba74fc7050df13a762f780369d371bd433e4e998e0e19f2406c7072349202e405880d0fda20e428686890dc53a5e0a6851c9d2b17bc2f680369d2713e42bf4e918d661be2747c6bf1d1b1b8c118d26f077d088e118822301b126e60a78348838304ac0e048a7914e19744dc4e8b863a0e820dfc089010e084c0df4e898f5a3a1e41c86e29d0b13bc2b94e8385f2498a740c0650f9e481c8d18e7fa41a003c05d4e79811e03cc06c4e778b1a1612739c3e908de112a738c057015139be2478de907d643f22bcc3e708c2396229dc4d303ee14ec3e58579046216fa736c0630a462094889815e9cd7477c3974e698082039c23380749ccb16540f34e5b8082116c72cc43b1caf14fc03a4e55809a02a22dcc5b909fe15fa729c1ff022a06aa3e5c5790f95394630b86709c9b046c0d54e478d5e092c01b85ed04dd391627f85890b6215fa721c0e3008e12840504e4183aa1be271fc3c9076938f6312862b0d5d38ee2fa86ae9c730fd41f986ae9c6f0e9c1a14e358b2612b2719d1a9017538c641d84229c5f08f43a691a904f138b634e86e69c570ca41a14e27897a06121e8c3d10df1389601d8465094201d470fd285013d387639687e909d1386e33d86f89c330f241d74dc785d209040458065241a48f46e341f980d607e2709c0dd007601ca3bbc2091c0108fe11f82c10eee097a708c3e30871383e02e84228edb086404f921b0ed9383641d84269c170da41b186ae9c0f0b9430c86709c030c048824dff8e921cca6fed1a7026137e691d82189bef0c741cd4df58942027a6f9c3371bdb1e643db83bc9bc714c42254de187d2108a6ecc6f50d093756291815e9b9f06148df4dcd82b64a540d04dcb87d2114a6e4c34d246d371e13c834d075d371691c80749b8713546e0c3e9089936f638c87969b77061439e4d8b87c610ea6b6c3011acf135406c4c65874a078262fc301076925f602a80f303aa029a4b0c7fb0d25222e1dd83ae909748e472e4847a47201ca422c3e9084d210e8d5807290770fbc1f686ae906712fc272478f8f421e5a3c3c2e3059e08fc3c782c08eef1ddc3c34373901e17321b5c36b0d420dca418d205087520be0f991b284430194110474180ca1d02337c2ed0cdd0676046819c8e2f019c38b482b83da47723d3c0e90f4d20a625e929a904f16744be4825898647f2411c10324910276043809c8e1f07b4387481f83da37fa164c4bb059101ee043807a902b002c878407980c201e203ac06100e909e603282788143021c05042c181160b020d0c089034110ee033843a88ff023423f443980ce10e221fc067087d10f6033843c84fb019413e428180ca0a0213fc06504fd057e031815e82b7018c0ad415d80c605720acc06302b111f6046847c89030234240409f810e027a051c0870145204e41d882e8ff320ec3fc47a590761e923b2c8470ec91c464198710902320cc40a477790661dda3a4c8330e91061642181848e13210c38447d79086207a3dfc8430fad1ef63df87bc8f631efc3d8479f8f7e1e7a407c811101d200e40888028ff720443fd47f190221fc23eac8110fa91da640887688fa720a440947b390521f4a38cc84b0e3119963d98664903b1ecc41348198f662062404c7b310111fa63d987e88f8b1ecc3e24807900e209240bc807102d201641188048ee3208c3b8470d908a1c323e0c8450f811a4e41886928e3320ac3494665903a199200cc71900311c5638a80188e231c4400c470d8e1a0062384c70900311f7e084806323a91f662cc9144833f07ac0cf42c581260b12245c095091502b604780ac8157023c055460b8d66182a1a3c6b7068d0d2635b8348891b02542464491812a1242148c06d05210b1e04982c68b031ba42c045838dd2160a2c2c6e90b0915fe374857e889b01bc226416f80d605ba054c08f0151029e04780a68c1f1acc307460d8d66183228ec6b50a390d1635b834486971adc1a543438d6e)) (q (ReplayFast.packedGroup 6 0x164c2114fb1893a11f27c6d23d01753b060348fb10ef137fe014801b0d6a1acc21348439d82210c6ff8f8d00d2062c7924fb180da1ce27c6c06908ba3ec2421cec100de062c4218ec52131210e037845f108538fe9278dde9bff3b0471f806f00d2062c6ff4e3f9d82062c71f4ec3906e1e6489f4ec180de01a47618ec11fb611a47ef4ec39d86117c7c64ef78dbe1c6441a4ec380d23bdc7614fff8f9a481c888920d001a056a79cc4591e713f862f5860a8fab1f5441f487b90f6084c49d4fb183163c827c6c4611fc118ee3cc833c8c6f18ec34e86369f03116c8494ec588c2428a71fc06f213106ce03780691d8a06cc6ffcf1d108711a484e41b39d8a01bc03581b31f023fc20d9cec51c7e062c234806f1fbe210c22a839509be13747628e3f0ad214240c78465019a02fc0378025003600f40808f81205e42fc28a85171bfe3ec40d981b5036e02a480b84a70afe06b20d9c06d00de419401e813103661ca43a681df20820a7c83f4dff837a37fa7c0c84325bd3d4e7a98fff03763e327a9c1bd036e3e02779c71d2241210e71f8ec509be062c28f846900de01ac7f98fdf031e00f408090311086207a75fc6bb0df538fe762806900de3d0c75f84db09be0344066818b031e3b047798e3f1e2b147c2e24e3f80d201bc0358ed303da04040368f01019e033470282e51e5638fc78a4ebf80d201bc04680891e7e3b9c2bd8ebe9ddb08f49614ec588be117426d84dd01a203340348f531e4a4b7c28f85c308ba117c034818b1d8a3b6c7a98eed031e26fa776c1ed0ad60404953815b1dda1d3c2bd8e0324323d32971d1250dc94b86704847c878b1be41e283b4a4330f9c23e4edd83e2486275fc0cd004a43a275ec15303253abe0e881aa9d5b3ab475f8ea903723af2756cead1d5e06ec76e4ead837a06dc75652df81a203342e24dff813e37fc09852d9a1223c7296bd1d900e9432e03780691e3a11747924ef780de01a4762845d1d81396600b80071cb13b6e037806b00d23b6c22e8ed2937f01bc0348ef708ba3bca1cac39501a2033c066839925a60edc2aa85c521151c0e1068192872b0e5438189bf0dce1b3c96c8f5325be4b5c03690cb20ad4b7e2b38954a5bb010403a84070f821c92848c45f08ca424293cc723239210e2865c61b21490e0e369838324f13d4e03780691ea6432c2348f429ea7117c22e8f52a5b70c6c6f94e5b87c6396a96cc0d1019a1b442e24281850246bc0af49bf87324b4c06680d10aaa171406789bf076e422a96ac6cf22b126fe06680d10aaa171496b856724f21b3c96c89bf086a261c96a897a937f26fc96a899aa5b3257c96a894ea5af01bc84d52d58d720dce37f837310a14b4e06780cd00da01ac1b586d324f20ed2968d149259f0ef4966c7bd10a54b2e87481dca59301b4035832906e14b1e2f58638a58b1b244b0915e89071ca43e6845f09054b0e17282208e2f1c5c05d52c18d521ab412b52bf823604440f052bd847a4aee17680baa573138c6e2cdc50fc94ade887844ca56b13542264df185fa37c2959c0c5018619e2958c3eb09154abe08181bb03414aae2bd90f28a7b0ba41404119823214f40b752a98b1a121c2dc52a783e204240db8dcca54b08c437252a38fde1ee2950c4d107f21232401c223253915c63d788030ae14a7e27b92998db21aba474c1690db2154c94c468b8d121a2c474529d8b2a177294dc37b23694a6627f857f0856150294bc5eb0c114546305860900ba454294ac40b082e00da947c05701594a0e2d2908a9c674114829865520b526a67198074931322cc4bfc65d138525e64bc897f0b4226224c9c0950122163c2c1498b9352262c2d289929353167c2d689a8a4f31c0c37352758196031c04a80910d3e17142c3526b8b263a92349c6930fe2142a933c6611331498e3f88692a4b7166c25849658cc62592922c6670df93f16134860a9f733f147dc81b91ec949068158892a077493c19c502b8cb622ba7d0c2d5059e3e827fdc8370f3249b27c9cf9305a240ea752c095011e12c24b2c65d12c93916277850c872f0254048858b072d23a628685d1867212663cf87f2872f13e42c24175893203240638ea51ff60ee401580c702de05d42aa887f011e0244922900d02e249020bac39702ea21fa24ccffb1d4a23a401580c702de03241d7925b093205d41cc887e8933155449f887f0642031c05e80950122499c3d8839d0332263c27f8e451cee498c2c38239134a259c428859d0426203c2e884992055499e048885324c6263c0cc900ca4c7025404884ff0b0e272c2ce9148a4b700ac063816f0aaa23f20bac17b02ea3e222bcc4c10af1495632e8878910b221432e88d8a49326ec32e88a89ff723a47fd815524c54916047809124893fee92a88889f13023c0488f7d9f123df27e3c6c124b53e269248fc703763e227becf7d1ff5498e360832124b5495e92b8352a4b70d4c37192578e3e210292ac65d11f1491e2d08570a47f025404884ff0b093eee01d8075250a01ea474c8e910ce3a96047809102ee05f40ee48e991d200ac063816f02aa3eec91f8555123e1b040bb86e3106a1e841a9831906363a9445d4f85837a06dc7c248139026213a7ddc393248d3df67dd81bd1ef949260db81b91ecd491e0c0923f818e03241d7923f018e03241d7808f012205c4922d00d1f46) (q (ReplayFast.packedGroup 6 0x1602255c6af107610ce2f98036885f1c1c34143d587ca125c23e43d1899e15ec2e1439187221b9a1e2c245052109ce02b80a6842f187c95d401980d6006403482171db63b5a10bcfef003201ac22f84611fe9077e2cb851c836713bc285412989de4412093c7210df502ce021876c8033210c7628fef031e077c6f98711042e006422e806d00d2017c4df8f071e9a126c21940199fde210c76281df1be61c4410b8e7f031e01b4034801907aa3bbc75881b300d201b40c78eef03da040401280b302b647bc3b78efd043206d40db92111dbd02ce22a84ab00d201b46ff80d1019e033428f85231e0a3bf42e285d7078900664218fef1d8a077c6f98711042e063c4df84551be600a400d88590ab6108c24a88431fde3b140ef8711042e3f6c25885650a9e172422e84bb1cfe37fc08080691d72148c00c80b3011a02247a58ee90bae3aba059c0ed03da12ec02f8dba80333fbc42181011d8a077c6f98711042e12ec22e88590a9e159422a80290036156c2118eb9085e03b40f685c900be02cc1e887570ee61c3c10c8273003204a4093838d11850f467f780ed092a172425d83d09d7303b40f685c910ae260c77a815a90b33fbc4218ec503be37cc388821708ba12ec0c781011d72147c2aa89bf03da03b40d9815b10b2268477ad1ef1c0a1dbc172821d0e361b9275ccfef10863b140ef8df30e22085c0c789bf10863fbc76281df1be61c4410b81b312f6148c7f788431d8a077c6f98711042e11740d990c09d6b08646fcc77307a31fa42734217831e040422a806d00d2017c014801b07a2021c0218f491e063bd426083e703da06f406f8433092a108c284855b0abe04c410b874523be1c24139870e8867010c043810103da037c21992f087a311540c780691dea3ad46fc8f171cfe12ac0348dff019e03341e88385075e3cba6fcc1ed00d23d24260808d00da3c0c080805f01d60b9478a8df923d2147c291834d1e9e3cbc96f85c9043a0eec97a4eaf9d5e1be2388c0d1005212346f981df1d8a063c42181011fde01b4034805f092a129c7db8eb91fe63c0c77a81ed037a037c97984338e66486c8f7843302b602e421787109fe7210c02181df1d8a063c07189bf03da06cc3b64eb983be3fbc0348eb89f6f01a40438eb99d6a117475c4fb58af606b27cac5410ad13c560f680eb1c0939fe06780cd245e004a219c74f08664a3210bc1011c0a061428f8745042d37e63b7876b23de0614219c43302b537ce0ef92e8842f168c09841df9fde210c01e8ec5031e37e481980e5042e077c039845f08b601b4830803d0202115406880cd0e461c948ef87bf234e40c440f8ff320da147c2178433092a129c2df9067086315ac23e41df83be0394230845f08b600f4080805f2186410c039823d0e461c9485e91df094e207c866842f011a1c320efc05f03be117c230829f2101077e0f680e50202077c17287232472477c8e7881f086a10cc73f421788be11842188fb708c2117c036906f04b2039401e8455042d10c6072846108be00f4080806d00be37cc8378431208537ce072845f01a203347ca874d0e46477c818881f1e2a3ed22d1c5090ad1085e03981bd010e07b4072803d0202017c39187250e52168c8ef91a70ee20b94387812f042e0d3c6f94431810e10c2819c45f08c240ca218c23d08621d3421791d8886308f404380dd0e9a1c8c8ef91cf2446056c21880b50175432e372907f89de41fa6fcc5c9031e117c23080bf003640cc6fc81b5037a029c7db4df983da039401e8df891f70e1447d4dfd9bfa1d3a762c0691d8a432c79052eb892a108a860c395134221244d347118086021c08081ed25e2037c399872f23de1c440c2827302b13b167628feea17b02fc00d80aa895700a400d84ab25f140c60fa852302b53fbe975806f1fde42742349098a05b01bc8424ff3817e00a400d80a9084606d47f9501983ea05627f7c18f1fdd405680a846508ce432280ad0bd08d243027f7d2eb1fde01bc816806f08d240c27f9c50902613fbe7f781b325d611a480a884301ca00f497b8ff2836717240d94ff380de01ac7f94fefa02a4bac421806f213201ac0378fef03da0404072803d08aa01cc6fc87230e4a17248ef91a7103e04c428f8509073215a22d1c1ed0202039401e805f0e461c9439491df030a469c3b8881f0262086428f85090b92168c1ca8568a02b210c066806f004a06d40db90190356405280cc025036a033442192eb08d206ac80c52f98a2e108a80cc1b700de406297bc1ed1bf11fd635f87f50a4d4bd606780cd075d3abe06680251d5d06ce2e581b2a5e306f497852f380864bc606f809e9fb700a400d85911fb51db60de876ca5df1824976c6a90a394bae03780691e3a033c066838507260edc79547d58dbe1f5423652e980de01a49748f371e82118c7a252e9902a3cf422b8f509e7301bc03686d50c71205622e8f388d4b167406880cd00de01ac0348029004a1a9434d86e90ea637ac8c285410a4620544bb4df99bf201ca973c72300e54b9616c80a0a49f1c142ee43d580da01a478180ed1ddd0f461ea83d0a4270adc86b50bf80de01ac354869d0a81424e3f9879f06793b1622f8ec4a0ff1c7428550658426174a820c4c700be07d42918857032f039c17281851c0a1c8c0cb5017848208827efc2e92425212642492609fb7) (ReplayFast.packedGroup 6 0x16942d08b8aa17f03342e190bea77703142df53b98122023c0f253b785de0b1a9dac41927670fac24653b1a762196c32e8af2a7632cbc3318d3aa75f0a5437353318a9235ba69cd3311a714eb636b828b0bd618d29d5cb130cc6348a8adc4eb0d22456a9d4c5a519494b3e96786fca56f17bc2f592b6a74f197432d8ae8a74b18e431a93a389aa112a9d0c415252d456e8ad851ca73f1edc1e1539d80a6029a694cd290cc62c729cdc66115954e662f78608a603168498053978dae17cc3574d758b5a16846ba5395810611da9c9c14325dd463e109918ea72316b46b8538fa24a1b8a9c6c121227d4e2e2f782630c1518ee37182590c754e2635d86bd1a6d4e1e36a86aea70b13443404af589e22bd29c1c71b0dc14e0632e8afea6ff4b7c248537d8cce0c0c341537ba24e498250ed31d14394de62768d6ea6ef4cec37d5375863620b48b3522f842648ba9b9c661165d4dc632f8baea69319649a4536f8cba2c9a9b6c0f3014d4dae90e930ea6d3134433e45d18ba2144a9b3c8170f9d4d962d286faa6c710d432193630dc53fce12c83fb1fe54d8e41e87d30c414d4632c9350a6c30c6c3658718a19b179433490cca52719746b1528b9942197455f4e9d8c1e182c20e8e9c9aaf4a2c94986611aad4a4e32e928b95f2196457e521da5161a123fdd2930d091fc640787fb0fe21b1490e47f98d8a16948a4884d109e21443f687f9101e4872517c9d30cba28ba90ec4ed0b4a48724e6c9cd0cba27ca9afcdb90cba2cc29aec6d706e14d6e32e8ccca4eb13b493a913ea6b3333c32e8acea6af2a4432e8bb8a6a729ec32e8b5aa69b29ac32c935294d74d34535535584ba4c2e98590dca6a719844f052538636494a9a8c65d158d4d3e32c934d8cba27729a5c70126814d2632e8b24a68f4c749a2d33f26872a3498dc661175d0f4e18a83d296bb4c6c5ae53418da60e1c373533f8cb21974544533d950219745c2533b8cce19f2522ca450cba275a99cc05501594cde1818680a66b196c4ea533386360cda998c65b0cba2bc2997c7010cf94cb67f0863726570a4c340532984b23f82993c65d0cb629fa922d2450cf94c96106924ea647134406c4d2fa64634bc330865f15dd34be59186631a5d28f63318a3c9a732cb43318d38a647196c32c865d15d54c86546866316ed4c5618d9314991f196c647531f899647d298ec12b24ef1a2c93b531b8cd22d624f4c65b13d14c6632d8b6aa62f04ac3459306a62b096419b5157a5be12325b9cb730cb62eba288d1570a214c4e2019120a6230fc4266848ca61f134433c530d8032253a985c31b122d4c266ef833906362f12983c63b0dc54c1609d8036a60703541db53018b4a35a274bc59708363a5a743c6bb1d0d256e00c895a924b006449249578032255a97fc03100660b1c06b8de8a577034c06a92baa5fb0be497dc20107694be688287b6a5ef140401b52f5a50e1b8a979c6c70df94bc610f80d8a5d3214437d4ef78bca1af477b5141a28237da972d261226e37da96fc3f907d6182295dc2c7006a37a26dec31b1b7a44fa95cd1430df94a8e2099296a53f0fec304529b83fe04540d652778dc63d3641b87990fda3d3293ac4990a1948be3cd913ea43f17ac90f52258426070a849d0930a19487e36786329a7f16842d28d3e8c7718ec41b521d8a16149c22b85cca417140c3574e8582ca15023fec4ef1d0a1ff428551e78fe61ef41de4d738b5a35ca0b5c50302d643b28f0cda90b42366a8ecc5ad211546ae07782cca31f0f0c93786e0a0df13b483751818cb232ea833c4ed20cd45f68bf85129d173a2c8a0926ca19b10d431050c18bca19a432b50bd8b4a084c8cd508188024482837c12b20cd41b6209860ca0cf1afc8c05061a5464582821d03314d93b0e76190dca067084c8fb502b882611da0fbc1f701b13fd620e84b49d131aec74448bf803222fa435c01910d53fce8498512928f00644a34fef8cb233b27edc10f02a53ede0fb82389f432e8c32c8ba69f271b0c334924b1e9f49dc37e4f4da2ae14327a4c65916ad3c5e07492b89e0f1b1c8be40b381be02ca241c0e909053b6e7d08f929cdb07d47364e51899239426ffc6bf1bfd1d5e04787569d830114972481588c22052714c6b5253d3896264921c9beb038c6fa4e2385e6482a710c1fd2449385e38286849c2b038c712482981da20a2413c155104d20960338824813b00ec04e43d589720f521e8c20307a137c61018fb49b930e9c8c74dbf81ea09ca3d4c04325e11e1636892748eb308146f8475385fe479a387c0630e1d01ee06e807a85870224374808d1c464474710808b1c2e4a2470a82c31c521a8c34d8eda8ea31ba48dc820100251a9601380cf058e0094066918523c201ac03487530ea20424037877f00521ba40688de90f0a1304760806d0eb20b9435287a90b8e147c0f88013243e36fc6e483b89e07198c8154ef582824a6a3e5c2030f953bbe30f87169dd302240458e8a9db7187c31e88a69d8b134c2988e728e3b1c748704e599cb209f275cc6ab0c713ac619b86910a153abe35683709cff46ac03a47179cb21c5a72ac4d70412170a29ec2410a79380602c81529bff13b42954df38d921afc3628db6937f1b6436b844e90b3117c80a48438dae17ac319476d96c6336c0958a2a8eaf01a40788e008e4303c472a471189f2))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc3f68ba12616301263ccc7919a22eec18e879aa91f16640a193b8a8f34a24a3c8634a91b1aac34e9430a8f319dc1634d758cf64cb269fcd751a7e363291fd23f28c600da9e8c67d09ae19e2732c22d1d3e39940f186e9026651e400952b98bde182a8e8c165023d37ce87480cd006d140636c8500975337cc5d45075a5661a0a5e4c32923a10fb695c926c839b016c0e6842307da16125cac5b123150b5681e8fa705aa41d2287c127170e4f443cc87ed1792143c2768b94a4872b2c55ec65b15791de69218778976b2ed43218b68a9170b3c1de5489882213ec28e4c438cc619746214a85a2aa20d487188370f32521c936916d150e16845425487956e196c5565485859e37da64bc6630cba325a905c6d52415510e57f8b1509de510aa41d2b30d013b6e76d90711f3a0b6481c5477812a51da9c2cf8f283a4e148ab50bf8d521a742f78d490a8205d485f5481a5be4e146f44b3d8dd22cf294ccc4d0cd2313a5decaa924962a5259ed43925312cce3d58799167a492c9368b32967b2cf49858bbca7971a7c9e5547f8c6e505c3e3547d831e4232943d28722a9440e0d391028e170bbc385529989fe4a629e1d417278551ee1ee8582a5970174304413f803e04fc9654df5808e37d2a3cc20121d151de1f58036a8eb167442454738202056a602cc0503662fd2a14d42918a151761fb848a97930cdc936831b17914cc66ba93310b4a3632631cb9f162a318ca2e8d9a8f371e6c19b4cb98dfe452465c54718d521612a03c0c1280d51be2778692a8db0c0433c544d89a61132613cc270c863072598d44d16612e1e5c38afe9f9b1b1c7e64edd8a463b72611cc230b42308285fc69d0d523a1485f546b86524a62a34c48909592b369ad8acca8cf2f3c2d08bd0a86f443c01b80cf286d42fe88790bf006d519695a8680a8c7163c28381a7280a51869e78584a80b163ca0e8581091a069c8875379a80a4de46a6478fa6661e3c7e6545f834a160292bc6bb24ae45525c3cc511ac22e1ca2ec2b72281516e371883521c61bf49d854598dae50e435754579b7234f46cf847b210d515601e8074a8a70fa4a224ba1971206cc5d0545189f25072a27c0c301820ed2a26cdb9056e31e2a25c45d08d23c72a24c6d92415511e30586ab068504e609c80369adf35bc26b8203034e170aa22c32b065a00daa1cc32f2871491e03680cf248d510e5968b2b15722a3c57f85e50d860c74349544182ca064aa1fc4ff283950f658f8b170b3e2c32a19c5bd09f250caa1dc42307d23522a1cc331006d50de33c8680a86b1aec87354338b7a163c2c281a50b8a135c3404d6f89ae0f740698678824f1aec093419780ca065a344c6890a15350626e85d29a7f16946b744d99a7e350210fc037043e50cc26c543186da50c41b8421f806e036410f81a303c150ce2de81a70b0949f600991c324fa0782717c0e91c5d50c610283b4a85f34ac23d8d8e97ab2f5c3348bd496bb2d745ad4991934e26442cf8986a85b068c099821f03b950ae06c81a303b94ea636c850306621aba8afc4f10b5a457a74fc5951d3d1fbe6368c630b421fba8b9c6d922e53a2e63c8e8b177545be0b4836aa0ff05041a54d49a1e215a265cc6c31825328e6688ccb191a328c65c907f22dd35066a085ad1a91329e9d48ca6909f421c2b6900c82db05b487647a58f4a213aa14c1b318c5509e08881130d5d50962cc9423831e079a978c22925e150860fd83b4a83f078c0c381e4a83b163c2bf5141a28249b2a0dcffb24c1329e6418cb1197a329c2d69419886a426a923c06b019a0ed41b551038a0e16025d4c6bd1b052cee59d8b87248e2ea2242d1031cde121488554178daa18d2a0ac28306e1504e1f4844ea7fb1b149fe5411a7821b7aa07c38b1019491635d884d24895036106859d2539502e17983b6a8131b149fc86faa80f03142e353258b3a4c9257ac4ef15e9501627784f11a8d500e3308a80a803197c57943df8e0e0c441ef44338be210ca9ffd397006d4ff687185ad0dfd4fee206851ca7f3399c29444ab8daa12aa9fbc0ed05994fd63f6937687b31c1c1ec4e878e8e3a1c42753f384c2099c01b53738cb24dca9e4c3931019497e36c93c8a48f1684923925f22914fc632e8cc29b632c9432e8db0a7df49cc27153ed8cc2196459653758d824dd29f5c3150d014fa68988834900b01dc40285aea6df4dbc6d95197a32e1bfa8a1d14922864cca9d4c5a12751452e26785be9acf01bc6b347ef8fde452a2e7c59f0b9d4be627692f8a7cf1a141508476a7cb38e422953e38542182a9f0c0c50b89439e87386e2a7bf0e346e45377909a4dda9eec4cf091d140628086ae900329f432e8b648fdf20043f781b2a6ef1b142d29376a7b7163c8b453d987321b9a9ebd2950c114f563618ceaa7a7166c8b453d1909a1bea9e7c4cf09194f361fe9120a79713fc9d253c9870a45ca993c6c1264d4f1e32e8a98a64f45fc0d95127a24e1b8a689cd130cc6196c57e4d139a2619745715321a64e4c829d5c1e103ca03cc05553a7804200d4211412982524eac32d865d15cd491e27792469a534e9c69453c584d6183a7fac59b014a3fd29c0c31b0d820d424abd3811ac122364ab80190cba22329e1c44b0c6d4f0635d86c10d7a30523ecc59902861f6416f81e4a77f050c28e53bda77a2e842cf8b96a77b) (ReplayFast.packedGroup 6 0x45e42cd847922c6520488e910b285a07940f38303061e0a8414f8e8502d60ed40ca820d0d721f641118b870ffa33da155cba105551f66a3e944b21111bae20c86088cf710749e2441f812a51dca1680d925e20c5460244118dae0a2c9d2433381e202aa119c5ed0822182210fc3a5046620320d2c60f0c1617b4211413f843e385c09f81a5252e10442f58257043e4e2c28a83330cea455c20f839728c6501401b8f392865107e0d283330cee199c94b813f0a36145410f91770822095c9c58dd90bd61664359948f27564bec0098df302361abc35c945b1a710cce10f8680834b087c0d287050cfe199c69c94352761069610f938b1bb21acc09f8599043e523c44686850dd6095c86d81a50c1e182428e86ab0d3a04ec72341a5843e04fc20894650d6616648bb948f0d0a1bac12b81a50a36079c106818d0a92509415782b1286e01b430394630fb21ae434086671a7216f437193b11082049c3de83bf194d095e20f93c4843f04fc2ad821f252e04fc28d851504ae3f8414f82930542098c12c831505be107c20885eb06260ccc9d286a10dae0ec4668867b039205f408f910f006e38841cb908b131625e233dc1dd237a064a199c549027d095e10f8fe105420a7c262829304c6096418a929705be04fc20f84110bd60c4c18185990d663a7c37c867b1aea505c31a93c328fe134c35c86d7221e514409d93ab03ce065410682230762515c69f908a84471b8c97a8b33106d087e3858333043e17bc1318283065e095a10fc313061e0ccc598813f0a360c4c18783331662087c18a82df027e107c20885991d162a1401580252272088ca1551398e0a0c5418980d5220e493c1068303276234e48aa88410f7a0f0c873cc9724852a168878a849d171acc93e8e9e9663183c3048293053e523210fc3330e160c3c09f8411083e3a2c542948f043e04ec4469439166200da745c41f08220c3c18980cb01a20354a1c83b51662104420f910f070a058c732c36b0526182c5dec6ab0d3a0dba10fc41f08221c2c18783150626523c2a48385089e491ca1c821f166317bc131828304ad087e2cc841f0a920b7c0f3948f08221acc01b90db031a518c262937f0df219ec10f4333827e156c09f859906664e4a542c6791d350cce09f8515062a0c3c359813f06262a14135826305420a7c262825919a2104430385490db61f6437a93d1089e050c05583b106061abca02833302360774845820d2762329c94393308fb3523c3ec803721b644e2542c313061e182c2f78291062a183c16f813f0606050c37681dd032a4ec469c915510821ef41de9155106e1eac64b8bbc8ddb063c0c682ac8a1f310ca4341a5a90602aa09fc13f0a1e1a1437a86f30d663e3c9cc93c50c1e18242f681a50d4645dc34e86ab070a491c3768133006e0244047941e8ddb0e1492386f50de64eac9dc8e4702c6068c1b8836f050e0ed20d2c2591c2e0692316d1cd0e49143e09f860f053e0a4c18783130c121a743559431027e4f1418a80ab0c1e0a7c150830f0c1217b412c9399252e3e3c0d287050a1e04cc88786790cf9143e11681dd0326153c8de41a599a22a14a319405034a443c01b80c70b8906962c7923e827f04fc38281a50d090aae5988e8a839b18b435741a5827e0c4c18a82df0dda143c1878595223e0fec1c292471cca108c01785ed25be182c15081a5039a0aaa0d2c22d03493996116801d00a2016c0d2c19303ba059c0d290e88ddb16543598e648a1f0c54187813f223e3e3c35986ed04b209ac303826305420a4c14f842306661ce4017802907d21abc35c859507f6439c36a86370cce19d411680d9249e081c2ce81930242143c9d850e78a9e1b6a376c31505be0c3c09f83fb0d66182c35186ab0d3a38c400e801b00b608b40ee81a505570aac9d841a58b2a069406c85b3249d0aae69c9155025320dc0948d12827f04fc2dc82ab290604fc2dc82ab1f1e1bb41358569070a108c014802f28761a043bb84d722de0a1c33c46ed8d0a1bac359860b0d561a747188051070a0ac2155c2ab027d16e67f085eb051652541358de085570c3c1898f8f055609ac149829f08460fa42b48d4922de12ae10483b485570c3c18986b30c161a8c355869d1c62014402d83850ad205a486f9421032504fe88f8f8f0d6604fc8bb83b105560964135826319a2108c199802f002612ac09f82ab0c0e3e3c35991770762004c88f826306661abc36d8259150a14cc9c242ab8d663f8430586a30d561a742f78e3100a20aac14882ff0d0104fe376911f1f1e1acc18a830f027e0964135860704c60a8414f8cd10846454419984c5005e20ec2dc84ab895615a22dcccd10db62a14a0e85850b72080c06c4a85a76234e48aa8a85106e310c3cc926d264104fe376831505be0c3c7c786b31fc2182c35186ab0d3a17bc718829100a2016c15690e7254219ec33c93d101aa507409f50e78cfa1bd4a1146ed8de61a1437686f31f1e0c3c873826b0c0e0a4c21183e92926525636b8638a927108c1f493d11a91439e18786ed0de63e3c7f0860b0bda4f44a4892b51a911bb637986850dda1bcc359949327624cec88f8423006a0ccc71886b921ce34e2a49c31505be0c3c2c7802104d601447f08291055a524433c80d5027f063c09f54918de619f2668c8bf12b6006498588ea980b01fc07e4ba18dc6)) (q (ReplayFast.packedGroup 6 0x4ccc4908c1b21ae4dd4174865105ae17f411f482b90561c6487088370fda0064743888112bd20ae38c9247105623c4651482b8e32438441a90e3106e1e6435f806d00d601a418d874712824ccc81d82590242064c1068c6325e9017e3fb88c500be04844c386bb1c7e242a02fc7f7118a20ac4c3892d22aa21043de80191296215c38c806f00da01ac034805f0aba25ac93b8125025a45ec2d585a9077e50d41de821505ce38149069207247201d47648e251da520ae3fb88c5130e45ec00c894b130e25dc2ae896b22aa49dc41b899d0f5621bc415858f04563192415c195105623b4925890a905703340358069004a0e040c9822b03551fde3fb8d6513051fde38c87f710560e540908cd123222722415c719197224ca3fbc0d1019a171438c8d6f00321fdc4b683948fef006406780cd00de01a44e4893310ba236c4ad86c50aba25c48d087f7072607b449d82151a7e23ec1a6914325a20edc1b982e5216220ac7984d3f80da01a469f8f051fa60d3401e8075024a48ea3fbc4ed0d8a01bc036806b00d214a4a048ed91fd23fc43fb84c90c3e03943f68e5b224135be38c806b00d2064c1068d65126635ba668ccd112e135be8cd89c89acb1c6465c83949a7f033c066806d076e417a415c4bb105533462ae895a997300644b6c56712d9329e24a848c994745ec47f44f5820213d42944c6386060a9a611c553124920c6264823d1061301603780691e86187c7aa49a7825644fa4d0c31d07392676095855d12d522062ae806b00d225d48b081210256064c1158880933713b429348e19d0e23824cac667024d26460ca924a92f7116c86149778e3226442d285a112ed25b64a585a512bd253e20a8608926727242d2898291e323b42d288fe919f1eac1cd489f8256144a38cc019129e1c642a9897a8e331c644cd8c23134201bc03689a68e33308c4d0893311e21c6444f88cf063600644a7896d1dee267244fc06d00d20e341568269132a198444f47199846268403680690c7e265438c88cf04d20e341564719926623c461189a10c86253c31f899512da147c35f831b0dc620dc41a87ed180a177c38c496d89da15744b64933870a31e4631806d00d20abc181851f113e24cc3308994926724cc98691e7180931e6036806b0d561a741b84c6380da01a418982ae984f0c7438c49a78c6e199ca1a89a69847159c9864c1b86420d42602c97b0c120fec20a912112d92f5612982c6890712ec2414bbb874e41fa5d0c3a3281d1d5e1048756972b03847604b878b122e525aec58f22052cee03191e8905f02244174b3380c63ffa418c61f1062085a598c1ed28e52b36232804100e92a163be872900e6001c05d481f8906117c888881f002a001472b42dd85ba09549cf497d8be2112a4bcc60927164a52406c12b1bbd1ff602d84228ff708c437047ef85ea48123ecc7fb0cf9088e2f58fc4834716848a4413f827e05ae1d38269288e182c355818b069104fe09f859b02d61c148bc86850cfa0c0c3338223034624944ad801912be1aec96742238e0a487433e9297261e12b20d1c13f0b3605ac935867b2716103c01b87050d0a0c5490e867d045a04cc2a7924f220e135c0d18161044619e47f085eb05264e923dac08f012a12ca1bac091012a1612155c36f052a0dd20f2d439289105ae09f859b02d610649c9416b911a04fc33d859b271605ac30486a90d461aac2f681e50f6a00dc8878091012a031c1ee899283cb05ac30485ed0d561aa49c5813f0cf6166c25a808f006e04cc15586090b3604542b485ed0d3a1aa43ec84ac82d704fc33d938b081e05ac35486ab03ca1ed4a3b8037012239da3dac59b0266440c0d3811f0b0a05940b084870b8907960b5813f081e19ec0f2802b018e032c95b87b48fb3447488585408f6b170c85f8568883f058c1b841e5827e05ac303840f1d3a04cc35586a903ca0aae08f81650ad1079609f816b0c0e103c74e85eb0d3a1aac35185df0d520fec8bc859b032a045420f81e5070a0dc41b7828725f507962b481e506061a04a328d6f0a81079615581e51836367c6b28db717761b2c18d946e83cb2b34a2181e507790aae9e086e3106e21043d587bd05560ef465142ab877a1ed442482ab024d1ed6a33924b1845107e08a813f081e44748858f9482d704fc2cd8ea502d507963db87b50f561fb4871942919720e7c15b91e082d704fc33d938b081e00dc305816b0dea079428381a71cee458c243921d083d07962b481e50dea04cc92d897d0d0a0a8414f944083cb37a42688e9a82d704fc33d938b081e00dc099859b02d6141c0d38e7722c607920b5c16b0ad1088e34f86a1023d05ae09f867b2716103c01b81330c1645e4359850302ca05ac11183852872437ca24811f249a4bea111c223006d0aae5ea924b184d088e15583b100260fec2cd84b104460594281813307f6166c10681c7023e1a840c687d91c360abc17f875325e2135c74247d9876209643408303052618d484787d926b231e49e092f48fb31f645c3944326b6318c8f381b28fb34f0437188410f7a0f0c5ea930b16b9088e1d880130a0604cc12c81e128824afc0ca82a10d5e1a0435c866704450aae2cd825907f60a7c3408667031e0ec400985030266078495f81950d5e1ae4111c2ab286a2e1c3f78c63244e2cea0b5c5030266096409f840f07f6) (ReplayFast.packedGroup 6 0x154c0b744258ad61dfc30883ff018e00bc015801d01221094213898b0f9e468c4a2854902dd262e1f384c10c22031c015843f0a3e05bc1ad926b13163c8a4a2c34d06ca14f476f856d1e0920961f384c1005e007423e87db240e10ec22a8427072e157c4c747dd8c220ffc04a808f005e00740488ec71d563b6476a856d098e07cc1f3882508fa1f6c3ee92070ebe10ec957845508b23aec76888fd8a36109a412c0951daa023c755849b1dad1dfe1ff877f25aa060441242f780ce038c17b48df8196031c2e1854d0b8d2096308809501223cb477188251d9e1e6c7984825812a3cb40478eb3005e007441285610ab2109c40a8f29095e12744a24825812a3cb40478eb3019600bc00980c7003a02441ee85c30b8a16341cb855108523cbc40a849b12891e6e0f881090a4620943e6911102b51dfe78c83851e32272c1ff88fd0d8e02540478085012602441c9893f1d663cb47718f0909820e3446f831b0efe09643cd92db22861e3c06f82e31db91dfe1c68cb91df11b4e14586390d560db21ffc6d31e86270c04a8f3f13621dfc9358c0512ce391c4ae83ff1e6d3d0e367839922b11b4e7c38ee707321b4a773c9c30cb226c2723c02f003a259c214847b072e263a602c02f003a49ac72384768eff272c4d8877f0196031c04a802f003a02444d28c0507ba170c2c6839712ce10a44b984031e6d30160488ee7012a3d0c60285a5131e26147a3c4ff0b0d1b4e8ac80cb019200b4369867905223c067a386191e013e1e4de83991e393c360498f0d012a3cfc7a386551386487c4dd4f7fa4e21a127bdc42b09613de62cb841925da3a8a0d5c0330a0a39dc0d5857e9e730c7c09183389de74a1403d46f18de21a12777c10103ea056a769c57b2201090e11e8243066d09f611e827c9d931b0491493328a7f14fc03c4ec18bc24d82745c0e915993a1624d8f168ff71b043fd4e7f8cb629c2575c30f050e0aba1ecc0ef15d50e2e1c583d89caf14c43e343f787ee15dc6f440ad80a602b20f2c1e5006d1fbe26b87ee9c9f16342bf4e478852155c212421b8b96086a184c3090e99390635f859f2251386e36293f90dfd0cce27686c50e8e16949fc404d809a0cca69fd12109da44ca668ce1b19a234fa716c10f02261602715c5990a3938961bc8e2a9c3706f469f4df3a10a186c8264dd589923bba6dbc0dd00e90bee17d82c69b3f0dfc14582a89aeb4b341df4d6f9aca41a4862861f219d35966b290630c2e41aa6b2c61b0c32431a6b1cd63037606dc7c54d639efe06f47fe49099ac63daa45dc909025622ea6b1cfcb03723efa69fcf87036e3dea668c1bb1ff132e64d888b304ba237a651c10902b5319608481a083c70e940f14c63899e15ec9584c059e8615b479f43099c9e0c225e4c3e7098210ea0d5c20303552bce04580891ef12bae17392348f8b1f1439b4a299452186c81f8603215128a681b860320b9289e5198a290b42289a574c4cd07e2114a00bc011002e0882571c2e3263d2a6632e867093930fac9e7499d9ac6156c6d5435580c601941aa498787260f62309c14906950df63098af1130e2b9435f837d14fe267456886450c862bac57692970bd63f8412c92531532104411985b8933b261c572861315e2158c57490e1106a438c3a38af28e3b1c74890449380ba124c137499584560e949e44447888e50e48b949878aa60df453f861315e22b443228aeb0c862bb457986bb1fc2096494b9253153215242dc47f189721392309c3990c25190633a86348c27184c2af8ae28c27184c2b28ae88c271c0437386d115ca13b41be8a7f0da62a6418d86cf15da1ae457985a50ace2b4496287f10c264ba21bec37d15e21c041be8af112ee2bac1c786e70d9e2bb4320856715a125de1c7826911260d0c37a89759c5a182a449c6ab0c150df61be8a9911262bb431f864315d62b4413485c10c160fec20a86ab12ea2b8a4b6c38d12d925d686e88370fda144c090838d068d224e1118aeb0c8a2b44579856315d23a1c2a98ae491231c1433e45f187460c4c5d0838b07b207ec340867707710df62f88af10da60df22f8c32906f217c44488aec8be3088c697437d86fa4562223c5f1088e18e2448c89111261af431f864315d62b441348343068e182c307938b0dee048494a8415021e2b8c490926915cd25b6134938b0b82182c1a383ef00b604d401b4933829e46d2490c6a90b0216141fc93ce9027204c37f490b8dd24f6a47fc4cf09150f5e35b8bc8875b08941d683d691f719844ed437786ee457239dcef322a9075e0eb8e40857f0f9c2608067011a07c43a1928d0e76485490d847d057e066405148f581de1392478c1fb238123860309194910300f408181b701ca0684316807490af13041f38438879f040c0f581a0878f0f3c1e386f8905707d46ea47118b161c423fbc0e700e917f689290e081a31afc71f405f8e321fdc02f88e100be1fdc06880cd0b8a1c6441585fd10ae062c0c7838511e2220447f48578e320e1447888ff11ea049c33388569103265400c806d00d601a42d2812711f63fa48108f0511023f4a47dc06f00d6187c602902f1fe23f74440c0e50e1e00f473f485d8e5201d22fec7f700be1c64870883521c61d1c2fe485780de01b431b45fd8fee017c87088350f4220dc3f687ab0f32006435f895f0aba25d42769161025a))) (q (q (ReplayFast.packedGroup 6 0x1e6c32c84248e7f053c39f479b914a19744d6478f85160aba39fc3a70b324ee2329c1412771170e1bd8ea68133026415f44258cc222ba1eed0dd226e435a1c7c8cd10ca230446c847b012a023c048873f071e40040de8f82871f025404780910e7e3f021c1c59708321ed215fc9651e060df215ecd752291026604a808f082612ba049c09913860af404982f70b1a0afa17bc6e90196031c04a809128f5024e4e189a51396032c063898f0b860afc2d0809501220bdc43f8093123e0664329901a812721fc04980912016066448f42f7812a023c92d4099819600bc04c85670aaa112a15ec099019600bc15e854d0ac2112a15ed26b05790afe32d8966857b259c32d89c281330af421283830192031c016829122f20ebc04c891f122a0e3c6f94099870645e42128099127e0afc49b4099884a0e0c1dd878f057e0e340648383084a00b4148809900e20ab41348ee6857f032406383af005a0a440658095012602441c783dd0e021b9c36883ff0b8e19e46b782bf217215b417b889c8f1f032406383bb075e109404c878f11520adc4dd4425870610941c792d48f1f023c0498f9d0076037404a809320f215e483b47858d421aac31944258706088c773438381320e0c21288b2893b00ec3258db710321cb2212c09912fe0e0e1cc934b070645e406480c701220edc80643dda022186c8034383a2f201c41cc83832696250c06480c7076a032c0ba83dd0da20ffc2e3892f23b224c21c1c0c9018e45e41cc83b500e2032c1c18425269605d41ee86d107fe171c46491d911991096038934b0192031c8bc8399076a032c04a802d02ea0f7436786d107fe0a4433c85c7055e0ab41818259084a359496d90b90ada23ba212d2db11ed0f7606380bd011e00ac00e80910dce15942af86f30dea507c11c8ebc87070e648bc80c9018e0ed49a5892300c202540478085012605d484390851fd641cc7d1846109820f9c0f8810901ba00ec96b82b911c10d6e230901485ef243415b898c857f0afc30c8617208d0afe83d861b2091026604c82bda696262204cc2f701320af415f82a11fc10afe24e8fe1053e3c6215ec49d05ee026415e80cb019219e41ee835b1e190af615082a50626182c34e91590192031c1d7802d052237cc4de40e19ea6242204cc49d05ee02540478085012602441c1842510b6270c0ba891f1e563b8c7848eb31e5a3c4c76782bb056e0af407084c107ce07c408482bf00ee471423d875f01320682212c2f70196032421286790eff1c0433f43dd8192032c33c802d05220f7478044258e0210921adc35b13760f7630d83dc884b17ac3678639275e3f821c1c989070610943bf878512ee1e6c44282590f1e489a3cdc08f01263b6a3c7c6c7012a0964151829722861e3c84290871be61e6a3c2c08f012623e415b8f9d20e20b6481c82a320e51dfe380877f07fe4f623bfc0950122237c44e8399109e422a212c901116e271c0478093056e435c7ce90710f5a0b648979039266609a447243838e02032401683990dce1b3c1488df312290bde17b8383084a3b9a24ec0c9018e45e41d744298d423ae2212c70101960324063808f005e007401680910732020c373818d0d9e06242af81dd07720a4433c84270cfe0a842128a291efa21d2212c08f012207747c4887287ff0254048869f0f0a16242c242f785ee0e0e1c1934b0cc222ca1c1d34b13610bde17b83ff07060f72201c0c9019619e21eec0c9005a0a4406383b91df90e0e30d89ab0c3619644dd435b8192032c049867906b63c2432a8f3486b7025479642f78192031c3bf82f70dae0ee217bc3830fba0d6c0aa877f07fe032406383dd0d5215041dc934b0c2202540478085012602444e5898f1386261429285231e963adc7758f1109820f9c32a847b03e23d544b3862724d63c144d282e905ee0dca1eec6390efe0324063842887071dfc06480c7012a02441c1849d0b0d0e0e3bf8825084a0e5c37480cb018e025404883dd0b1a0324063809307720ed41c189b112e6259c4e1891f1166100c15b8f0a904b03240638095012216242c2849d8d3e1aa431c842985160ee2212c3970196031c04a802f003a024421384291cee163427f8583180a17121adc61107fe032c0638095011e00bc00e835b084a3aac76a87dd0ad60e5c41285c5093a3b446028426893b0f9c2608459093a4b8421d4825872e15ac04a8ed507ce13040478eab005e0074048851f09fe10fc73b87c90852380c7d88ed08fbb0ffc06580c7005e00742e185c711be150c2a58427102a2572212c77f0a6a109229ec1b90431109606580c7012a00ac048816f0b8a171c1b2858928e252521adc77f012a024c048835b1dc23c3c7658f110ada14f21adc7dd0efe14f40638095005610947a5835b02de15544e585a10a9e26921adc09506b63c7a212c77f0a7a0ffc063802b084a11ec412816f0dae0d6c8ac89c2904b209429ec0c9018e0ee404a80910dae0d6c1b294950d52161c8ac898e884b0ffc1f384c10efe1844063802b084a251423e87db240e48f421f843b0a3e11640b7834d06ca14f477f494587ce130430880c700560244412816f128a1e043e8843b08b23b942b68f3a904b0f9c26086110192031c048851f087e1f3c8d18945077110961ff83e709821dfc30880c700560244412842508aa10ec3e791a3128a) (ReplayFast.packedGroup 6 0x13347b6808d167500367b780330eaa112c4dd894500661d5422686110896140c28f88df1eae0d9407f8dd31ba207d425e9237011200347ac8f5f0236110a3aac77b22221ca42398ea90eaa3d7c3ad8f6308de20747b443f791be00c425f84bd1eea3dc43a983310caa0fdc08f475b805635d43ad475588e63aa43bd91110e521d548d1845506ca1fdc3c08f6301621fba3c0c45506ca1e0403a47f78fee1e0600382788ef7115446f8f571ece26ac05780b703ea3dc447b8f5f0a623dbc1b280331aea114c308827f0ef61e0247bc2fd11ed26ae46f8f5701fe05623f7c7ef131b0bcc7b347ef91be3d5c1b280ff004a00ac6ba80d90fde036c07d8f6f1d523d6c0f681591676444400187291cee01d247bc02b004a35d406c88df1eae00cc6e98dd103ea07b40f88f711eb63d6429d811b088614c4229482b85323d7a40ece691ee51d66073861f1dda23da318c9591baa3aa2314cde9091a16342c04627928a3dba221c6290c621aba1b2c44306ca3dd41738cd082bf20740af436588860b8407f80310c4e135426b84d11ede3dac7b88f6d0eb20a441a6898d06ca3d5c291882b103b444c42b43658062110c170875906ca0a423acc6270c2213447b684d71ee213547b5844305c203fc6ba8f6707721d641a68e6d1ead189e1708025005600c46ba80d9058e3d8417183151ec5073631381cc8ce7147c7398f6a88873d7c1748f6105c200c416342ef9bb625ba127c1ef1355088630c82ed01761e043f4881d0ce504662f98667006a00c46ba8dd31ba208847ab816f0232112436a8443049e4f0a110c61104420a147af42219d56251411d802d1aea0bb4110808b011a3d847b682ef048e13347ae87ef1d5202ec8e787230e99088617684bf128a08ec1104eab805a009c0fa81ed1ee23d6c7b384d31c4509ee045827a96672ccc21c4d759bae35d47b78e7788d23dca6bacd751baf06447544d759bae3d6c7b789451aea3dc472cce5d1ca31cb4723c7e91051381e3f484e2928b03a407689449bdf115c7084dd783f63d9a6e2d2911ec135d61048f6681cf03ac0738945928a3d6a6b7c5910a3935b6291843c9acb272c7544cd19ec60a6614c8f648faf0884140c185000e4b9a0bdc06f012603648ee82fd05e63d847af8f630116090414080e7258605ec2348f6e8ce70bb425b84d3099a19cc7b88f6f1eda11a407487d70b5613a265cc62f194f13542294c05840a05ba578c4610c36396254cc15903da063c7ad41f981f607e223fc4b907ca11fa514c29b1ec61e347b949cb853a3d92324d3670c9126f622a8467089a0fa47b448f98a623882140c0930c3618647b58d6d1ee90036006800f05010c2e07782e105fa0be47af8f6111f23d747ef9119061526ee2988f7086cb0d947b349b185c60c2a4d6d1a900e91dee3f4877b0b89262e7b2888ba4ca3d9a184c2e3059e222c184497f8a3e148c4bf417983ea07bc7ab8f5b02f2262c754435985fa374c6e8803102360d6435794490daa0a421acc03105fa189c1ac8290935712f46eb49a99eca0a547ae48f791ee3d723f7c06901f203623cac0b1016e12ec25c84bd097e3dac7b68f711eea025457487ef0f2a3d8a4d2c83b23a90d7e7b2835f1ead263622e8f72931725647b180ef007e01d439191c911ca3dd426b84d11ee23db442b8523131305f47ab4985807e25ca4bfc16f1ead25ce074807492df03bc274495988be25160c68ea886170b3c185478b85d60b043c5867092874f947b5493f899e0fda1acc3591ec924de045901692633d84497d1b31eb123e649188f8832306447b2492381de0bb422f8dd4923f12ec7b746558af644720bdc6191fbe1e0440e891f0caa05ec7b6491f9c0e245625f8f6e921b1864484808b233e3d82484c2e5044208ec1208901858a3d8247ccea911ef0a8c7b2417b8c3202dc0f48f6f0f1a3dac03784cd07e244747b3817b23ba3d847ef87810fd2329c47a417b9ede1e347b584cd00de0c0c13888f71eb207ac0f88f5b1eae03dc0bd82ae91ef15ec7b881f503de3d5c7ad81152422030c04992f091df3dbc30882e51042024c03883031bde12ec25f84bd1ed63dd47b8806f0f2a03f43bb8f669043000c00789a88f2b18440fe84d300de18bc7af8f7305ca024c33b80d91ede03dc75484690fae3db43ca8e568faf023425c8dee8f2b110c2698e20878f3d9c0f48dd31ba20f1c1da478d85ce03bc3c6830b0c2e12ec3ca882115311e5617380ef0f1a0c2c30b845d10221984323478d8c2e117417380ef09761e443c68795240e1f5c3f491c7087a19cc47a84e907c20f9c2d284951eda4f3c7b848e59ec60b9c077845f1baa3d7c47282951ec923967b18f7308be0b9c25d80ef1eba00fc03a87230e5a1f5c3f48e510cb623d246fc1811ec923363309400919333447dc48c1878a0ac2454c65f15e12296a1c90de913b2ba42a9842a9133163ca2f488f8b3612b2442c0e91b8a1fc243ac0eb0f0d219606e8fba90c3014c0a9485b80b6054a3f8c4970fe1213e93984e4904b0fac21348199c0a2ccc3eec01508711eb63318ae08f371b149ea442589da4fd428542bf88be115c79e40998aca15542de4093884a024c36e8099027e0afc1c1879b0c8649247f0825904d222143d68861262e22623d6d2550cba4c5c4b7479b911e19744ac44f789ee4e1a04cc099084b)) (q (ReplayFast.packedGroup 6 0xa4c7ae800f0615046625b800909a6133422284411ede3dc47b6830d0072443c1468118861b064475482f11aea3dbc23489451ba637444b988850e561cb47b488170fd2191c41484e50bee3d6c24a84210a2a110c7b383cd06c20eba11ec23d10550c2e0c88ea908c200fc25b80091aea15e403a8f6d0e46133c8e48f71087a35b41af897e847b0bf47ba81911d5235d4176822118ba3d843138fdf239e1c8c11e8f6b09920c2a11ec1911d5226f40c88ea900ea01047b483e908de1132110c2ed03223aa425b862706163dac11082411ec24a4411e8f5c8617118438b42fd812606447548d7505ea3dbc06c894509aa13447b58f6d03361f3c8d18579007e3d741498f5f1fbe3712179c2e724190b2625d84571b1509ee0f781f513123d6a0bcc3031eea135c7b88067128a12dc122824d1eba3d84171817904f50a067b180e709aa13347ba8f6d050209141268f5d23e23d82140c4cd1eda134c7b884d51eea039c0048291042e35940abc46902ad085e0fa835e82af018404682e7096e46ac47091f900720fa4887411d9d8a39dc2988f6915d201044428f6c815f039c4778f72801f03947ad800d831e3d92004c033001a3dac0078f59001212dc26384c1023a3dc2004cf6f042e0a04313815711be3d5c1b280ff00123d6c0f68e048013189c0068f6b031a25647548009002f1f443968e5c801300347b5895900123dd40578f71031a3aa446f8f5706ca018c0ab82170c4e0a046f384d7001e3d64019885708723db41f1857b09163da425283c680133dbc0068f6b00123d7c30f862702ae237c7ab8365002e07b47ad818d0c61085e0048f5f001a3dac10b8f750c3e3d9c1798f6306163dba0abc627001a3dac46f8f570a3e00247af80af1ee2003c7ac80ff05fa07b40ab8f5b031a176414e8ea905123dd47b6861f07ce3dbc16487cd22222a647b242fd80123d7c7b3800d1ed608dc0048f5f06ca00c449b8900846f186c7b940b1899e02c208ecf6d016315ec6f440098012009617e8f66801302bc7b8800f1eb2047408d88df1eae0d9407f8025005600c46ba8dd31ba2189c00480b11eea073414084d7052203641a6923703da3d6c7b383590b8a08dc1da40b19ede02c4754800d1ed60a6447240099ede189c0078f59023a046c46f8f5706ca03fc0188dd31ba20024754818d1eb607b40588f75039a0a04148834d167502c60068a291ed500260068f6b11be3d5c28f8f6f015e3dc4313836501fe00c4058800903da3d6c7b3829d1eea23c4472429d89ae3882144c4cf1da502c60068f6b08be02bc7b8800f1eb200cc6ba808d00063db403a84cf0af6122c39685bf092a1fa42e484e28013018c59d8743255a0d343e880090522184416440af81623d7c05780e719a102be0078f591ece0a241a68e831ec2022c057428981623d7c46f8f5703ea00347b5852306ca03fc313923701164a247b040b18c4e02c2140c03101160b1c7b040b191be3d5c0fa800d1ed6148c1b28031002e187c7ba80af01160bec7b040af91be3d5c1b281f5001a3dac29180ff1c09005e7408017087d003e00788df1eae07c4044800d1ed60d9407f86271ede12ec7b28b3b069a222a007c0b11ece0d3400780ae81633d8c07380b1001a247c7b5400f801e3dd410bc3011ecd003e313800d1ed613240078f5f11be3d5c0f8808900c60d9492891a305123d8c3ac821705023aa2144c8df1eae003c7af8f65001a3dac26481f106ca022403192512346187c14f92bd1eb9003e3138195001e0a2446f8f5703e202240068f6b06ca0c347ba8f65053a3dcc75486170f050c3604488df1eae07c41b28063032a003c1448077222203fc01882ff05220d340ac4289801a3dac46f8025005600c46ba84b70992131c7ba8f7105fe0a4406c8331023e141c2819406801f003c7b940b191be3d5c04481f101fe0d9459d400f801a3dac48f86270c22237c7ab81f1011200347b583651eca0a743c18ea8801b3d9c3aa800f1ebe0a24006834d015f35d41dc400f87ee3aa43aa8611001a0d3446f8f570066003c7b38f65015e07d40f681f11ee23d6c7ac84d3079646cc7b08fdf239e1c8c72e84551bc5003e0068f6706ca1d5430880b10eb60d346ba8f65001e38647b1400f86ca039c05887550c2224dc7b0800d1ece0d34484800f01120eec497400f81ce2424186800f1f1a1e423adc2f305f23d8c7b080e7126d0fde7b383f70eaa02c446f8f57031a3d6c0f68f6f128a18446e98dd11eca0a941518f631eba3dcc776890d01123dd47ac862b0c4a44ea1fbc9cb1ebd02c66eb83f7016202dc25b87550c22237c7ab836501fe00cc72e84550896147c0ad9111150a3d7c31789151ee90fde03880b7096e00341a688df1eae03fc012872323be473c0ad851f1ede12e43ca8f6d07ee3d7c3ad8f671eca499407e475b8eaa18440128d751fbe3d9c8ee8f608eab1d547b74079a2221ca403c475580661d5422989bb128a00cc3aa844d11be3d5c0fa84bd0eb611cc754475b80661d54226845508a6147c46f8f5706ca03fc0ad8e052222000c42e475591be3d5c1b280ff096e134c2668f711eda3dbc0fa808d128a38147b7894511be3d5c03184b709a63dc40fa8365099a3db404681850e4600cc28f844f08de11cc7b48acd1d51003600684d31ee2237c7ab84b703ea3dbc4a280ff06ca) (q (ReplayFast.packedGroup 6 0xd49d38e9d084d0d7e02d8e0c86bb1a243714359896a16346f484ae86af131c291843e861b130c8f54221844212ec93c430b817a031c11c411382264bda184c32907ae4ffa17ec65f0cb636ca179c10f03590a7602980a885330a642cb829d0abe34f214ec65b05390b9671c844e853b0a642af8db885330a642c58d9d0b2e34ec2c88dab0a2e15742a48d0f1b0a137472086450c8636cc94b8db485330a642c585170a32165c2c882e5285e196c692855d0a92335c2de8d1f0d7e167c278829d1c821b7c41b8835107e1ffc898880f2502149c2e781b708ae3f6214ec645053a34ca172c59705ca196c2ae8cd685cb162c28b85970b22196c6928d2b0cb234cc94b829d27121b7c41b87ff21aa152468f429d8c8618242f58d368533165c520865b14e50a26283850521dd0a0602380df03721cd40d0427f871a2eea13ec3f9092109ee38290ea84f31c148c6424d92f24e2c74a92952789091620d81de846f0ca41bd8145068d08be194837b1d41085e1458636833b0ca41bd9172833712d425883eb1bd1065e04a806d05fe4c8a0c8c095099e480a0bdcd6b0b4a36220bcc203229505be34f86ad06dd057e174893682bb04ac3ce851282af49341da411d874e26e208cc83521c616b48b640e78cb231aa05dd155108250d43de8667266e0ef205bc599277d02d61fd873a807f4a8c09f401784121712007c3012411003607582f2801303b4713400787460dda002c0051ebe0a640c8800d001100167b280051ece0b947b19265000a3dcc46f8f5703223aa400780db000e3d743a68723239e477c7b380b9016a03146e98dd1069a0d741ab815d04fa2bc428f86111285001e00282e5053e3d8a002c00f017e001448f8f6b000e47cc3ca84bd1375001e0c88007001303f400740079316001405b88df1eae003c06d81911d520d3400391ad1ebd001e7b7891f1ed6064475484bd097e3dc47ba862f0239001646f8f57000a05e400280bb0e561e4c39191c911be3d5c0fa8f711ece001c7af815f02323d8c01f836106ce039c7b580091eba055c00780db1361002600791f3017e02f40c88ea90012374c6e880171ed211941f184390a3e239414e8f7481cf003c8f988df1eae07d47b881f11eb206447548dd31ba2047429d8442807f003c00288df1eae07c47ac8f67000e3d7c0af81191ec6036c06181911d5200246ba803f1ec20c244d4403fa42208bc8d940059ece001c7af815f02323d8c46f8f57001e036c0c88ea900c2476c01c8005008200fc59d8f691eba0d34073415f8116055e7b0824d0589001e00780db02ae3d8c0af83bb0e4e003c06d81911d5201cc05d8003000d057e7b3800f018635d41da40bb801e237c7ab81ed1eb647cc0fa8f7101b606447548acd1cba3da44ac8ec51ed5001e0ab8f6311be3d5c00780db018a06447548061030a48348ed81970e4648f4003851f1cba02ec22a84350c2211447b541579ece237c7ab800f01b6064475480fb1eb607b48d68f65069a0f2408c808b011224c208cc8df1eae003c07d8f5b03da3dbc06d80c503223aa4030818523b61c8c00280411cba38147b4845f0ce5039e122800f018602fc05e81911d5200241488611006e51dc1f48f6d1ed606747b940af8bb20a2200bc2451349003e0ab8f6b02be003c269827b1ee1003e0ab8f6b03223aa40af800f1eae3d9c0578d7503e23d64048806f03ea3dc43bb8f7502f63dca007c19b1ede055c7b5800f002e3d7c17281911d5200246ba816f069a039c39191cf04f209fc003861115d2372c7b681191ed1039e0cd8f6f02ae3dac0c88ea9001e039c7458e5d1ed211541f4844a8337057c0ab8f6b03363d5c0fa89ba8337055c29c8f6a82bf3dbc05781571ed6003c00b8f5f05ca064475480e702be3da4020846511c220840468611113a3db20afc2171ec202bc0ab8f6b00de003c00b8f5f05ca064475480e700c235d41f4815f241a02347b684cd0335057e10b8f6102ae3dac0378d7502be066e8ee8f6682bf066c0ab8f6b099a3db40468237089e18440af423782ae3dac06b82171ec2374c6e8852f0a6e2f5210bcf6f015e055c7b5800f002e3d7c17281911d52039c0308d75011624dc906861124723a2c7b483e903364ad42268f7501ae0f641dd8dc71ecd066e0c88ea91ede48e47458f6902ae11bc7b5417983da3d6a0afc0af001e005c7af82e503223aa407380610fad02be0578f71097a3dba057c1571ed63b142988f691ede064475480b702ae3dac00780171ebe12e42328f6d015e2ba20abcf6f001e005c7af82e503223aa4073845f097608dc38b40258aea06b200bc0251ede01b4007830303223aa46ba8f73012611a406c801705023dac3c68f7502f2135c26882911ee23db41a6821706be148c0af8857000a1f443968220802f06447548f73001e039c0048d75002e3dac31784d3099a11247ba8f711eda0a2c142816f05fa055a00bc61103223aa4234800f01ce1e347ba84d11eda005c0cd42fd83ea3d5a11ec0410231003e0078f628443117c4b9400f801e3dca08cc4651109003e415800f012635d430c861b1eea3dac17a8d66801f262c08c81911d5201bc7b5846100da3d7c007834d04423d7414f8f64844309f401f89ac82330bf47ba80931aea04647af8221131a036208cc23d05fa3dd404981911d5235d448781191ed6) (ReplayFast.packedGroup 6 0x249403780691276155c23b80b512510e5638c85a5072a3a1c49d48ed8d7e1b0447642bf857e3d444bd90c890b3340432e8ad885f30be435342bf90b20afc7a249458cc22aaa4a1cc3f0cc62aca49bc4190b2e4bba03dc49b00f524c649881bb03723f3a498c005036e3e42497ca57149616b453348f99c6a1c820fbc09103ed227e9de88f9173120667d381bd20510cee44f812b0675004640c80111665247e2bb84cf28b9245606383b48f1b1afc3c6490f8972126c27192730141140686d851c83cb14040f2490d8dd21abc282c5070a0a00da484c1fb047118b625f84e8875b380442d860c80e70eb431680729203134424648fd8a0e047a47ccbab0b5a2e3247bd3911b4923d62d0859f19e123c67fd86de91df437487292f291cb12fc8d547959c9a1e54066858d03565112039c03d01ca01ca29fc45b0a7d238604582e3241914fe70880410a7d237e3a68e0910ad236638285930d0a12c407a827291af1ab427d84fd27e6047246ac203099e46140198dea91a71a84355863484e712c413984ac915322a46988663164922a633088a891834fb46d848a589e2167c962489d86620c5a445ce7f147d22160958e4483371bdc0cd4881840646e23baca590cb2297212fc77504bd21762ef860c86ef16841bb48519f1221fa415cc810c8a32ca410c659035d15c60cc84ef0ae2492a1bbc19906ed207606494391039207e88f885a903b1b648e988a4902f28cc3228a6c8583193c16047f79d1226823f7cba313e2084c5ab47d7998a196466747cfa30232fa3e6c1af142204ac627423f85c608fa24cc1b7077d0cee24c833a8403080472647c59ab24c7453646a78d421a6435386ad17a9045e08b8c048f3b1aac35086a70d5a094ca3c4795823606c23c9c4f10b5a149a3c8c6bf09e2167c36f93e90a4d1e3636086bb17f91e0e2d0917a8f031e0469284dd1b1d1e062d284dd1a2d1dee09b8147006d037e0f580de8533166414c475b83d622023acc6c526c90afe22e82be89ef1ad427b41ab891206aa3aac4bf11e9191e01886468c631aa4318474d8982486223fc49708fd1d16234898485cb1a5c1724735897637ba395c4d311f11c9e2cb93fa879f00ec6db43ad836e0f3a1c0c381075916e636e85b88e2f162c7494689810e2bca0ffc1ff233919ce35f93628c8f007ca3146318a0a4f2a317c58d28d1189e35b946a8b731aec5d4432f865e4e5a2d1c3e907e614722bacce519f21694679453d8f8e12c21abc8c1055d05e62bd817881bf037c29e42c58a92458a13bc1f11945019603282c506ae09dc8ed42c58fa21cb403941cf848e0b12012c203021e073c012453b8d3e3aba294d2d921310b9634e86ab0d460b920d7d17916b614a45db8bb9035e09d61df926f22a906be2948bb7177209d42dc8849177214a45db82750b72498441b87ab0a7606bc5d38575175e45e45ad821313e6083c10a88d30b5216845ce84ff0b1e16043308b47032a0e741cf83b3064a0bac22042759772168c2948bb722f206bc5d38b930b4a09d22dcc575175e14a45db86450aa62d922d1c5a30aba2d922d1c1af174e45e45ad821313e614a42dc4575a2f22d6c0d78ba7042627cc2948575170a157409f45758aea2e4c8bc8b5b035e2e9c10989f30a522edc46a88d90a1209d42ce859f173a2d741268575035e14a42d1456f8ade11e44474575835e2e9c8bc8b5b042627cc29485748b23058c0c943738b4a0dca2bcc4190466182435485ef1c563a5c98245298aaa2e4c2c88bb885f7091c17d42c98d9e3f8414a92c684eb2e145c984ed0d7e06bc5d388d311ae2d6c371938f106e20d441f82130fda1e84898880f22c24484294852709ea173402583e3025e1d148e491df0e120b24387827506460d4229dc59d035e14ec5d38bb90b2215e22dcc455027e4d0a2c8c1af174e1c042b3934116ca2ce42af87f9170915e67438bb68a772e4c2aa853b176d0af610982bc8a7714ec5ad8b93151a19845d786dd035e2e9c5dc916d10a2203c8a989f30aeb154c09f453b97262ee43838555176e4cec09345378d8a0ef496686fe8a2b08048dc4445a49606dc8fb41af888a2ddc2b18565176e06bc09f9370888b15945db8bb9088a136c106856316ca1b7429b81af16b604fc5d78645046308c493041af8a2a06bc5bb45178b724a5a28ac5170a76158c5b293cd0a2914ee5dc87050fda491229bc4450a6e2ddc11a84da8a6f1254990451985fe0aba13cc6b504f106be22284db046a2a340d783a904f61acc98d41af93e61ba40d78b4703322e7228bc55b170914562a78b9289b71c142c985dc888b1c1433e8445176e167433381271771114620c9296888b15342ce8705172615642b08b8516ca111433e8bb90cce11443f5908122422ebc252c3fb252d114636291a4888b1c1499784d70fb1110e32c939a8883022c6ee443f80b623f2154c27106060aa21fcc65915b90fde190882c87bf163447443d9897613921e5c047080a1f1404f43a59ff645520f1c4d706020f2c10481e307b20e941fb8091245a0f7a1fbc3d900de01b4104830109ae0ee41c08c79292a51b21ecc30109550f5e25d881e879b07b410c41e383c60ed21e5c58f0b2a39521e4c6ab06620cbc9eb43c789b616a49bd437b8826183a1bbd16d06df21343d587ff22e90d9e037945286cb38e422543618062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32041e08b8718fd235e8aa88410f7a45eca1a84cb145632148fb83bd0c9e0b4c1088440875f30cc1d78c1c873b30e46828ce30782153c67841e197ce2f844fd8bcb22f609d42ce820d0426197c0f08bde828326540a041e189b62f620a0c8d70282078446d88eb073a320c8aa8f07106a16844178c8091db15d42d085ad19cd23ae2ad814091b7235c0a081e11866236c6188e870a9230ba46dcc1d22f616741d7d1f7041a136c1d741e198723414646859921ba47dc41b820d0f56492c0a1819503c20e9c570935516d1050646b86c111b623ac0a0839d19063c1c3718e870b3a168441b8c7f19021eac2c7899123150fe62c7918a828323ac46b88db02820e7463e822d0d823c1c371859d106e136c3f6854f07f10e760da82cb8642437478388ef04ea3f1c41b884109961eac3de90d7073a0ef417182ca828332140a08b6321ba4c2c41b88410f561ef400d8ad8828316541d3822d028207840ca8e89249523ae4a28c3291b734143308ae091af2f8432c8be2905f438c91891490b3a492c0ca8710859703ac417415f86421aec47790dd23ee20dc41a88411e0e07bc3d587a10f7a132c86b8351077a03ac0af425384a60b2a067c0cf1a05140606190f881a303445b14019803214020fbc01903ed231600c890c8a0b006428241e580320792461c01911ad1dee00c877a903b006440e4579803215e21e9c01907a50f2600c83c8851300641444191803206421b0c01906c1044e00c8112900700644014433803210ca223c019088d0c2600c8308801f006400748bf80325162446c0191d2921ee00c896c849b0064126486f80324bc2436c01928ed21ae00c8b3c90ab0064a22480b803250e23bbc01927e51db600c8e9c8e33006494a46a580324812313c0191c4517f600c8e788bf300643bb431180320c422e7c019220d158600c90ee81b3006406c4037803200da2abc01921b510fe27686c90bc21a4a1fccc7b262631fa1e0c6bf09da0c841e085f90bfe1a4a1e0c6bf09da1b7c41b87ed07ee17ec89043af8cbe30aa1cacadf02731974686412f90b2047633083f881a31db493b40cf8cb23432066cbe726aa2b8205fc04101ca4b5a05ac019029604e2037c3e3080900668bc801880db13b41fb406b829e04743568e2a80d313b434940658b1643d2014c1090051017e25d8438805315ac0d0401ba916435a00cc88d0ac61c6400c838d0b92017a00cc01b016a0194014871900de00644b586bf21c220fc407806910da084c036915280d325ac35f806b00d202fc0c981210282230c71f8906817f25ac87088410f7a08341df40198aa60062037c55d0031019600d8019072a15744b8401b8032158c05a83950036019446d8019019e0334037806b00d21c6405f8ef50282064c1068553075e260c7f59085077e148c8a740bf872a1c6405a801b003201ac03490fb10f6154c0c983bf13060484830401b80361c64014c5630031006e05a8065003201ac034801b041a084c2a9819300520484833401b803617240328019016a154c05f8ef525921ae4036938e817f3a3c462401b816a006400d855311da3a32036c0b500de01b4035806921f63f94813901d1de2410497a401b803602d40328019041a084c2a9802980d601a4462886f0282064a00dc06b00d2438427688370fda1434090870309da438441b87ed0a1a44840258121107e203c28f85c900ca033405f806b00d200a42e9801b1d161c948d38193047206d470a812f0202040c7bb81c71fc5019600c83350ac6017e2a9805e805323b49c7402783de086200dc06f00d601a476685231e3900661ca80b50036009c2ab80d10292155c090895b00322154037806d00d601a44a383c10e32202c0a0886b0426454c7f29027203a3bc401485d3098e07d41f1804111d603a403243c1928e256c2ab81210032153c833894a81a3009c2ab8121072a256c45f80d124ee251a068c0b5117e009c1ca895b01a21c642ab801900de01ac0a1854910d6252c10985fd1fca148c81340d18aae048400c8543129603444824027872a256c01380b4876f053c1d38e2b0d5a0d12013c20d0032009c014cc79003201bc03683bf0f7220e4a4a86e30d7a2552013d1f711d5006e05a83950036009c035806d0a7600a44a3820d016a00641db90fb0a9e0efc97c894a876f0834037822d0e3235242ce914c805302d41ca801b004e08344ad80190a923a3c4a5402792b6155c01389470ab6146c0a18719204a084c43540278242009c93b88be804f31e4035806d0a760064352862712961cec4af401b803210fc4a8839512b623ac36080cd017e00a400d80270dc620fc4078561041a061c1db855b0a921c6411c894b0b9e16644a684f90a3a10642fe859d28090ede2b0820d072a256c00c88eb0d821b8c41b87ed128e0edc890894a876f0e544ad801911d61b0405a86e310821ef441f880f019e033403680690a9e1c641db895f286a174c8168f19209a248c1e04561872a256c00c88eb0d821b8c41b87990aae048489f88bf0ac205244a345618aae04841ca895b003223ac360917c8aaf01ac0348192887f0064475839512b602d40358069005217dc2ab843f0e0647da2abc0cf019a0edc8414395a5a6159c06780cd076e01bc03680190e02423437386cf1be6255205ac941016a308c49640b5872a02d42b08924816b) (ReplayFast.packedGroup 6 0x45e41bb83af01a236bc6bc852721c220d487186968a4f2c8419985268d2f1aec38288910d0a199c18186fb281a4bd21d7ccc10c8632121bbc1670c7e191466e835d0f2633aa1aec54f01a10cce382889126d62362165cb210cba36b20aad12d275104963308659165103461ae81250596190c0688cfa824b0d7409282cb0c863414068c55d01a1049609280d10596190c1ae81551dea0ddc2ae8b6282ab04940aa80d105961af4321835d066616942ae86d314550dde0b6855d18650cce2ae8ce882ab1524068412581a20b2c321835d22f2157464240d186ba034458c865d1b4503461ae936f069a0d7416580d106ee049435e81551702350c77a85a50da6290a0aac38505961af4321835d06663bd45b18b8f010616942768e1b232205548cb4333870a0b2c321835d075e020c3209191066646840aac12102aa1c0a320cb070cba35ea1fcc6631a350ebe51590bd19d104b655a865d18e1049635e83f918e626d44d98d591afa0c7493b84ed21c204b40928837106a20b489883ae87f305b46258c570b4a13b432082e886ef03441ae917907150346165864306ba03442a98cfa82db455442087bd106e1eac1d28275077a37dca1a82150c9e1e1a068c2cb0c860d748bc81670aa6341461980d116c63bd4117819d14560a1c1bb92fb076a12ac67a8f47085605b2068ccdb066a1fdc3c1917b01a206541fc8cf485970d740b38c6f06ba059c6d782cb02ce368474385491af10b2e1ae816722f233046d78da10d7635541658bad1dea2c84534821306ee465c8d08d910b3a35e4474858d0a4f198c69642cb866a1fdc16587831d0e45ec0ca8d911af20fe62ce83f886bb0d742a9852702ce18fc34b855d1abd1a5e31f81670f26360a293c35d0aa6059c34b9155106e1fb431f852718b21c542ae8c4c8d6b455442087bd106a438c35d86b518d2299413a87f7036e38fa35ac747228e293a34bc69706ba154c31f81670d6a3bd45d28b910e8e21343f687150aba2e0a35ac63f02ce1ad43308b1a8d6b18fc0b386b50f7219844ef47b98b4a1aec369c213232d1ad63308b088d2f18fc8bc81670cc22b221aec1670c7e191468581670c8a18fc4a98cfd22f2321c4538e8719d6152466e835d04ea45eca1a80eb05ce198410785a923e9190630b87f48c67162437c463195124c7457c45bb91ee361a224c675089218ca0b6c4ff0b7605b22d1c0c127c1111e35a86e909f21aba20fc7390ef10bf635a8557117d054617e8d32827b054409e43ab8b8a080c2c243a38c6e18d4269897c82cf013c0b3436f862a07da1b5c6bb0b42449a027c28b0dae024c0b4838524be111c8b7804f11a601f433b82ad284201640c94217967e19145a24167809e085c448816706d6013c1b788db11ad059e027836b074620bc2d1821705160e1420f882b0b1218c40b3863707561f1c269857e82cf19dc33a8167070a0a2c04985890c6219042da87b90bf1190697d858087570a2c36b918711a618d431b869706c90e8e1b5804f042e1c1414586d701260e140b383a30ab605fc03f837111a6199c33a86770bf250d436992770256200c40b436b809e158c10b404f86fe0c4c3c78d9f009e0a2c36b80930662059c1c0807f08660eac32080d8842f085c1b5836f11ae23ac7438b610c8a2e8a475cb5f0c8a2e3a46bcb690c8a2ec210bc36b11ae085c7d048d786d6235c10b81af0cb22e3a46dc6672869235e743836b11ae085c41048d79762085e1bc8216905f32a43228c7e8da7338c3228d5886d70dac21445a3991a1914662442988860e721b5c36b070a1b7436b828b01260e8c2b4818902fe01f41b888d30852202c33385a3286a0a621b5c38501060e8a0b3c38505161b5c04982b30da60dac46984d502ce19dc06c87b987a601fc3c7436f870a0a2c36b833101260dba1d1c28b0f1e0ab4181825907450d761de87b70f721fb441c85ff06b916b610480d88a4f18041d2436f8d6e0ca411b82b306e210cc0b3836e883f13c436b841f0b5a1aac2934793a1c220dc3f687148f132ba423b47158bfe4482293c6bb0dae525431a842d0cce149c7338ebe8c2b16b435f90e322623afc30b8792827b04f401b43098dae0a2c1c283310d6e08dc184441f8b5a13c41b881551c350cc6198841e8bcf37b493643c1834e23f21d7c4ed0d7a18542f485e71bfe149c38a81f5222205621d1d0d907790e769f88ac6871733147438ca8842f0a2c36b832906da0dc410283b524f60c043c78473042d0dbe0ab94951c72104211bc267046d0ba62d2812685972eb498e8a6885834bcc120d37d0779068e08993868333068c2d0819906dd033e06781e1a2f20782108c3a3071507860a081e1042209042ad915522f60ebc41b883510821eac41787bd2496289c0cc8c81228e33ca120c55b073908465f389fb179609d4109855b17bd07860a081e10d8208443718837106a21043d587ed0f421ef41ce917b286a132c1d783212496435c92b835506a202240f8810904820ba446b82c123ee0b2c1de9147036e3c548b08cd8858331f433083c10582496413b43af983a28248198c30873b28cc646903319fd08460f086c1073a45548bd9435106e20d4420859d09961eac3d087bd075e0c8492590d724ae0d541a881f104820ba446b88db23ee0b2c1de8211245619843c482c091b706545098c7d0332)) (q (ReplayFast.packedGroup 6 0x230c13f93df016e099c1b387848c2b013c5508c0d180e303c5fc8bc527be1d1c15b8319119e213210bc04f0762191430886150d820894371883521c6057c3a3821682bf32ec0af8c668e2b03342ad87148edb2b1c661921318491c568bc864514d6013c32285450c2208941ce91f702be084c633411d96ba09aa066c0cd1fc209a48bc80cd1fc2047412c804f267a4c2c5e68bbf1536059c5fa411d819a088c08e46fb8da61a4438a46d3a2aa245c990411d819a1b7409f8fe104b24a5c1fd804f0df6199c3b6878d023a4c2c0d786d30e761974541476d9fc217ac99594168df7047498581af11de2d241088a908da71e4c98584ed172d19de32e81ae8677337c32e8ad286734c2c990411d86722f1c0d7811d14090ce632e8a9314ee273c08ec31d06750336066811d0672089422988ef0cce224230ac615181d18ee86e88410f7a23bc26591f7077a07bc91045cd809e0782066c04f03c2191406683b9981e08966d98b2718e6084615b83dc819b013c066861104220ec45d08225077219dc74c4339809e1512108c211009e078432283390b9a2b1c0af8ab48b9b013c0f086450cba330c0af8c708673013c0f086450a89068e21981a2819b0ce446b936f009e1914066411d8c8a047219cc611009e173408e8b6306722f822e6c611009e19142a293450673455441a87a121c620dc3cc851f06364c2c19c92f322923f3489181f528e646bc95e45459542197460642178c8a18440279155106e20d43cc87a10a8a50d48bd86150c76173410b463ba6164e0418d9309257a3f1c3be81f5222251ca30acbc517a62cdc0b38aa08b9b057c5ab4545930e0c4c6ec451395a6190c57d42f585ea0aba229c6dd0ad1079e43781e6889317ac96383e927490df664b837d0cb62b2a1e4c63b0c1d0f060b1813307810ed62ef929e86ef14142bf436b88ee2ba49f2888f095e0314053428d84d23892135c26b04c600da068c5ed0bde04f2027c04f0ac6034213cc5890b6a1772068c04f0ab6034211cc3a904f1069e1b5816f9a6a198c59441279a0e197456d40d181a2013c36e813f024e1c140d382390d0a0a7c149833304d60a341bb860907f64ec436e813f02dd0dde06880930d3a0cc4446423981a2013c36e813f024e0ccc14681a704710dae32d865d06f908e636e813f0c1e0fec0b793b0834f153c02741278dae4a5c2f5828b0a2e103c09393a482df1c540b793211a2613b409589d90cba2942093cfe10e0a1a14938929700ba1b642f584490d66024c37d886b1cde2362027c04f01a2024c1268163009e0344093894f0d3a10543078093049a4e8401983c90a8a08e41b882a3053e069a11cc293052e069e3408ca708ed05be289883722aa4ec2093c23901a2013c8bc836b0126093436983c901060e143b6816302662bac0c9855328422ef40b7860b023e09640d393b1024e34a211cc615009e0344049824d02c61db41c2808322f20dac369855304720ed40c9423986ee08e21dac25902422bac01987ad0b9a0ed41fd80d508a611da3d6c1210b722ef430483fb0f591856068804f22f20e140418093049a058c369836b0c1e0ac41fd83770326154c09085cd8b72144c8b3436b809e034494b86d7051611bc96341278b9a16e4371883f101e049c1b545cd913e45ea093c6e3106e1fb43cc8835074a0cdc3488127093e30f461d86151881049e2859299024d0dae2e6836b113e16941d28c528a271fb42898d128f73329c33e47ad8dc620dc3f68513260e4c640d7423984721a023c9d17f0a151e0636b8677051e18d238ad155106e44146894127a2aa049c41b910509b11b4e04986d304991c0e2578359096a1344a4846d3a30617b434e837b01060e1481583310aa60a4c65c868086e7069c08f42ab814e49c4a41428da716024c1bc832904d2170430583470bda04f43fe404f81a20aac02786dd027e45e438a85490b720dcc14686e3107e203c36987ad19ad1b4e3218a6f1b4e34dc35ac2131a810dce06882ab22f21b7409f83730e061b4c35a8cd30cc62b5a369c9d30cc6289235ad15510821ef48a34373809e034438a82ab22f21b7409f85490b721db432186d30d6a0dca26ec21322a6174c8a2878086e72dd45d28b9109ba0dca38ac0d10e2a1db6049832910f51c5636e80d1009e0aac8bc813f0e2a2ed43b686430f0f338c98e8a328edb357c98e8a6e8e2b1b742b4816901a21db438a87030c861b4a3b6c6dd1f1e17b430483e91a9216748bd47158d761b8c42087bd1f1e45ec2ce90ed22ca5192381cc7b0cb6322237dc6091c1e182a369cc950cb6331a34bc5c522ae1c5a11cc501256608e433c45278126140e01b888d075f103c30443178c1e103c3b642ab8dba034415583170ad10dde732831512110c5e04982fd8466106449b86090bde1dea155c54901a2013c8bc86dd027e024c155840f083a202c9c5925f070a00dc1438ea10a060bf42558d4885fb10aca3292b50cfa0c543798272855705a436c804f01a21b7430786090d521aac2f6925f05560a4ca328d490d02135ca36428d9996190c646404f8dba034409f92971fc2013c02e85eb0dae024c2b48233274a202c14682fd006e155c3bd8751062d0d76062823981aa08e20b3d15510821ef441b87ab074a52141de40d182ce156c068416781a2158c1bb81670c8621620b3c35d02ce) (ReplayFast.packedGroup 6 0x17dc05d86c10dbe20f43e988370f3220d489f9333024209647bc8fe1227e012432e865b18f6249c6488c95142a179421a93610246090e31184f32446090c12f418380d602ec335855d03060dae8c1869d0d561a8c95184130d6619ec1b541838d821b7c41b81830f321b0418d8c8f076a269c50c466b80d615747a48659143a3272036c26b1fc101ae035806d0ba3158c2b043b58fda13b489083b510590b2e1d386b71d3e050e1d8801280db02ec36086df106e1eac32c876c80d701ac2b0935080d74d4405d86c100d61b7c41b87ab0c7a4a8c165865d0a8a2b040368aa880d705340a1866b0c7a10647bc806b04b21742335c0bb0d821b7c41b87ff028618f420c8f79016e01ac032825909d64c2c5a98b510c8f167c2b7438b89f25184388414d8f9e19641c5413b829a04ec446422187c60882322c26901a218f632e8abc86b70d6c53f462f88b63c921a7c4ed0d820d3a316c26906f50bc61788290869f179477b84350c460d3c6ff4621960e484c62b44378bca19ac21b86208be3197456045cd8832183a2e1c65b278d16ee3318aa481a33a8c1c180d08b0b310c55b40d181a23de22bcc0ef0c5913f634c879c86c300b41b0421b81da086a1ebc0e507ad01ae39f806a835716340d540338066191a1d7c5ed075d045e1b1811689f713ec39343db80c24b5a1bec2e711c9088622f822086c300841b0400983de002210dc1ef04350db61c1857886b7484c5a04331a6524c2a102c3a91d21060e32d8b4c82e742cc799845b2159001e0b98ba1040a001c1bc831303061e3a0b9c173040b17c41c6820486131ab427e84fb0eee0d1a102c3b1017642320b9c3290dae0de40abc28b06da0dc410281570b8649ec0b982a682af0de436b828b06520db40ab80c9819224520abc37906521b5c145836d06e208140ab8331046e0c243bb843307e6317c31e42458d5a1c9c122413d827a1ddc1a54245865604f41228854829f09a41be838d068e04d4126406b829e01ac715826d06b50f1633488ee86b310543074225a60216ea036c5e500d901ce80690871e32422c8118fd50ada01ca0b6c4af0c5e0d62066d34d268e355a05dc0bb0c8a4ec205dc0cd0ac602ec112816b02d905ee0bd85a11ae50df6355832b065a05be38c860882db0f14322804f0b0a4f04371883506fa34a40b790e30f424c8437e85cd02da0f6a322c0bb044a161406686b3085f104c7fa91830d461aac34e836b8106154c1b540bb8b0a02ec21744098812223c317c62f223a11da112c0cd0ac6089230ad2b327d5173697986690c324e040d7442f855618fc9b742ab824a36ba112c225276208941e2804f0b0a4f04371883506fa34a43d0816f055623bc8fb86690c32084c60d8a1085571b8c42087bd009e451c4fe865b140908961e28585019a013c155842f077218fc1128c14885f03342c282ab01770f1405d42ab812609341bd841300661c0c02a82aa878b033402785850726020c17fc31305620abc1e282ff085d16160668585274217322e8d30b16a9052e2da83d2816b052c1338261016916162c285cd252e3f841fd825904d21bec9d845cd8b0a34ba0a5c3a71c6e0d2c0a58854816b0e9c05a88550689039e0738c668b0b45e406692a3009e144e19d80bb044b08943eb40bb817610a226ec7ed2242344a165c2cb157d089686e883521c60f2418186810cce4bcc9b9822487931c6c86e433b86762a8432c8aa4867719743308c0c8597307c9098ca083c3016401b40cd83c20334049821184d2182c355887a819b03342e641a78cc6196c59440cd819a084432181a684230b2c0f080930cf64e2c293832d10f50786108880104220d9c1e4833b0d7a07821e4c211025d0cee10880cd024d0846066833b0c8613720b7c51302de196c576821118810cee16580cd0c860cec36081a703c3078420c893702420f2219dc64306750b2e3218645019a0b2a1cec12b0ba10cee027851283c30e74400839d0676013c36e813f03c113de5f1865d152d0cee1ce84f71d8628bc095833a89ef013c5ed931d13f50e76066839d09ee158636e813e8a8b331c32e8ac88a27304432e8aa289ef190c32282ca873b190c066839d09bb06bc32e8a8a873b0334321804f073a45e426e86c11d864c2c371812b106e21044ef8a0f143e1eac3de801a89bb03346ad8513042231321cecbf1263a280a1adc2650aad085e27e8560819b0d6c10b80cd08a20d9e1b38ad10cb62b721b3c65d0cc633521adc217025d0ce686e88410f7a20d43d086c107ba47dc60d83bd05763f7c10a911a84ff0d6c40a8f3708c63d02120d44b1e42118484c4217842e156c0664217842e3f8413482171fc2096406685eb0dd60ce40498217009e45e436e813f252e03342f586eb251e08cc7f0827f06ce4e2c120877b073a137406a867506ba46e4340829f1191137602786dd042e04fc8bc80cd0bd61bac13f839d04821aec27b86671a520df437e919309b913de066823308964cb21cec9e7140227e40b689f684834a5c27c858b048219d41ce857f09a64cb21ced311265909069da824086cf013c1d885eb0dd63f8412c801309ee0c64369427f97d6198c553424189f2162c2bf858504061a5a10bd1790c8a085c02785450d821b8c42087bd073a4dbc382824111dd085e38a9179019a085c32280930a92185411288ef0cce))) (q (q (ReplayFast.packedGroup 6 0x5345528661058230320a6c01b009216ec5f440498092153c0248513029a090c00d814d02ca19744e78a9b14ee41bc54e416580921744289414d8ab60122035d26d1781012600d80490a2619744448210809301ac289804900361b7432e8a9b14ee4c7419c89ce80d7006c32e8a9f0176006c372883f101e20d4898883d0fa620dc3cc80490a26197420c85490b2e29dc54e8a95110e0db494b915b0d7e0dac4e78aa3231e13dc1098f3922a6179421b9363086a0b9c2e985a70a56137c59d40498b86006e10b801b00d60124935821080d7085c00d806b12ca0842035c21700d6006c4578210828f27840958afc824727840958146809301ac024801b042e1b0405d81230dc220dc42087ab0f7a0534635823f1639053681988790421042e1c1810a8247085c035801b12720842085c1490299012600d816b042d006e03582170bee1b0405d81af0dc20c6c8b5883702421e6499982590092097c00d87cd1ef21612024c06b035e1b0405d86e1106e1e6499982590fda1eac18d916b0242085c2fb82650036246c2c28f79189e19ec305812302161aa4355888d18c2316c0b2837280371b0437088370f324ccc42087bd0f56006c0244265a666096418d8939159630a464b82d71ef20e8465081950cf6182c085888d0d521aac8e88cac84bf2b2c510931d19423de464b42178d8210a405d86e110821ef441b87ab00d6085c6388b23047f435c16983bc842f01ac21486c101761b8441b87ab0cc222b44558ab721ae2cbc1e4884905c618ea0a3c55b15f9012636086e110821ef441b87ab1d920c6c8b5804921ae08fc1de410b89da042c890412389de4c9c085d37507f62172035c6c1042e02ec37088410f7a20d487188370f5601ac28f85490246153c32e81470ff6042c58f825f1565042e36086e1106a1e8441b8213021627420a3c9d7228e2bda091c12302820992085c7ab249647dc0f587ab0d820c84925814706a6042c2778dcc84cb1b0405d86e1106a438c41b87ab0cb2197455a8b2704bf435c32792f2842f02ec36086e1106e19743d58aa9064219745548acf0766193c1cd415f810610220a0c6dd0671048e091854f00d5048e31e90dd10821ef4091865b0cba34a48a389d48247048c09bc16b1a5d048e03585490c7a437441b87ab0f32147c32d835b063644fc86e88370f5619746898aad249647dc0a38fc709de4a9a035c06b0282048c121813680d7057c09186c100d602ec37088370fda1eac32c865d1aae4d3c5838ab5088a45820afc141059604da0a0c12300d602ec0a086c10dc220dc32e815f04be085c10992a4842f197458282171565097e32e89d113b2085e276814682bf275c8198af6828f1b040a34141826e05ac05d86c10dc220dc3d58659028218820a3c3dd0ca20fda091c55b026e0524091814701a20e0c2cb841904ca09b400c414780d6048c12f865d0cb634a481989d4824701ac091821682831b0405d86e1106a438c1dc83c502bd04de0a38141069e04dc113d26b044d0e2e2b1813e826f0d3c09b814106d6114a1a7d321026e050436080bb0dc220dc76482590cba196c30783fb09ba2b920a3c1410dba051c19cc13f05831acc951842e828f05040a381370d8202ec37088370cb62dac5b683b506422d020a3c141026e02ec76481470b1e197432d82590c16177c1609374828f050409b80bb1d92096495c85610c16177c9ba81470cba196c160caf515cd051e019860b0c1e1aa41ba8718826f156c19c814100d602ec160836d069e04dc8198b8c826f106494b86c10dc220dc09b9033174a2e642f284f107ee2d0a09bc4190706019409b8147111a18221a7c6c10dc220d487189ef13d61d1c4fa42c1867201ac16089e90cb640cc5b843398ab601ac05d8ec904b2050416086c10dc220dc3cc913f02423de432d8339146a40cc68c43398d8201ac32d80bb1d9209640a08fe106b20b0437088370f3244fc0908f79063620d419c834f2066349c69085e509e24d821a7ca25147228ec51b85e511490ce6360806b01763b2412c814105821b8441b8799227e04847bc858b29120e2c0ca86c10dc220dc3d5924b0cb6282c8198c3e8583050412fc55d0ac1050632e81410d8201ac05d86e10cb221043de883521c61c141608b2682834cfc32c814100d602ec18d865d1aae2c6458384ed156a3bdc19c41418ab6050210bc6590cba4d3c8198b188283048c0358659028229348198d708283196405d81410fde47da0a0c6c10dc220d487188370f561e6489f86590282298c2228c66828319643a39042824701ac2ad80bb0d82157437088370f56048c0a0415f8e8e057a091c6590cba188458c8ab507ba0ce432786510ce501ae10b8123085201ac121c2690422158c017c60f003a00bc9358422844f0ebc46c88911c2e13441e98de9044e16d426d42178ab6048e091806b0d8202ec36f883d106a1f4c89884290c8a17c432e8abf15761c741a783fb252e15120c1c41900c9053620c80d109f6085c0ef4123829a0dac31e406b830601ac05d842904be1b0436f8835226220f43e988370fda048c5a88b4b169e44841a783fb252e2d62091c5f70d821b7c41a9131107a1f4c41b8799227e4ccc12c80490cba3f8427989a7024631f464d892b193e179421a824326c113ce5098a19142e0d3c50f425f8852097c32e8a7a84bf) (ReplayFast.packedGroup 6 0x99c13041a7834e196c3318b0b22be2c4a133c65d15ca433457642619a6a348c8af8d1c84bf152410b424b9a3e35dc6578cf10d6a2952122c7f7073e0ecc32781ae846f13c46134217800e02ec68993210446085c32e8a3c82771aa409d8e2a845f171426b8682844f001c990422382561a2c7a686de842f4cd44f042119de6384a0f2c21318f5067638283728337142c68941998b1216020c1cd1501362bfa0bac88d118905ce379892082df03049dd4135826a051401b416d8e4209fa0abc24b1c75055602a91b0829f0484085411382262fec3648c1282271b2c3668d808217060c10b40c98cc20fe2017c88d02dd001e017800722f2066c19486d702ad00be1bc819a800f001c9a5819a800f001c77a819a800f066c1bc80070226066c1bc802f04d20a34305867b03321bbc2f680c8800f001c460810b005e18b41998568821700bc0858007118103466a38d5d086a3382017c38d005e4d2c068800712ee34e20a4c893069103464548007800e05542e0815504d20524068862d078a0a34377832906f238dc753805b081e03241998452819304d41bc8169033a207414180c8829305542e0815504d20f141bc8ea70292053c02d81a4829f0cb40a74155800e05541e2838d02270674141828702263a9c71281350dde03220aac3c5071a0554697814922ba1bd42cb89330cfa4acc9b5827282ab34bc1e28ef5046e05542c9856302da05cc18a817482db029c07a817482ab1b742b483c51dea08dc697804f0b72185436f80a7106e20d43f690e31aae05540b683fb224219020b6c08302da12bc266939482ab19643308b1d165e1d1c585411384c245e435b822f033a05a41438293052e50843bc819302aa032636c832922f21adc11b822f02d2032425581e5022600dc1fa8540834723340a8419b871a00ba0bad2b323f505363308b00816b135c2e3402f805e020c05a82691fc2088a05ad179005e159c195402f82ea02d40a68269005e08420b9d0fd104a09ca0b5d2010cf905368bc80b50aca0caa05ac19b12ee04bc05a819b22b21a840d183470dea097c05a819b22b21a840d1834704ce45e41d386f5044e25dc0ba855507621bdc35b816b052649c40b9814d084e0fac258414d829a10ac2594173884205341608e9a829b05340b941a3a2f202d437a819b044e25dc0ba855507620d040c482b1006a0d841ad908d029a04ba0cdd17903360664195419b831202d41a0819b0346088e9c582b0834745e4195419b816a05d41a08145026a0cfc0cd86f70dde1adc11182ad050a15a436a835f0f6a068a0cdc2f1016a05d41a08145034a34ba0bac55f0ab60bd405a814922f20e9c37a81750336097c1a3419b8762091400d83c882eb45e405a814903320bd427d8549074e1bbc35b819b0db605d41848245068e1abc13085f4839b293421a8a6882eb05d41858192833702d40a482f509f645e41d883a70dde1bd435b801b07920c2412283470eee19f433a81cd055e0f4c9388161033606a408f42f582920bc60cc8d2e84bf0a84342419984d2182c355834682d719fc28c8356829b053479484612151053623384591e5504f600d8d38826f035c98140b5827a04dc05a86530b360cb209bc16b033204dc997814c8333102c2e0414d827a45e40a6416ba2f204f4178813f0299057e6b0825f18a104de09e813702be05ac2cd8653016a0fa4256416b827a05ac19680b482d704f409b84d5006a1d4c0b591590d421b3c1a2867903120bd20b5d1790675057e04a83f1016904de8bc83b1027a04dc2cd815f002645a4258808f016a0ebc0a6c14d27da06620afc137027a057c9e9869b22b1057e09e8095016a04dc8bc814d07d60edc1d8816b02be033c4ab8199080242b41c890a8868719646cd4137826e04f219dc14d1a710bc61da8dc882f705ec1b542bf9e6642d422f90b2827b04f41349446827b04f48bc83b10d6e34bc009827a8333006c6d8413d827a0afc4bb82f122b21a6c8b4858d06864d3419d8d57033219745888b2716322ad42d08570833331c46d98da30332364a1a1d34d067619643308ab7163a2c4c0cc8b2e85e30afc4bb8d2e85630ac417882ac857f45e415f826906550cb64b292408657006c46042bf86860cac355834b028a04d409e860b078a0cb40d582be865b0d0c355860b078a22a209ed17907620524309834504c209a419683c50abe0f2409e84fb11510f261858850878b45e400d43b98b0e4da431443b58d4245621c8c45d08b242aa1b9c6e90c6506ae0d5858d05ee00da1b6d27f1b2d05ee0bd8d990b3e360a1b5c17b1b4d0afe9a48db9182e478415f400581c23ab422d8d63000a0dac0dc8fbc86d73f2422d8fca86b74e8c33e43538bde1832165c2cb1df50d3e1a786190c36427a1a7d0510c2e416a165d05108be4152160d201274618ac39c8e38857f29c46b08c770ae2366a15dc8ed0aea23d467f42b7807a00ec002427f84fe0afa132c295274909061208264848714a41218f811e41099679290a308be427212fc2b715fd090e84884571e35089e3678390842f3de420c8597291212d402a80a7018a37a489541658d7a1afc655404985760e6a00dc049003605945f48513042e0534113423f934212646ef4217803601246048bd7029a281410980bb2549053636e814d027e144a0b2c01b009216ea0a6c01b0092)) (q (ReplayFast.packedGroup 6 0x509a0e7d04520aa03c477d90590e8a073c81a42ef9d16413a040c45b20aa036c271849b1f2e03d44b7904a8007415482b84bd01023e5c07880f303f23bec80e905508b6036c03087e50fc248e4004800300e907e622d905501b613a2040d05520ae12f422d80db018a021c0408fe700c607d40c287430fc2202427184950942126c827905321e615ac2d7851f1ce5020682a9057097a116c06d80c5018602f4040901d01ee07e477d904b00760bbc03a42459df600ec82a84bd08b63a12040c08720aa415c25e845b0186119c28f846b001201840008efb01f2412c0409053048a11de16c82d1206a472c822408180c23bec04087c688d7116c82a80db018a1f8427184a11ce6413a233d05703de021c82a84bd08b6036c2358185100a1f842b584e3092a126c233446b88b6018477d80810a72252222fcfd1085e414a22dc45520aa03147248e4b08b6416423484631df6413c07c80f101ee0fa47398ec520963e5c80e844d0a3e14e429790570b9607bc7f3806308d60b9c82d845f1c7911ae82a84bd010e036c6dd8805092a126c2b58467a1e6414a22fc2e309fa411222dd05520a2116622e905888a707b4222c17f1fcd10de82a80c5092a126c9d99052885f06d40dc9005021e3ed220bc3cf1df5103e3d48fd08817001c5c0440989de04ac6de43f78ece1da489787bb07660cf216bcc7505ae0fda16dc5a90f150b5e20582d70812450216bc2d71bee1eac3db82da881745e466483bd0bce1edc3d58df705af0b5c59542dba2f233241de840b22820b6c595440ba2f233241de840985a62caa1fcc0130df104ee09d813e87ef001c5d943ed81ca373a1eec007035d0f662bd88fe879306ec02181030112019c26482e700ee4a343af921b0342027c2b5849509150f0e3318a8e83c71d5c0f1429b885a0f0c14d82a1069e40f482c8831214d0f0e79386171e490ede2b585bc876b00dc405941486130c2454742a984b20aa21d9c2db07850dbe9d6801a84e31b3c37342658d8e0d443d2914884bb17ac367826483531fb43cc8254833306a40cc917918fd06666788c2f03321e6c18e825d07da1bf442688530f561ef41cd83bd059e2b5212ec19919d619a4676423f8c7e08c49728661076621249c180eb03de2b8a0d4c00716bd06660cc8fef19d106661998bdd033233c43638ced0cce2b546178f4f242506660038b5f033233bc05d81a91fde33a49d68ec917b906a667682591fc206a20cccced033206a632c8ce8833333c4367800716be17ac9d6863515aa2f74138831b22461e8c3cc933304b209747f08ce882e71ef43cf87b1047d052e37092610d7a342a08ed2df09224b7c08e89010d010476189819902e6052c1e892df012a04740cc817325be02540d491891ca64b7c0a5848d06ba0dba1d3c10120310ade15b807486df0a8414f81928333182c950932f025234e20b9c1730332182a0b9d2df0d524f3c0b983b88333066496f890083334b7c04a867d091a1bcc26785810a0e09aa0a5c0950e0a1a1433e921d09a24a84304860b256201740a585890af60dbc927414b829606621c8ca5314ea14dc51141998332098c28241a9835209aa1c6cd091a2219a468643798e021f621bbc0ed09d10d5e033808d09824832112c357044a35f21b9c7b908ed0db69db871286d7104c09f43618f8e504c256435f8972125c3d342cd88ae0f62077c0ef059a1254026435ba3be472429184c70fba40c21acc04100ea3a2c072901e86af08941b6433f88d2117479540e19d5a0cfc22f80e080670dec01943538b9a00ca1a5cf7900650d26018801f04dd060e02783b282bf291c068815f03063e7a1a3cce1000a291a0bdc17b086a0aea1a2c591006d04ee20a813b0c110cfe498900312623e147e142818b420a0218bc0a7003e015418b433ba71619ec28143338dae4a5c1458448832f034c0cb432b8bd60ebc208432985ca504c304430b94e204ac6b0430995fe04ac4f142f589da1b2434942f18d8610d42d28d3e85830a2c9ae40d381a6035433c42b19bb6397214bc789111d0a367048bc884233c941088fa6850f13b432342858cc22aba140c5a5149109a641b88410f321eac3de823e84ab04ac19e86050a21026e04d847b1f65070e12a81c284cf04a469742618626367a05fc061017d079e9dc81e684bf49745ea424f81da093a125c0910f29085e0f5828082eb024404a858282533f84019404990da0dda019c24b06b2183c10b824b082e0fec02480bb0c164ae4355869d02521acc019858f05ee05d2094c1290dc9092e2b08048848b038c4874217809216548bc86dd027e385c38283030cfa1f6426b924f0a9608342dc92f521cd069e35f86bd1301012610b835922f202ec12f85b90dbe20fc40781a70092092c13083fb0c1a0d4c2f682671a5634dc66b84350f2225a41228d2484cf196c24f8ccf14e641946d542618b721b7c41f880f049621043de883d0f6609846958c99228e2902130c65b1b6a343c8688daa8093069c12f821706b20f141a680070176183c2dc86df107a1f4c3d988370f561e641fd82611a7631145bd8d1f1a6e335c936831d0bca11ac21a80490c4638bc3ea42618b92142432d899c834f001c05d825f0b72085c1ac81a70c1509163bd8064834f1b7c41a9131107a1f4c41b87ab034e162c4908195048a143a0d3c367034e) (q (ReplayFast.packedGroup 6 0x41540149057097a000c06d80f3203a172c023904d03de045c28f85af10121dcc10c4047a0aa00a482b80f3203a172c07880db1fce0f343b7923905f500a6001845b01b6011c05e901d048a08a482780291df60d6439187290e621dc4067900502de03f404040cf8452413c22d80bd00523bec1ac87230f7e03e400190550182046c0d68df1019d03f6114904f08b602f40148efb06b21c8c3df80f9203a000c82a80c1037203f48029053023606b40f1c56b07a900a607c80bd203a000c06080f11f2e097c114904f20aa03c47cb80f90006011c05e901d048a37d43978731209a045c10094071fce00a4802416f843217240b7904d0ad6045c0d081091fcd03e60da8229209e415407c8efb1c2a020207cc1b50452413c05e845b20aa03e4078904b1f2e12846fa87370fd21d5482d81e3209908a6114807f1df5097e0dc8e4d200909160f6904d022e3f9a07ec1bd01f908a60018071017a4074762905106ca03d4825806104523f9c0f690550976036c171923911c2411417c904c8453011c0018117209902f6114904f017a031406186a5209603042fe8f9701ee3bec82a8245092a126c4e49052848b116c1e787252436000c0618865172a0912114c0c1018603142fe8f9701ee3bec05e86a52096000c114824985b209161689035208a09241634229a0aa128412240cf8ad6033a110c0030d421ab40618e4905a2097a067c3d520a5011e11080470a624142023c229209e03c47cb804720aa128428f87350f92380c90d80ce8443147c114904f20aa3bec298905100820882114d055045212ec762905084bf097c82242fb9df60b8e22d8e608453147c0019055209a14c429a90511fce0b8c77d81f9090640748888277200a08a410042e3a0a2000c22d80db018603e407b904b203a07b400882e30d4e4112179c1b5000e054a0fcc53103f24142127c4b920a5085e251905481fb10bc7e840cf81e23e5c07b901d0f523f4406d80c1013e0bec0da81b90ad6005e17990048007000c07e9051002e3e5c12780cf209e03e4340905509761284826845b01b6085c72a94070b92147c27190f70e69085e82a84a108b615ac10b90050af6414c46f851f08bd085e82a84a101ee407410b810306e1033e12780f7203a03e482580171f2e415407e90510006036c062805108ea033c24a849b20a60fac1ec8423200a146c0f58fd10792105c82d40cf849e03e482580171f2e415407e90510976116c06d80cf206a213c5ca40cf849e005c7cb80fd20a2000c22d8e491c96033c22fc0f7203a415425d845b01b6168c2e484e30fc6486c3d4837183123f42067c47500a214cc29a852d06e21abc3038e0d0a8e033a127c0171f2e415407e905109763bec12784950006005c7cb90550936414c25089c9209d0d967cb8efb0076415425d845b01b6091c0fc87330ede1f6c3f282ef209e0d9427180df092a126c207d00518c6414a1b2d0550b9205bc2b584a305f7036c06087a9013e1d3422f42ef89761284272401788b603c40798efb203a398482a800301fa41440788efb01e640740fc84bb08b6036c062872d0fd213a42e48017209907e628f853507ae3f9a07ec0fd010302047cb40fd80063b14827853108b6415406d84a101fa412c07c8efb05de20cc82d81f915d208f63f8905283f3413c82a84a1012e000c22d80db1c92392c71e81f920a612e427185c90b4507e62bb891f21fa05ba07ec0031d8a413c82a84a1012e392c72480c50a620c0c0fc84731df603f412785d9220208f425f905320b62ba42bb8e3c83f346dc1b2862b0d01000e82a80c50182030c82b84bd0006172c80e80f70bfa3bec7cb81f9049f116c82a80db23c60f3a0fcc00303c2414406080c3018a415482b85cb203a17f47cb849509364c4482941e18182030c062905520ae172c80e85fd1f2e078482981f90182030c06290550b9640742fe8f9701f6412c23b80c10186031482a85cb203a17f47cb80f71df6091622d886483c341542e5901d01f6412c06080c3018a17f47cb80f71df612f422d83e70936078403d87330e5e481c3df88570b3e11f20f0c0c308ed000e82b800320a202047cb81e1203a03dc0ffc1ff048a414a0ffc0f71df600ec82a84bd08b63c5c0fcd055018a125425093b3209d0786043806720aa116c12781e120aa12f422d840f1df603e482582e3208a07e43f287e3240e380c90d82fb20a60f9c24d8857061a11f429190050ad607fc7f342fba0aa105c5ca82fb2069105e24a84a112020fac82741e1a0b6078482580f91df603ec80e845b20aa20a4177c7e5048f116c0e741e1810e019c82a845b05ce15e412787e5203a48e407b8416810303d407882ae8007415482b84bd0006020482983f103c23e5c07880f51df6412c17381f920b61f944809239094e0bba0f0d05720aa12f40f087370fd207e20f0d0570006020482983f1017a103c77d80f901ee412c80e82e705c6416c8228901092a44745ca87a90b1a40d47e88e2d048e0782207d055097a116c0fc87e5039f48e41e74081a0aa12f422d80810fca1f8c91c8e032436073c82580f501f2105c7cb41cf88b641547248e4b05ce0b8c826905b208a073c7cb849b172a40d4123846b209e01741e78efb01ee119c207901c88d70f546fa856b0ada06d428a900488cf031405e83e908e200dc22691150c4a) (ReplayFast.packedGroup 6 0x1b4029904f00b6146c1f48091108a1ff408885930a7a3dec2f5920a80a7415403680bd03123bec02984bd0972415c72b905281830004018939c817f11a482c40bd8012062477d85c920a201b482a82cb097603a4029904f0a3602f424a84e3013a1f9205ec053209e03a401880090b92000473887fd1f2e0fac1e790530e5a126c703406d8ac60022029c031001217240368e8b1bb61e9a018c0311f2e000402980ab00623e5c00481d91c92392c13d403b892a129c12784e2806300242ca81b50b92025c05e904f03123bec01d901d20aa009c22a82cb07d2146c3fe854f0a79009e06e83cf00621ca482b8771004d00ee0c480bd209e06d400481c5200a00ec0b88fe680773bec2e4905520b207c401d80dd08d202e41e7849509361c8c39690530e621fa4632856b256212dc27440bd831206d477d8e1520a902e61e780dd1c3d02868e491df087200540ad403181da00ec1e787250e52486c3b8809f23da037c24a840e804b03b41584009a0aa00c422a8553030e06240bb901d1df63f9c012905108de413c82c8e8b0e461efc050905700f6002480240a19d161cb43f487290ee203b42e584bd079a1e9c0da806c80f7134c0bc820320a6078c2df40099d161c8c049905103da01840768001011201ec004818520ae12fc056407b9d161cb43f4800105c202e482683770b96415c26985ac804b061c80e81771fce07b40c48efb00c2415407680310aa6115425d83d70a46415c012805b20b2024c03d900501120274399800d209602847cb803b0372128c04f400d80020034056d05b014717e482640a1831200c401290590ace0ab40aa84130176230204ec84b1df501ee82c8efb006211540bc820320a6212c020c09300021f941ab82e101b2135c82d883305ce125424d904b23623e5a012c1771fce061c80e905503123bec1eb852320ae12ec07680310aa61154000904f00823a2c1f18e5b0e461c9439691df0fd20bbc7cb807b200a072c0128179095a0a7203dc3d70a421494030808902121f7c38683230bd220b43d1835080df03b42e5835b0ed60f32036c001092a128414e8f96806301ec018904f015a01bc051806c80df00c48278001092a0a747cb84a120a901b6056917902ee3f9c0368555033201bc66981e5144901be018904f0a3e01bc1f180a080df01bc28f814503123bec018904f0082039403a87250f821c8c3df80ad02421014276850d0fd644c404e90510f8e414c05e9005049602fc15d84c3086102fe828851f1c92392c82b899b23761f2c35c8e3d074502f63df91df0fbe0c34366899a813b062477d8031209e010407280750e461efc037806d06b6415c04c856b0b1a1d3417b905302f2122480281350112042411d80be80df01bc05681771fce07b403685550002062477d80e50062413c02080610242415404e8e8b03321c8c392872d23be1f043f480bd00a60a744308fdb092a03fc802815901121b3406090530f8e0b3482840c18f7e0f9423f83d5080e101438485e309de39141919262817b413c82a8e8b0e5a1fa40728f9705de41443e3823c815b062477d806d0062413c0da9055015a38547cb40ad9c9607640ed916880db01bc0c48efb030e40742b48031209e01b4051c09d20a901b602080e500ea1cb43f4905503f220a482b403183123bec037806d030e40740bb8fe70ad200c4828905507ae148c82b8081a65e1c0426b82710fb101b60c48efb00da415203dc187203901b628f803120a2061c80e83d700f500c602d806f1c92392c42283e9084612540369005010202440188111021a3f9c05185eb2416509c367856881470fa4215844f089a51346e190530a3e035c25b905704ee15b43a78e0309020b1c7194091800e216a040c08101264162040c13300de016c42283e90676108a036c06f00b62114048810f111a0fa421180810b36072c0368f7a8103016c4228007075901be2ae90550102415428d904f013a14242a481891df6010474587250f8201bc20280a1a0a20f943e39052813b11940c48efa8103146c24f904e80f705dc7f340598c4e0aba023c0e3109e027a022c17d1fcd00a625083ca802f414482d834f0c92471a000c0010101000e7288e60800300a482b8003203a41542e584bd08b6036c043821709c61f8c3f087e724361dc400b821b013e0004022803b001240d477d82a120960c14051401780b23f44001901d008e03040da81b9002d016682a802920ae000c80e85cb097a116c06d8043037a033c827843727de027a001c003018a030406185fd01f63e5c825824900b21ccc06080c3018a17f47cb80f71df600ec023905501b6390c03d80a1209e414c24a92b080b3030406180c50bfa3e5c07b82471df5011e2b58047013a40140568f97037206ec80e8fd101ee03ec05e8059054d02f6001856b008e027480280ad1f2e06ec7e8811100521c4417940ad8052000c356856b013a16042c69005008e06d4079901d036e02b47e8409d808e06d400180c11c99011e22d80471f2e02f480e80f71df603c407c817d1fce03f4632809d200903f60e7875c813b03ec82580f71df6116c110809c81f300a40f0905120ae000c0f981f5200a3f9c8268363237d03c605e901d01ee011c7cb802903fe415a067c4a127de37d205ec02920ae07bc82a85cb01b60864014905720aa116c7238772808f))))) (q (q (q (ReplayFast.packedGroup 6 0x11480e804d20ae172c25e801120a203b424a80590f8e138c23980251df501360089051008a40740048fd11cae195422a8473200a3bec3ad856b2239009e03180611fce05fc77d4011808a4074008900503d6022404b804d0006415424a8027209e0254000809f05c20364104904c813f115c25d806727ed004604b804d00064154013904f08ae12ec022901d01da12a404a80011c92392c10180d905c2027c0e886f90bae05e428f85351fce07b4008409f812e15ec440409780064154013904f08ae12ec022901d01da125482b85cb09c61f940129207012e3bea026c00320aa009c82784570976011480e80ed092a00247e884cf090e415c04f81ef0b96086427181b5036e1f84802835b25363f9a001c045203a009c827905501da013426684cf20a2415c04f845703de172c10c81b50e42000c77d404da0aa011480e8027209e00247e880af009a147c298853520a23f9c25d84571c22016e8898b30809b02bc82a8045203a00247e88059009a414487987c7255615ac23990050eb63bea026c05b009a3bea02dd0550976009c82783e300ce0164057859d008a407407680091fa2012c23c8e8b1cb61c8c8e487310e6a1b2402d85c902f24014044810303d606dc41181a1033e1c2486984f1063a17a489a405ba0aa009c8278e8b0e521dc425d8067015e011480e80ed012a00247e8800100b6036417080b3200a15ec24740b3811207ac0db83ec815f011480e905501da009c827905703de172c04f8219036a1c8477d84651cb1027e013904f0ede1dac91c80431d163bec04f905108e61f1a04fc027209e1dbc91c8e8b1df6481c82b809781821cd202cc027209e115422b87c720a1011604a9055031a011482884cd008f01648264045808e0112036c4952361011e25d804700da009c827818d1df63a2c39191df247203a403080012062415c2ec817903224014170808903e24832036c0091fa204040224047804e413c02187231d1601b2021c51f004e413c8e491df0e6a414429880a120ad009e0048fd100863e5c01380bf20a2415403780e3037a06ec80e9005031a3bec16582b70e4605f47f3835b015e415a021c001094e0b7a00ac015031a40740bf8fe703da41540048fd11d8a030c82b80bf0b96414c24d80b2802b415482780150053118c82c4015a0aa413c6fa872f0f7e385477d84a100123f440218097002a1424023905108e6030c02987c70332414c257818d07aa334c512859f03ba01ec82b40159bea1ccc3a480e3008600a400a813080df415407180091fa2010c05c806f0a3e030c8288047209e0634013901d02fe414c7f3849b166239ac04f40478976011a061c0e300123f4402184730a6214e482b8fe7014204043a7921b234e37d404f8131209e125428480511bc101be05c905501c600247e8804300de414423987c720a6126c25c809f0e5e1cdc3df87e909ce030c0c68ec5203a172c82b40c38b9211cc3e3905320aa413c1ea856b0b7a415c2e580bd831a4072037d05500123f4402184bb00de413c023c4a108ae011a037d055097600247e8804300de414c24d8459008d01be05c817f1fce063480e905508b20fac82a84bb00123f44021804700de12549e79056817341540048fd100863bec05e84a3017102fe23787c6817b415405f8efa814300247e8851f0a723bbc7f3402787d6147c04a800101421154237847520a23bec82a905901d20f3c25d809d0e461f948e48439087a00541a780cf09a23f9c29a9057004e003c80e40a187d6147c0048fd1014202f472b853920ae3f9c0fa94730e9e444490d8729079e3bec028818d203a152497587a8814341540618efb0a920282061c0e30186414425d80091fa2010c1f5851f00ea1c8c39691c90fd210e400a80cf1fce14d482b802701b64072013c0091fa206f42e5802681b7147c1f590510186038c0048fd1008601d439687e909761c8c8e48439002a033c022400f801e4132067c483222212ec13b9031200a415c6f283d88143458c7cb80c307d6414425d851f00a2108c24a80091fa206340bf901d1fce1ea40f680a10e5d030e1f5851f00123f4422a82cb00a20b140c6854908463e5c80e817f092a1ea47f3873323de2cc205ec4551cae115482b80bd262211543e3851f099a125425390551f2e038c25e80c3018b14e47f340c3810e00247e88001020207d4702947305c21d3c0fb921b0f52407205ec3eb099a485c3e340918602413200bc3fb20aa014c82884bb20b211740cc809107c202f4060905709ae0d3c31b801719ba1cec68540c18a46111205ed0550976416422e809107d60fbc82c80930b92415438280bd084212542c98e1709c212c40c683d30fce48cc80e81e90ee206d40768218817b4f8c3424091a0b201442e49055084e108c2fb849509c21f9440880bb0c95014e02983e9012211c49d188908123415402983e908de1f1c82980911df603a40048fd1007a172487f88470fc9024624a849b0846015c7cb405b80123f4410381fd04063f9c80e9005036e0f32029d04f0b92415402985d920ae12f402d806d831a3bea02dc4651d1603a470e4053a09e172482a901d00a63bec01890530ac61f1a029c4730f8e1114827905520a6125c25c80ed0b9200247e881ed01663e5c47c81b51bf20f32018ce8b1bb60d7a004c0310012392472580bd0182) (ReplayFast.packedGroup 6 0x1c14014854d265e020490e84d7006219e2014c705008204fc1b5803f0a9600a41bd404180863f84382804d008219ec053404d8086011438284db1fc2164c25884cf0fb1010e02284db0b3a49ac2c986b30e0a01343778053096243f424283eb127e02c4267860700ba010c13c8e170b9e1f641818311289e22fc1d4801b06823df41c840538e0a3dfa026c04509b61acc382819d1efe1212025c093116621fc4e189670136263a023c3b100760662022c007046a08b438285db031a063c2628204808716242d885dc808303d483a403d86da0b1a01dc2bf067e42bc2308f2e806b06541cf40318bd6182473982c880531a14150860927ce0fd41b9402794a610d451840258d52181c28e40178256298a00ac035004609ba008c6cf252e3f8437382c900ba3782007c46f0591000e62480031a9e35440278d5325ca0036327818280132bdc32e8d4e8007001c5bf40018012115400a8efb0022003480e800320a60004237905520b2413c0748e8b092e024c39687e91066416c26a800e8013005477d8017209e002423290548013009c82b802500123f4400a8efb007a004403c80a0804f00942988010804b41540019053002e413c00a8efb08ca3a2c01887230e4a17243df804507aa23d482b401780220fa400b851f08964e8c006901d02fa00442699057002a3bec82a80e920b612dc0048fd1007a000c829808d1fce07d4012904b05ce4ab2012c01109a6415c7f380d501ae003480e80091fa2009439191df074e41341a691fe804b005477d80e90012475c7e84017a0aa416400a8efb002211a40cc80c5002a3bec82c846900123f4401e80e900ea1c8c8ef80930022003480e947303ea415c26980468023005477d8011059600247e8803d0006414c82884c120aa03a48f240118022415200ac00d0179004624a800320a6000424d84971f2e0b7c827400d80223e5c012904f0002003424a82de801b009c00690550b9603b40019053098607bc0468dbb00223e5c012904f002a003482a85cb01da000c82984c303de00a47f3803b002e010482d82e7209636fc0da8eb4802f414400b817f0595005e001905307ce48e4903905501da00247e8805f002e515477d404187d214e49d1403b801a41542e580ed0006414c3f290fe805300247e88101004a413c00690550b9603b40019053098607bc27387e50fce47bc3b88b3102b240c410e851f069a41441dd8e73026e4132012c01500223e5c00690550b96000c82984c303de00247e883e5092e00c477d8029000e012c1fd80ed09c61f943f387c30ee2101410c812b036a23e45b04015801a41542e5800320a600948288015209e00c42398efa804b11540128015209d0096001905307ce003482a85cb01da130c24b803109c63bec3f28017240e017a00ac45500223e5c00690550b9603b40f7800108ea02743b787e5002a086200bc0c1001900560da803b1ce1003682b801520a2003422c9054801b00247e89057002e3bec01e80e500ea1cb43f49239009a0054828905500223e5c02b80251fce07b40064025a0ae01340088f9700ae023c82a80250086066400a90510006414c26083e700123f4400b8efb007a039403a8723239210ec364872d0fd248e4033808d00023924725800d03d60914802904d022a46f42fc836920b620ec30e803704761c24082810712c213d2006c08f0006414c2608067011a0034825806d09c9005e0268043004a005482880091fa20004038845320aa00447cb8017008206d40db8e71200a1254101800320a616f42e2856b09ae1d34029828c802f156c00b404180223e5c82a80ed009a114c02880710086000c829801520a20f9c2608067011a0164802820300b6135c82d806120960a6c82c8bc9240e0102030c2e701dd016e04780ed00e2000c82983e70982019c046800101b20b843a187d10876024414d80ef20950166000817f00a202ac82a80091fa23f9c08080710006414c24a805b00b2014a02dcbc90f9247341db81a080b31d5c82640538006414c1f38067011a416c14d837d2095004600480111fa1013600190530086413c029804d0fc6415407687f080a7413c0019053002a414426080091fa2172482a80ed092e00c42718efb0fc61f9c90d87710f523e5c47c81b502fe0f347f3404d8006414c82a80459c060edc1ea4043802a41440019053001201147e8402580860092022c51f0a6a215c02d8fe6808711540019053002a41441f384c100123f44000847520aa3bec82c80ed007a01d40498723239210ec051834e804b0054827845520a24164049800320a6415424b80ed00123f440008025106602b2012c49700960f9c3f287c30bfe101a00ac20d0006414c04680091fa23b14298904f00960f9482a80ed0972125c00a845508e63bec82c80311d164b742e487230c061cc43df903500f64014948810303d6067c95683db0572411200ac0090a623b14269844b07e600546b78052802b14c4269844b07e646ec001801500860eac2de4015804a14c4269844b07e6008c00080091d8a15a40328e2b222e16fc054819304063e5c464801480871bcc1384025a37614c4269844b00123b1400184fb00a615a436784ad0de61b9a001c0091fa2011480e80031f2e00460de806e8007000c82a8045203a013482b85cb097a03b424a801100861cf2008c00320aa)) (q (ReplayFast.packedGroup 6 0x10c41b87ab00e9014e02d80bb00a6206c41c86e480a701cc453805300de016c02f83bb003617ac7f0878100b602ec046808b2396047483e405380b6017c1dd801b00e6229c36e80850112023404580790bbe1a1c346868f00a620dc3cc87ab0ffe01ec359803f1fc201b412c8023075e15cc45f83a1066e020414488b88103001c465407b81160e6c488407980b6017c1dd801b00e6229c046808b0cae199c03c89b500f620dc021407b8112022c3d5839f122101e602d805f07760dba039c08d0116430432e88b480bf45e402f406f8cb6258a032c1af1dd2246202fc06300be20da031c05b00c302ec372405f8f56001c03c405b800e01bc02d805f000e220a02fc06500b6018c45081bf0ece44bc02f8073110e269c2af889680b7018c003805f00c201ec020805b0e021d942aa88e326ee231a03dc05f0732018c032808100f6157c8ac831b0cc2002434e839d253e265a040c05f269601940df80810ec648c477488e6810301940df87690f761d9c897821307664cca03dd34b11e50196030806510bd01e645e8ee9120501d61cf891880e74d2c02f406f80be01848bc8089010e21a445e89031dd21ebc3b481c10abe24aa031c56500bf018443e9179127a017c4d181bf0ec648c4031891c80c301bc458806100df45e42b2807300de0e1c044808d010e39d47d2807b201d01ce03783b1028602240468087202601ec7d5406f80de0f449a583b101120e64806406f80f201cc043808b00de3e74043808b00ea0ec2037c1c700de01ee0e9807a80e701e4358808724ba4a2415a92fd00e615f412986d10d9e2ba445380811f5e3e6430f8fa8810301cc2c7925d00f707448b4407980f20ad403c870b0efd01e6044808b20161c04358868905860224045900900f2172c0eb8ff680f3228432e899e80eb0e247cd4073a5764bfc874406f85864664046808b1bf6397c41388d51cc501b63a882c280bf017c00289ae80c73ba403140658cba21da031c00711b9018632e89c080bf19644e0405d89de15ba02dc1bf10c5016673e82a30e95015e28f892f0b4a167c5304053809e1b82008c04f0dc9003e380929704e2003c0084051a5460caa019cfe1006501361c182fc809305d4024404b902621342fd910c808b13dc097934b008a4a5c30782590096013456f404b8176052c41b879924da30d432e8aaa808b0d9c022860704b20fec9a5813f0dd6012c028804d0176506c32e8c34809b4d2c09c4045a69604fc7f0917906ce1064025804506060132028caab13a60574569404d8c161a7435591791fc24d2c09f86850d021bcc95980d304e6317c0cb82b280971e1c6884045808a28b45098a310d8602ec9c14045808a012c61b931d1859012e09386c304d24b3c021838c808b322c98e8c7c8087013c93040418cee2a1a01ecab30cba31aa018c55f18da039c6188007168600c45e186c1007a31a432186df106e1e6498a938d069500f60038331168500c6073803108a2250a018c55f18da013c0738c3118d2152462a8329086a00a61c2909c804f088c00440218d9e1c043739297059211bc1f4855504e209747f0401f870a39ea009c49504cd00462f586cf0c164a5c3808449052a09c2002c0111c2e007c7f085eb252e11bc002869f052618e2002c045000a162470b87050bba16cc13c837507a5004600285890052004c008857f0b6616d41ba870507a61a12008d2df0021007e0028589008a1c142ee85b30fb1004e27c8f8e802300142c48029008a4f3c9274005805200141c98012800b001434e86090052156c2b1911f22a2182c34d8f8f0aca010400880450d66007c09f80071c02064c94d8e0b00e5007e01491790036159469c4005a2f2001401480138aca0082002c041000a004c34a841e800b1acc008854f0052158c2ad8f8f000a01040228609223e001c3058565071638040c9929b22a21abc08b8072800b15942b1813f005215940208045003e001494d8193072600861c2813c803f062c0bb86a300521acc355855b0ac6007c71885eb0a9e0b9413e80410022008405d8f252142429484e90951fda130c291853e8043062c090855b0052158c0d282590a9e15949bc8021212635346b08d1501a211ec84b40218aca158c021804104fd00162ad80290ac6007c0d282590d461acc3558e310bd6153c172827d0bde17b42ef8f8f0aca01040228021006200dc44e801b05ae044c01e804302da00141a38a7114be28fc013847b07fa42ea021c00716cd00f601e8ce119ee28c42048be4807b05b40028347147e281c52983fd06360bd2018c5eb05ca024c01881a70dca20dc3cc8007071e024c19a88f1067a22ec4334031811e2574002887e80431aac2f585ef0bda3e3c010832d006d008608f889d03020bfa00fd3c50aca158c09f802900ba04a402b85ed0ac6156c3fe83fb003e17ac2a782e50bde15940208011008a1c142ee86f70042222c01e803102be06c40ae80e1186d008e965860a8043008c00e802104da04d40a440418ac600a435980410c16183c35186ab0d3a01442ad8e3080830a8470b403187862de2008c56300524f74382867d0d0a45e426b8011006216dc2a183d3027e1f6428b808f00810046382867d09ae00a42ac80110fb100c638285d50061010600d804a806319f48bc80070d6602d409f820907520fe2014c04509b6) (ReplayFast.packedGroup 6 0x4a2a01ec01b00ae0194659805b007a2f3c2b28cb11842012c02f40658776006c033805b00ca0d3433083b1073245642b2855522122c3c9418b0280cb006c9a580670036016c1cc807517fe159c96a855f0aaa0114601806517d9019e033855f0035019e00d800f00b6019c00d8d4b00ea361c2b38555008a1fe46b440758aca006a033c03d0116006a01ed34b0037016c02b8077003600f432e8057158601dc0278231002221043de83bd01d6226c41a90e322da07bc0c182e7007a19b4036403d80ee004442087bd106a438c41e87d3106e1eac3cc804f069a1aec02b803d036a32d46308b1304620ef40c1916d03de0c1418384cb000e019c0d782cf24d901be936831d0121019e1cd839f0d1e0c9c19281a10ec21d7c403806f00ea19c4033862280c7498442087bd106a438c41b87ab13424b94118916d077a060c0f982eb01d6132c2204057932a00f2021d41b0a1d00f60218057007a018c021834280af159401e405388020112021c093078a023c04b8011013209a402180530022015c41b409980861dd204bc04f011e024c8bc8a1b04464a2a047c03d000e023c003917916a6016c01e83c5002220d4420865f21c61ef45b78593077e4c948b640938ab600f2048c8410f7a20dc3d583bf077a21d41cd408f800a2e6a045c00f1801018e0028d9480af06a46234043800a00f602b8007007a016c02089ed0116010c0228551217a2e2a021c03d000e015c02d808b008227b40218b7d217a151c5c54043807a001c02b8043166a016c02087f90aaa2e2a02bc08b007a003c02b8a591b0e4d2c600805b245e0af409582250a92352a02bc03d2696015c3cc87b70f2e1e84871805b01161984031831b0d8e45249798fcd22460efc1de8355099607d417680eb00d9018e0458bff228e27fa02bc03d00b6015c4ff80630c022f04406808e80af00f402d93330c02015c4d3808f8abe15541cc809909b2429202bc03d0aaa0e6404c80572149022e01e855f22f24a2c8bc8043179e45e450d800716a604ac01e927500bf15546524043a69600f68bc803d196e45e40038b5314364c749458cb50176196c32c8c9319661524228835302ca096402f403da2f2001c021804114ae363400d801104d200f2021c04318c219745584043800e010c4f68b9f042602ec118805a8087010c12c926d0f321edc045914714bd022e936879f10820182021c04300ef366c32e8b148087004c13380430bee0dec7f080bb008a022c02d83c7108205cc1188167286a1ef44388a5b077a083c10a866905ce199403b4043878a023c4388a590cc2016c32c8042811f09a40084053a63a352a00fc6f10626014c00d80bb003d014e35886b31181011e2d084ef10250116022800f025d0116023834d000e014c32e804514f9014e02281ae808f0f141ca40438d76004441a90e3106e1e64027926d22da4b940c1804304b60b6a01dc041004e298a011c803253a13440eb925a8043284432e89d0801f003c38080050042155404885a30b9d008606a802106f1003e2aa8567013a0c4c00387010d66008c374800f053e1b9c1ff803b227a0cec5ae83a880771c0404e800f053e1b9c34e86090d3e00ec011934b062a0c4c0038005012e0474049941d237a3edc40f8192801f027401d938b061e4d2c007829107320ab201dc70105420a944ba4023813a0c4c9a583b10e024f6434e809d0c160a84007816b00460014858803b0575008e9c5809d061e4d2c007829100461bb42b3809d06261c04011829f0dce1a7c18a8005008e024c7db81c91215011e04e831326961c04011829f01361b9c34d82a1062a1b7400285f700a6023c023409b83f6502a047c6b3011e075c18b4053813a0a849a583130dba00142fb80530762011a011c023013a0c4c9a583b080470e640114047885a026a011d38b0e021b9c34e80230abe011c04f85272119027e0028007271602749a5842d0e021b9c34e80230c12182c150855f008e159c436869f062a1b742fb80ab013e064c0a9941d0135027e8de8587013700ec15d809a808f159c015809d0e021b9c34e860b0542182434f911f013e0f4c02384871c9d011e04e87010dce1a7430582a1085a4d2c0078313000a011c0bd908a813f0584105810f03250276380868480af015c497828114a9026e7d68f31093a42da04bc11d0e2d02563cc880c81270ee496f85868123031c06585c4811b19a40c1408b80225042044c5cd0ad101e6979914909960c6c3de879f0e3e0ef41df9333224603ac0f78078810f2c2432e8d7e80a7055407a82df0c1d014619993a100a2004441b87990bd6014c12c83370d224a8c3f6929707f6066a028c5eb00a2253c199405180a2001c0088005008220dc3f68087252e17ac01181af01120ba4333884308de3782044c65b16d9021e5cb8b89094a4482042c2851895020693388a28087010c11f407b80864ab203cc0431dd901de021874280eb010c03b407380861d02037c0430cdd01b602191f480d74254317909c80970c8436384ed0b4a012c3a3406588020bc45fb4063a66601aa02fc6e1106e1e64031833d029e017a031c6e1106e1e649368a0d263a311a02fc0bb0dc220dc3cc926d18c2196c61e405b962e19746ce4053a0da04a2021c0430cb2014c41b806280a7001c3d580648087016c02f83bb0036014c044808b138a))) (q (q (ReplayFast.packedGroup 6 0x13c1c28fd68043007c1e28011106e1e6412c8121067a089a00fc04d00190076141853a8017008400e865d0016167401c8015078a004441a90e322da2c9a00ec039002a2c8c01c8015000e06bc8bc8cc318e2059c6d9400b801a15240058039002a1902005c00d078a002c011802d0836004441a8599003e00a42f9801d27fa012400d401d8bbe00e41e28011106a001c00a89b7176210cc00e8b5d003500a60068035078a147c011802d081a104200fc00d006a0f14005851f004600b42068411001600e400a800d004600b420d8035078a00444898c7318e210cc5ae801b00ca00c2005c039078a004441a90e3002a012c28f8035005a504c022843500160f141c2909a8017003401a83c5004600b420d840d0b32004441e87b307f6011402780390a3e10d4752880b08da002c0388015003e089427c8b5d088e507444c805b006e094424383d3070a0a9a00fc023001a00d41e2802d081a26fc36b869b0076199c959840301a600a438285cf243a007a014c035078a1b6401c8045002a015c0148435030635f2014c3c5009e00a202bc3c50dae1b6401c8015010e36bc1748da08077005401c800d006a0f14011802d081a26fc36b86d9002220d487188910076021c025cdaf0e8e368201dc035078a1b6401d8039009e011400a804b213a10d46be86691af5012e1c283c480770f140278385214d00b6016800d016e008c2cc84b5004600342cc87b50d5a1a7c1e280a50aae0a0c159919f258100b612c8039002a0f1400888370f32001c01640398282008e6978039001a0e5c0114039806a1b7409f801b001a0f140089179000e00545b9854902a200ec32d8cc3007231c201dc3c50022005408c8d1a806b15740064033800e005412c802d825a49b49a240218ab6003605d802d078a004441b87990fda00ec019825900ba0f1400888370f3200b4019825924da003401d86dd252e0cf40958021027e143c2a98083052d00ce006860f001a00cc09480350dba02240068129006a00cc01d83fb2196006c00888370fda142c275841d1fc2015c36e804b28ea352202ec3fb1d61015e01a803b002220dc3ff800d005a1b749d8867b075e015c32e88b7263a0cec40589e5078204fc1b58553003650f402e4057801a4ec41d7867b005a00d401d8011106e1ffc36e8dab138e4c7419d880b14e60f0409f836b0aa6006c1438d84807700ec9498b0080770044016803b0cba45e49458039189d00ee6898011001a1b7457e9179007600fc0468afa80774a2c01a800910821ef48a38a44806b0014006c3c5001a00d201cc8370f3201ba006c011106e1eac3cc8015005a4dbc096899524da0c74214800d012100d600380cc805b00d4015c02d000e0f1400888410f7a00148bc802b008100b60168005006b001c9a2402d932a00b400381af0cba29e2016c00726ae001c9a986bb000e010400a8e870dc645ec3c18275286a20dc420859d0b5616a400d82150f561ef44c9858f16ba0ef4173802d11a22e3c036918b05a600d2016c6dd049a04fa015c1af0cba27348a38a7a801b00341cd40198b2e1ed400c4015802a0f1400888370cb24dcc330802b000e0dfc18987070f3206bc55b8b1d1bbe49b44ca83810cbe051c12c8aef0aba09842cb8045024a15241b08b0b045e1694a0c402b800e0dfc00888370f32087c0d78ab70246377a013c57f0035007635f8236802b17dc00a8799078a00443308007088619649a2806f156d005641b8060800712d491982428003153c1e28001070a0a2c8b791c3031a1e3a000c3c5000e15240008003005a0074015808104de099c01381ab003600ec2d08056800715241e28011106e1d94000820d0dba0054013859d07be006c01d803900ae1684020800314c604ac0e140578f8a2ec201dc011106e1fb4330803b0b4227945488885160100ee3308011106e1fb43cc86dd0082000c12a89da804f083400083c50a92009a01cc63113b9009e02792e30082009c47d803a802b15241e281690db2013c1338493070a0d2400a83b500fa154c022803900ae14bc0354057878a0004878844d256a3a641ae4039808a1cac1214001878a0004116822b041a00e43308096807308b4000820d045601da000c20d0a9208ac0318085002221043de803900020efc662400180c608341168549002220fc40786dd0ba6013c97184bd0b3a0d348a285ab003613fca1f858f231623a42a9818f030e35240e38611008a13340f384df05c20a3c03980008073004441f880f041a152411686dd0ba6013c97184bd0b3a20f43d9808b228a16ac00d86e916ba13fca1f858f1326462c4748553030e35241f881c700ae011421684cd03ce00dc26f840108da0b8401c807a811708ac008820d0cc221043de83bf159d021600888410f7a022a031cef5009e08ac1168549041a1bdc0ea81c90126198432c8097011e2afc5408085112a2c041d2825b00c5025e58f82751589023e00888370fda013c0474093802221043de808b002220dc3f6804f00ee023e971859d2316006c2d081b322e2068a045c3bf251501de65d82751b4901d60078da080cf0b741fb922480cb20dc41a87ff21c64354326875880932d74024405f9582197465640238dba04ea00fc01f0045016e00f815680af007c197404b9bc24aa46e0403d8b1a006e00d800f00ae019400d803d0abe) (ReplayFast.packedGroup 5 0x9a000d159000101163688000808745e465e403fa2f2017a01dd179251500e68bc83b0806f45e465d4035a2f22d62019d17916ad00c68bc8cc0805f45e45e8400f8002003c5f7865917e500b61cc800080571c040004029a5aa0002012c14d1ab1007e2aa8000802f0c6c36580530bc201a200ad34b0001004e00b8008801b1b0c36280868017159c00040058abe0002001c00f0003000c006800b0006004c19a83390002001432e801f002a00d40168095109a00940198fe11fe64a5a012c669241d004e00380128047014c21f4021886a011200dc581003500762c7801a803301d40194013800a197400940118aca00da002c011005645e4014801d000a00dc01182130016001c0d780670242042c0014011800a008409d8002800b004401080310036000c005858d0032001409f803f06d6460c1bd8033096a17bc12c80550d8600bc5ae859d0dfe21343cc926d07b9001600c8003000a008c0129179005200ac8a387b70f3220341ee40318006004401b8023004a00740058007035e00c409f803f0032460c019831d0bbe1b0c0234031a2f200a401b8023005600c41098066806f0014001400180024d7a01ac001061100ce00082d680630004185402d8002278a015c00114e100a60008ccc804b00046b04023800236a2010c0011385007e0008afe803b00045964019800231da00ac0011571004e0008a8e802300046dc400d809a002e0008d3880072304000c00d0022099c2e68011078a0e1400982ad001a00441338003083610340098001078a0e142cb82831d4a1dec1a24003801a002c0088267078a0e142ae80450b2e152400a828b000500560088013078a0e14156400386c2000a009c00d0022099c1e2838500fa06240bf801303be007400c401382fe0034005801104ce0f141c2807d031213ec2ad801310160b042a4923300e200042ae8061107a1ecc0278045002a0fec23681cd1032008a009c001003e002c8bc801510e624d4109899880030634006800b0022099c1e283850002008420d936d009e004c376821125120b52010c00d0022099c1e283850aba165c0c6802106c20a2c156402180160044133800d0b2e0f141c2855d0006011200fc3c5070a013c814401180220f140278007001645e40068059047100461e2801f002220dc3cc8032803f096400683c5009e007c01080290c12009414c8043044d00a600f832d001a10541e2860704b2004441b879900560cdc18c804f070a39f471480512826002c00f93391f4e00848fe831f067a0114119834d04c6095c8bc85090aae09ac0b1889d1fda00a4814835d0a0207dc03f8240805306f46fe870e8047)) (q (ReplayFast.packedGroup 3 0x2fe4605800f180d000600480290046007c006800b0022001c0008041175a2e3c007c0210b4a00163a38e671335000601180010d3e002400f800b002200140148049001e35c400c804711ee0084009801d004e00e4842400f8b3a16842d28087001e00f400d81951af63e4c62b400f81922c1a004c01f0022001401180090076003c022840b004a350a022c007280600ec32c80490b4a3512012c5a50091008e0118025000201143308b0c804b007c6be4023800a008c60786591831008e012804d00160c6c025802326dd013600388211761012e01482aa80930c6c8a192d105520992023cc0724ea35c2013c7c7236e) (q (ReplayFast.packedGroup 2 0x162d2800f00a600c40108004800f001c02080350066169401080531a7d000600380011042002c004800100a6008c00f80110026006427691210fd61fcc3308a9f21c63b0403c40198cc22c12009c001001600240298023003e003c32c86611615003e0158424800300240148023003e003400580110002) (ReplayFast.packedGroup 1 0x2d002a000c00480290046007c006800b0022000401f8007000a010c01b8017005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31729 : (runProg 6 (evenMask 217) (s31729,get4 s31729 0) p31729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h64 h76 h84 h86 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s31729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,Z7301,(R u1 Z3 1)⟩,⟨(R u71 Z745 71),Z4959,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z5482,Z1726,Z1726⟩,⟨(R u54 Z2573 54),(R Z6200 u31 31),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4118 u127 127),(R (R Z7725 u104 104) u116 116),(R u84 Z186 84)⟩,⟨Z943,(R Z5198 u86 86),Z943,Z943⟩,⟨Z1895,Z5590,Z1895,Z1895⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6576 u31 31),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4368 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5276 u86 86) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5694 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6811,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4604,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u76 Z1426 76),Z5376,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z5809,Z2344,Z2344⟩,⟨Z3506,Z6925,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3821,Z7420,(R u65 Z22 65)⟩,⟨Z787,(R Z4987 u117 117),Z787,Z787⟩,⟨Z1759,(R Z5513 u93 93),Z1759,Z1759⟩,⟨Z2634,Z6268,Z2634,Z2634⟩⟩,⟨⟨Z270,(R Z4227 u86 86),(R (R Z7757 u28 28) u116 116),Z270⟩,⟨(R u84 Z1008 84),(R Z5216 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z5613 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R (R Z4418 u93 93) u127 127),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5298 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z5725,Z2204,Z2204⟩,⟨Z3341,(R (R Z6843 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z621,Z4666,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5838,Z2404,Z2404⟩,⟨Z3572,(R Z6983 u31 31),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7549,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z5011 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R Z5537 u93 93),Z1797,Z1797⟩,⟨Z2669,(R Z6364 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z320 71),Z4272,(R Z7801 u116 116),(R u71 Z320 71)⟩,⟨Z1046,(R Z5238 u86 86),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6741,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4466 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,(R Z5329 u93 93),Z1331,Z1331⟩,⟨Z2241,Z5754,Z2241,Z2241⟩,⟨Z3388,(R Z6864 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4715 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5423 u93 93),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2450 u127 127),Z5980,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3633,Z7062,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4056 u86 86),(R Z7607 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z5035 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,(R (R Z5562 u93 93) u117 117),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6476 u104 104),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4310 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5257 u86 86) u127 127),Z1129,Z1129⟩,⟨(R Z2051 u56 56),Z5670,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6767,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),Z4524,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1378,Z5356,Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R Z5784 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨Z701,(R (R Z4933 u86 86) u117 117),Z701,Z701⟩,⟨Z1659,Z5448,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6064 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R (R Z7165 u104 104) u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R Z7338 u104 104),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4967 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R Z5490 u117 117),Z1739,Z1739⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6216 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4196 u86 86),(R (R (R Z7736 u28 28) u31 31) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z5202 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z5594 u117 117),Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R (R Z6596 u31 31) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4384 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5280 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨Z3317,(R Z6820 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4620 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u76 Z1430 76),(R Z5381 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2377 126),Z5818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z6937 u31 31),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7451 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z4995,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1763,(R (R Z5517 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2655,Z6292,Z2655,Z2655⟩⟩,⟨⟨Z295,(R Z4236 u86 86),(R Z7769 u31 31),Z295⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5222 u86 86) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1959,Z5619,Z1959,Z1959⟩,⟨(R u121 Z2961 121),Z6713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z458,Z4430,Z458,Z458⟩,⟨(R u121 Z1265 121),(R (R Z5303 u86 86) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u44 44),(R Z5734 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,(R Z6848 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z638,(R Z4672 u127 127),Z638,Z638⟩,⟨(R (R Z1547 u86 86) u93 93),Z5401,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨Z2409,(R Z5848 u117 117),Z2409,Z2409⟩,⟨Z3589,(R Z7002 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7577,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5021,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R Z5544 u93 93),Z1808,Z1808⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6410 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4280,(R (R Z7825 u104 104) u116 116),(R u71 Z325 71)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z5242 u86 86),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5645,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6751,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4477,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1339,(R (R Z5339 u93 93) u127 127),Z1339,Z1339⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5761,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3415,(R Z6869 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z681,(R Z4730 u127 127),Z681,Z681⟩,⟨Z1637,(R Z5429 u93 93),Z1637,Z1637⟩,⟨Z2454,Z6004,Z2454,Z2454⟩,⟨Z3644,Z7074,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R Z7621 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z5042,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1837,(R Z5567 u93 93),Z1837,Z1837⟩,⟨Z2836,(R Z6500 u31 31),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5261 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),Z5674,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6773,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4552 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1386,(R Z5362 u127 127),Z1386,Z1386⟩,⟨(R u108 Z2289 108),Z5790,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨Z705,Z4941,Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5460 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6092,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3696,Z7224,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R Z7363 u31 31),(R u1 Z14 1)⟩,⟨Z772,(R (R Z4975 u93 93) u117 117),Z772,Z772⟩,⟨Z1746,(R Z5499 u117 117),Z1746,Z1746⟩,⟨Z2613,Z6236,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4210 u86 86),(R Z7741 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R (R Z5207 u86 86) u127 127),Z969,Z969⟩,⟨(R Z1922 u117 117),Z5599,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6636 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4399 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1217 120),(R Z5286 u86 86),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5707 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4646 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u76 Z1436 76),Z5385,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2386 126),Z5823,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z6941 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R Z7472 u116 116),(R u65 Z31 65)⟩,⟨Z799,Z5000,Z799,Z799⟩,⟨Z1768,(R Z5525 u93 93),Z1768,Z1768⟩,⟨Z2659,(R Z6312 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),(R Z4247 u86 86),(R Z7779 u31 31),(R u7 Z306 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5227 u86 86) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5625,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6718,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4440,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5312 u86 86) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),Z5741,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3373,(R Z6853 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R Z650 u93 93),Z4688,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5407 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2428,(R Z5858 u117 117),Z2428,Z2428⟩,⟨Z3596,Z7019,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R Z5025 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1816,(R Z5549 u93 93),Z1816,Z1816⟩,⟨(R u54 Z2726 54),Z6424,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4289,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R Z5247 u86 86),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5652 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z6756,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,Z4490,Z486,Z486⟩,⟨(R (R Z1363 u28 28) u31 31),Z5343,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 Z2276 108),Z5772,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3425,(R (R Z6876 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z686,(R (R Z4923 u86 86) u93 93),Z686,Z686⟩,⟨Z1643,Z5436,Z1643,Z1643⟩,⟨(R (R Z2478 u46 46) u64 64),Z6030,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,(R Z7097 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4089,(R Z7634 u31 31),Z141⟩,⟨Z917,(R Z5052 u117 117),Z917,Z917⟩,⟨Z1848,(R (R Z5573 u93 93) u117 117),Z1848,Z1848⟩,⟨(R Z2848 u56 56),(R (R Z6536 u28 28) u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5266 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5679 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R Z6783 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4582,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1391,Z5366,Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),Z5796,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,Z6898,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),Z4946,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5468,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6144,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7275,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z7381 u116 116),(R u1 Z18 1)⟩,⟨(R Z780 u12 12),Z4982,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1755,(R (R Z5505 u117 117) u127 127),Z1755,Z1755⟩,⟨Z2620,Z6252,Z2620,Z2620⟩⟩,⟨⟨Z265,(R Z4216 u86 86),(R (R Z7749 u28 28) u104 104),Z265⟩,⟨(R u84 Z1001 84),(R Z5211 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u54 Z1927 54),(R Z5607 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2953 121),(R Z6656 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4407 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5292 u86 86),Z1235,Z1235⟩,⟨(R u108 Z2175 108),Z5718,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,(R (R Z6839 u28 28) u31 31),Z3327,Z3327⟩⟩,⟨⟨Z609,Z4652,Z609,Z609⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5390,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2393 126),(R Z5831 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z6962 u31 31),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7503 u31 31),Z35⟩,⟨Z808,Z5005,Z808,Z808⟩,⟨Z1787,(R (R Z5531 u93 93) u127 127),Z1787,Z1787⟩,⟨(R Z2663 u116 116),(R Z6332 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4259 u93 93),(R Z7795 u31 31),(R u7 Z316 7)⟩,⟨Z1034,(R (R Z5233 u86 86) u93 93),Z1034,Z1034⟩,⟨(R u7 Z1981 7),(R Z5631 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z6729 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z4456 u117 117),Z472,Z472⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5323 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),(R Z5748 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3382,(R Z6858 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4695 u117 117),Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5414 u117 117) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2438,(R (R Z5871 u117 117) u127 127),Z2438,Z2438⟩,⟨Z3616,(R Z7058 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R (R Z7595 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z864,Z5030,Z864,Z864⟩,⟨Z1821,(R Z5554 u93 93),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6456 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4300 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R Z5252 u86 86),Z1088,Z1088⟩,⟨(R Z2024 u104 104),Z5665,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3060 121),Z6761,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4500 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,Z5347,Z1372,Z1372⟩,⟨(R u108 Z2280 108),(R Z5778 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩,⟨⟨Z695,(R Z4928 u86 86),Z695,Z695⟩,⟨Z1654,Z5443,Z1654,Z1654⟩,⟨(R u108 Z2487 108),Z6048,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3663,Z7149,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4108 u117 117),(R Z7654 u31 31),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5194 u86 86) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R (R Z5586 u93 93) u127 127),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6560 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5271 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5686 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6797 u31 31),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4592,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1422 84),Z5371,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,Z5802,Z2334,Z2334⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),Z4953,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5475,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2561 54),Z6184,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3719,(R Z7297 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7302 u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4961,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z5483,Z1729,Z1729⟩,⟨Z2576,Z6204,Z2576,Z2576⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4191 u86 86),(R (R Z7733 u28 28) u31 31),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z945 84),(R Z5199 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6580 u31 31),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4371 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5277 u86 86),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5696,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3303 126),(R Z6813 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4614,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,Z5377,Z1427,Z1427⟩,⟨Z2345,(R Z5810 u127 127),Z2345,Z2345⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R (R Z7444 u28 28) u31 31),(R u65 Z23 65)⟩,⟨Z788,Z4989,Z788,Z788⟩,⟨Z1760,(R Z5514 u93 93),Z1760,Z1760⟩,⟨Z2637,Z6272,Z2637,Z2637⟩⟩,⟨⟨Z271,(R Z4228 u86 86),(R (R (R Z7761 u28 28) u104 104) u116 116),Z271⟩,⟨(R u84 Z1010 84),(R Z5217 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u54 Z1940 54),(R Z5616 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2958 121),(R Z6688 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z446,(R (R Z4420 u93 93) u127 127),Z446,Z446⟩,⟨(R u57 Z1250 57),(R (R Z5299 u86 86) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z5728 u117 117),Z2207,Z2207⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z626,Z4667,Z626,Z626⟩,⟨(R u126 Z1539 126),Z5397,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2406,(R Z5839 u117 117),Z2406,Z2406⟩,⟨Z3574,(R (R Z6992 u28 28) u31 31),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R (R Z7559 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),Z5015,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,(R (R Z5538 u93 93) u117 117),Z1799,Z1799⟩,⟨Z2674,(R Z6368 u31 31),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),Z4274,(R (R Z7810 u104 104) u116 116),(R u71 Z321 71)⟩,⟨Z1049,(R Z5239 u86 86),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),(R Z6743 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4468 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1336,(R Z5333 u93 93),Z1336,Z1336⟩,⟨(R u108 Z2269 108),Z5755,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3390,Z6866,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4716 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z5988,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3635,(R Z7063 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z5036,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1830,(R Z5564 u93 93),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6484,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4311 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5258 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5671 u127 127),Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6770 u31 31),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4531,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,Z5357,Z1379,Z1379⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5785 u117 117) u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩,⟨⟨Z702,(R Z4935 u86 86),Z702,Z702⟩,⟨(R u1 Z1663 1),(R Z5450 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6068 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z7178 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,Z7340,(R u1 Z10 1)⟩,⟨Z754,(R Z4968 u93 93),Z754,Z754⟩,⟨Z1741,Z5494,Z1741,Z1741⟩,⟨(R (R Z2608 u116 116) u118 118),Z6224,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4200 u86 86) u93 93),(R (R Z7738 u28 28) u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z5203 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1919,Z5596,Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z6600 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4386 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5281 u86 86) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5701 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z6821,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4624,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 Z1431 84),Z5382,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),(R Z5819 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z6938,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7455 u31 31),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z4996,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1764,(R Z5521 u93 93),Z1764,Z1764⟩,⟨Z2656,Z6300,Z2656,Z2656⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4237 u86 86) u117 117),(R (R Z7771 u31 31) u104 104),(R Z296 u86 86)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5223 u86 86) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1968,Z5620,Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z6714,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,Z4431,Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5305 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),(R Z5737 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,(R Z6849 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u93 93),Z4676,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1584,(R Z5402 u127 127),Z1584,Z1584⟩,⟨Z2411,(R (R Z5849 u117 117) u127 127),Z2411,Z2411⟩,⟨Z3591,(R Z7003 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5022,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,(R Z5545 u93 93),Z1813,Z1813⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6412 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4283,(R Z7830 u116 116),(R u71 Z326 71)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R Z5243 u86 86) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5646 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6752,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z483,Z4478,Z483,Z483⟩,⟨Z1340,Z5340,Z1340,Z1340⟩,⟨(R u108 Z2273 108),Z5762,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3417,Z6871,Z3417,Z3417⟩⟩,⟨⟨Z683,(R Z4732 u127 127),Z683,Z683⟩,⟨Z1638,Z5431,Z1638,Z1638⟩,⟨Z2463,Z6008,Z2463,Z2463⟩,⟨Z3645,Z7075,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,Z7622,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z5043 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1839 u44 44),(R (R Z5568 u93 93) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2837,Z6512,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5262 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6776,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨Z1388,Z5363,Z1388,Z1388⟩,⟨Z2295,Z5791,Z2295,Z2295⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4943,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5463 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6104,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,(R (R Z7248 u28 28) u31 31),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7364 u31 31),(R u1 Z15 1)⟩,⟨Z774,Z4979,Z774,Z774⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨Z2614,Z6240,Z2614,Z2614⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4212 u86 86),(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5208 u86 86) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u117 117),Z5600,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6644,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4400 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5288 u86 86) u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5713 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3322,(R Z6830 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z593 76),(R Z4648 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5386 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2388 126),(R Z5824 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z6950 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7481 u104 104) u116 116),(R u65 Z32 65)⟩,⟨Z800,(R Z5001 u127 127),Z800,Z800⟩,⟨Z1770,(R Z5526 u93 93),Z1770,Z1770⟩,⟨(R Z2660 u116 116),(R Z6316 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4248 u86 86),(R (R Z7780 u31 31) u116 116),(R u7 Z309 7)⟩,⟨Z1025,(R (R Z5228 u86 86) u93 93),Z1025,Z1025⟩,⟨(R Z1975 u118 118),Z5626,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6722 u31 31),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4442,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1282 u93 93),Z5314,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2221 108),(R Z5742 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3375,(R (R Z6854 u31 31) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u93 93),(R Z4689 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5410,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2429,(R (R Z5859 u117 117) u127 127),Z2429,Z2429⟩,⟨Z3613,(R Z7025 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z5027,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,(R Z5551 u93 93),Z1817,Z1817⟩,⟨(R u54 Z2729 54),Z6428,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4297 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1080 54),(R Z5248 u86 86),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2021 71),Z5656,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z6757,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,Z4493,Z491,Z491⟩,⟨(R (R Z1364 u28 28) u31 31),Z5344,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5773 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3427,(R Z6881 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z687,(R Z4925 u86 86),Z687,Z687⟩,⟨Z1649,Z5437,Z1649,Z1649⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6032,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3656,Z7104,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4100,(R (R Z7643 u28 28) u31 31),(R (R Z162 u12 12) u20 20)⟩,⟨Z928,(R (R Z5053 u117 117) u127 127),Z928,Z928⟩,⟨(R u108 Z1853 108),(R (R Z5576 u93 93) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2850 u56 56),(R Z6544 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4343,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5267 u86 86) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z5680,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3202 126),Z6786,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4584,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1392,Z5367,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z5797,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,(R Z6899 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R Z4948 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5469 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6148,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,(R Z7276 u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,Z7385,(R u65 Z19 65)⟩,⟨Z782,Z4983,Z782,Z782⟩,⟨Z1756,(R Z5508 u127 127),Z1756,Z1756⟩,⟨Z2623,(R Z6256 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z267,(R Z4221 u86 86),(R Z7751 u28 28),Z267⟩,⟨(R u84 Z1002 84),(R Z5212 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,Z5608,Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4408 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5293 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),Z5719,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z612,Z4654,Z612,Z612⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5391,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2394 126),(R Z5833 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,(R Z6972 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7513 u31 31),(R u1 Z36 1)⟩,⟨Z811,Z5007,Z811,Z811⟩,⟨Z1788,(R Z5533 u93 93),Z1788,Z1788⟩,⟨(R Z2664 u116 116),Z6340,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4260 u93 93),Z7797,(R u7 Z317 7)⟩,⟨Z1038,(R Z5235 u86 86),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z6731,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z473,Z4462,Z473,Z473⟩,⟨(R (R Z1312 u28 28) u58 58),Z5325,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2226,(R (R Z5749 u117 117) u127 127),Z2226,Z2226⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4696 u117 117),Z657,Z657⟩,⟨Z1606,(R Z5417 u127 127),Z1606,Z1606⟩,⟨Z2440,Z5964,Z2440,Z2440⟩,⟨Z3618,(R Z7059 u31 31),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R Z7596 u28 28),(R u65 Z70 65)⟩,⟨Z873,Z5031,Z873,Z873⟩,⟨Z1822,(R (R Z5555 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6460 u31 31),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨(R u54 Z1089 54),(R Z5253 u86 86),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2035,Z5666,Z2035,Z2035⟩,⟨(R Z3069 u127 127),(R Z6762 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4506,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R Z5348 u117 117),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5779 u117 117),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z4930 u86 86),Z696,Z696⟩,⟨Z1656,Z5444,Z1656,Z1656⟩,⟨(R u108 Z2493 108),Z6052,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3665,(R Z7153 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4114,Z7672,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z940 u20 20),(R Z5195 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5587,Z1879,Z1879⟩,⟨(R u120 Z2913 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4362,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5272 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5687,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4594,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1423 76),(R Z5372 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2336,(R Z5803 u117 117),Z2336,Z2336⟩,⟨Z3501,(R Z6922 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z4954,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u54 Z2566 54),Z6188,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3722,(R Z7298 u31 31),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4962 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5487 u127 127),Z1734,Z1734⟩,⟨(R u54 Z2579 54),Z6208,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z194,(R Z4192 u86 86),(R (R Z7734 u28 28) u31 31),Z194⟩,⟨(R u84 Z947 84),(R Z5200 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1898,Z5592,Z1898,Z1898⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z6584 u31 31) u104 104),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4374 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1184,(R Z5278 u86 86),Z1184,Z1184⟩,⟨(R u121 Z2126 121),(R Z5697 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6815,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4616,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5378 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2346,(R (R Z5813 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3519,(R Z6927 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R Z7445 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z790 76),Z4991,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1761,(R Z5515 u93 93),Z1761,Z1761⟩,⟨Z2651,(R Z6276 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z291,(R Z4232 u86 86),(R (R Z7766 u28 28) u116 116),Z291⟩,⟨(R u84 Z1013 84),(R (R Z5218 u86 86) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1955,Z5617,Z1955,Z1955⟩,⟨(R u121 Z2959 121),(R Z6704 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z450,Z4422,Z450,Z450⟩,⟨(R u57 Z1253 57),(R Z5301 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2209,(R Z5731 u127 127),Z2209,Z2209⟩,⟨Z3352,(R (R Z6846 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z629,Z4668,Z629,Z629⟩,⟨(R u126 Z1542 126),Z5398,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R Z5842 u127 127),Z2407,Z2407⟩,⟨Z3575,(R Z6995 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z5017 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R (R Z5541 u93 93) u127 127),Z1803,Z1803⟩,⟨Z2680,Z6392,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z4278,(R Z7821 u116 116),(R u71 Z322 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5240 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1993 7),(R Z5642 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z6746 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4472,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1337,(R Z5334 u93 93),Z1337,Z1337⟩,⟨(R u108 Z2270 108),(R Z5757 u117 117),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3412,(R Z6867 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z679,(R (R Z4719 u117 117) u127 127),Z679,Z679⟩,⟨Z1633,(R Z5425 u93 93),Z1633,Z1633⟩,⟨(R Z2452 u127 127),(R Z5992 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3641,(R Z7072 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,Z7615,(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z5037,Z899,Z899⟩,⟨Z1831,(R (R Z5565 u93 93) u127 127),Z1831,Z1831⟩,⟨(R (R u54 Z2795 54) u56 56),Z6492,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4312 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5259 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z5672,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6771,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4540 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1384,(R Z5359 u117 117),Z1384,Z1384⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5788 u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3452,(R Z6891 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z703,(R (R Z4936 u86 86) u127 127),Z703,Z703⟩,⟨(R u1 Z1666 1),Z5452,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7192 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R (R Z7353 u28 28) u31 31),(R u1 Z12 1)⟩,⟨Z758,(R Z4971 u93 93),Z758,Z758⟩,⟨Z1743,(R Z5495 u117 117),Z1743,Z1743⟩,⟨(R Z2611 u118 118),(R Z6228 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4206 u86 86),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z5204 u86 86) u117 117),Z958,Z958⟩,⟨(R Z1920 u117 117),(R Z5597 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6620,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4392 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5284 u86 86) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5703 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z6822,Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4636 u117 117),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5383,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2382 126),Z5821,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,Z6939,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7469 u104 104),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z4997,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,(R Z5522 u93 93),Z1765,Z1765⟩,⟨Z2657,Z6304,Z2657,Z2657⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4239 u86 86) u117 117),(R (R Z7774 u31 31) u116 116),(R Z298 u86 86)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5224 u86 86) u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5621 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z6715,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,Z4434,Z460,Z460⟩,⟨(R u121 Z1271 121),(R (R Z5308 u86 86) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),Z5738,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3359,(R Z6850 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z647,(R Z4680 u117 117),Z647,Z647⟩,⟨Z1585,Z5403,Z1585,Z1585⟩,⟨Z2413,(R Z5853 u117 117),Z2413,Z2413⟩,⟨Z3593,(R Z7006 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R (R Z7588 u28 28) u31 31),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5023,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5546 u93 93),Z1814,Z1814⟩,⟨(R u54 Z2722 54),(R Z6416 u31 31),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z327 71),Z4284,(R (R Z7835 u104 104) u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5245 u86 86),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5648 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,Z4482,Z484,Z484⟩,⟨Z1341,Z5341,Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z5766,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3422,(R Z6872 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z684,(R Z4921 u86 86),Z684,Z684⟩,⟨Z1640,Z5433,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6020,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3647,Z7076,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R Z7624 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z5046 u127 127),Z910,Z910⟩,⟨(R Z1842 u44 44),(R Z5570 u93 93),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2839,(R Z6516 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),Z4334,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5263 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5676 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R Z6777 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z538,Z4562,Z538,Z538⟩,⟨Z1389,Z5364,Z1389,Z1389⟩,⟨Z2310,(R Z5792 u117 117),Z2310,Z2310⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4944,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5465,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R (R Z7255 u28 28) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,(R Z7378 u104 104),(R u1 Z16 1)⟩,⟨Z778,Z4980,Z778,Z778⟩,⟨Z1752,(R Z5502 u127 127),Z1752,Z1752⟩,⟨Z2616,Z6244,Z2616,Z2616⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4213 u86 86),(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R Z5209 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6648 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4404 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5290 u86 86),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2164 108),Z5715,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3323,Z6832,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨(R u84 Z1438 84),Z5388,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2390 126),Z5826,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3551,(R Z6954 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),Z5003,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1773,(R (R Z5528 u93 93) u117 117),Z1773,Z1773⟩,⟨(R Z2661 u116 116),Z6324,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4251 u86 86) u127 127),(R (R (R Z7789 u31 31) u104 104) u116 116),(R u7 Z314 7)⟩,⟨Z1027,(R (R Z5229 u86 86) u93 93),Z1027,Z1027⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5628 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6726 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4448,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z5319,Z1288,Z1288⟩,⟨(R u108 Z2222 108),(R Z5743 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3376,(R Z6855 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z652,(R Z4691 u127 127),Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5411 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2431,(R (R Z5865 u117 117) u127 127),Z2431,Z2431⟩,⟨Z3614,(R Z7028 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R (R Z7592 u28 28) u104 104),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z5028 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5552 u93 93),Z1818,Z1818⟩,⟨Z2735,(R Z6432 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z4298 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5249 u86 86),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5659 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z6758,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,Z4494,Z493,Z493⟩,⟨(R Z1365 u28 28),Z5345,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5774,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3428,Z6882,Z3428,Z3428⟩⟩,⟨⟨Z692,(R Z4926 u86 86),Z692,Z692⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨(R u108 Z2481 108),Z6036,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3658,(R (R Z7128 u28 28) u31 31),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4104,(R (R Z7650 u28 28) u116 116),(R Z163 u12 12)⟩,⟨Z932,(R Z5056 u127 127),Z932,Z932⟩,⟨(R u108 Z1859 108),(R Z5579 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2857 120),(R Z6548 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5268 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5681,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),(R Z6788 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4586 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1393,Z5368,Z1393,Z1393⟩,⟨Z2325,Z5800,Z2325,Z2325⟩,⟨Z3488,Z6900,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z4951 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5472 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),Z6172,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,(R (R Z7285 u104 104) u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z7413 u28 28),(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z4985,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1757,(R Z5509 u93 93),Z1757,Z1757⟩,⟨Z2625,(R Z6260 u31 31),Z2625,Z2625⟩⟩,⟨⟨Z268,(R Z4224 u86 86),(R (R Z7752 u28 28) u116 116),Z268⟩,⟨(R u84 Z1004 84),(R Z5213 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z5611,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4415 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5294 u86 86) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z5721 u117 117),Z2187,Z2187⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z4658 u117 117),Z618,Z618⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5393 u117 117),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2401,(R (R Z5834 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3569,(R Z6973 u31 31),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R (R Z7529 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z5008 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5534 u93 93),Z1790,Z1790⟩,⟨Z2665,Z6348,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z4263,(R Z7798 u104 104),(R u71 Z318 71)⟩,⟨Z1041,(R Z5236 u86 86),Z1041,Z1041⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6732,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z476,Z4463,Z476,Z476⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5327 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2230,(R Z5752 u127 127),Z2230,Z2230⟩,⟨Z3385,(R Z6861 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5418 u93 93),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2448 u127 127),Z5968,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3619,Z7060,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R Z7597 u31 31),(R u65 Z71 65)⟩,⟨Z882,(R Z5032 u117 117),Z882,Z882⟩,⟨Z1824,(R (R Z5558 u93 93) u127 127),Z1824,Z1824⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6468,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4307,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1092 54),(R (R Z5254 u86 86) u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨Z3071,Z6764,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),Z4508,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1374,(R Z5351 u127 127),Z1374,Z1374⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5781,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨Z699,(R Z4931 u86 86),Z699,Z699⟩,⟨Z1657,Z5445,Z1657,Z1657⟩,⟨(R Z2504 u104 104),Z6056,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3666,Z7155,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4115,(R Z7676 u116 116),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z941 u20 20),(R Z5196 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1893,Z5588,Z1893,Z1893⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z6564 u28 28) u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z386 u104 104),Z4364,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1172 71),(R (R Z5273 u86 86) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6809 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4595,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1424,Z5374,Z1424,Z1424⟩,⟨Z2339,(R Z5806 u127 127),Z2339,Z2339⟩,⟨Z3503,(R Z6923 u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),Z4955,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5480 u127 127),Z1723,Z1723⟩,⟨(R u54 Z2567 54),Z6192,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3733,Z7299,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z7323 u31 31),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4964,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨Z2596,Z6212,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4195 u86 86),(R (R Z7735 u28 28) u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z5201 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,Z5593,Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z6592 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4382 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1196,(R Z5279 u86 86),Z1196,Z1196⟩,⟨(R u121 Z2128 121),(R Z5698 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6816 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4618 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u84 Z1429 84),Z5380,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2347,Z5817,Z2347,Z2347⟩,⟨Z3521,(R Z6936 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z791 76),Z4994,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1762,(R Z5516 u93 93),Z1762,Z1762⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u86 86),(R Z4235 u86 86),(R (R Z7768 u28 28) u116 116),(R Z294 u86 86)⟩,⟨(R u84 Z1017 84),(R (R Z5221 u86 86) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z5618,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6708,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z457,Z4427,Z457,Z457⟩,⟨(R u57 Z1254 57),(R (R Z5302 u86 86) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u44 44),Z5733,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,(R Z6847 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4670 u127 127),Z632,Z632⟩,⟨(R u126 Z1545 126),(R Z5399 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2408,(R Z5846 u127 127),Z2408,Z2408⟩,⟨Z3579,(R (R Z6999 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7571,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5543 u93 93),Z1805,Z1805⟩,⟨(R (R Z2689 u20 20) u56 56),Z6400,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4279,Z7822,(R u71 Z324 71)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5241 u86 86),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5643 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z6748,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4474,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1338,(R (R Z5336 u93 93) u117 117),Z1338,Z1338⟩,⟨(R u108 Z2271 108),Z5759,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3413,Z6868,Z3413,Z3413⟩⟩,⟨⟨Z680,(R (R Z4720 u117 117) u127 127),Z680,Z680⟩,⟨Z1635,(R (R Z5427 u93 93) u117 117),Z1635,Z1635⟩,⟨(R Z2453 u127 127),(R Z5996 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3642,(R Z7073 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u93 93),(R Z7618 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R Z5041 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R Z5566 u93 93),Z1834,Z1834⟩,⟨Z2825,(R Z6496 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5260 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),Z5673,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3119 u116 116),Z6772,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z525 76),Z4548,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z5361,Z1385,Z1385⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5789,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3454,(R Z6892 u31 31),Z3454,Z3454⟩⟩,⟨⟨Z704,Z4937,Z704,Z704⟩,⟨(R u1 Z1672 1),(R Z5453 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6080,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3692,(R Z7217 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R Z7356 u28 28),(R u1 Z13 1)⟩,⟨Z768,(R Z4974 u93 93),Z768,Z768⟩,⟨Z1744,(R Z5498 u127 127),Z1744,Z1744⟩,⟨(R (R Z2612 u116 116) u118 118),Z6232,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4208 u86 86),(R (R Z7740 u28 28) u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R Z5206 u86 86),Z961,Z961⟩,⟨(R Z1921 u117 117),Z5598,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6632,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4396 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5285 u86 86),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5704 u117 117) u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3320,Z6823,Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4644,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 Z1435 84),Z5384,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2384 126),(R Z5822 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z6940,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7471,(R u65 Z30 65)⟩,⟨Z798,(R Z4998 u117 117),Z798,Z798⟩,⟨Z1767,(R Z5523 u93 93),Z1767,Z1767⟩,⟨Z2658,Z6308,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4240 u86 86) u117 117),(R (R Z7777 u31 31) u104 104),(R u7 Z304 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5225 u86 86) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5624 u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2964 121),Z6716,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4436,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z5309 u86 86) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2217 108),(R Z5739 u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3372,(R (R Z6851 u31 31) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u93 93),Z4687,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5404 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,(R Z5856 u127 127),Z2423,Z2423⟩,⟨Z3595,(R Z7008 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),Z5024,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R (R Z5547 u93 93) u117 117),Z1815,Z1815⟩,⟨(R u54 Z2723 54),Z6420,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z328 71),Z4286,(R Z7842 u116 116),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5246 u86 86) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6755 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,Z4486,Z485,Z485⟩,⟨Z1355,Z5342,Z1355,Z1355⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5770 u117 117),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3424,(R Z6875 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z685,(R Z4922 u86 86),Z685,Z685⟩,⟨Z1642,Z5435,Z1642,Z1642⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6024 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3649,(R Z7077 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R (R Z7625 u104 104) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u86 86),(R Z5050 u127 127),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u108 Z1846 108),(R Z5572 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2842,Z6524,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5264 u86 86) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5678,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),Z6780,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z545,(R Z4576 u117 117),Z545,Z545⟩,⟨Z1390,Z5365,Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z5794,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,(R Z6896 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4945,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5467,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6136 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7273 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,Z7380,(R u1 Z17 1)⟩,⟨(R Z779 u12 12),Z4981,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1754,(R Z5504 u117 117),Z1754,Z1754⟩,⟨Z2619,Z6248,Z2619,Z2619⟩⟩,⟨⟨Z247,(R Z4215 u86 86),(R Z7748 u28 28),Z247⟩,⟨(R u84 Z999 84),(R Z5210 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z5604 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6652,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4405 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1228 120),(R (R Z5291 u86 86) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2173 108),Z5717,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,(R Z6834 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z602,Z4651,Z602,Z602⟩,⟨(R u76 Z1439 76),(R Z5389 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2391 126),(R Z5827 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,(R Z6961 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7492 u31 31),(R u65 Z34 65)⟩,⟨Z804,Z5004,Z804,Z804⟩,⟨Z1782,(R Z5530 u93 93),Z1782,Z1782⟩,⟨(R Z2662 u116 116),Z6328,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4252 u86 86) u127 127),(R (R Z7794 u31 31) u116 116),(R u7 Z315 7)⟩,⟨Z1032,(R (R (R Z5231 u86 86) u93 93) u117 117),Z1032,Z1032⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6728,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4452,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5321,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),(R Z5746 u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3380,Z6856,Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4692 u127 127),Z653,Z653⟩,⟨(R Z1604 u127 127),(R Z5413 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,(R Z5868 u127 127),Z2434,Z2434⟩,⟨Z3615,(R (R Z7029 u104 104) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨Z859,Z5029,Z859,Z859⟩,⟨Z1819,(R Z5553 u93 93),Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z6440,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4299 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1083 54),(R Z5251 u86 86),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2023 71),(R Z5662 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z6759 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,(R Z4498 u117 117),Z512,Z512⟩,⟨Z1368,Z5346,Z1368,Z1368⟩,⟨(R u108 Z2279 108),(R Z5775 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3430,Z6884,Z3430,Z3430⟩⟩,⟨⟨Z693,(R Z4927 u86 86),Z693,Z693⟩,⟨Z1653,(R Z5439 u117 117),Z1653,Z1653⟩,⟨(R u108 Z2486 108),Z6040,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3661,(R (R Z7135 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4107 u117 117),(R Z7653 u31 31),(R Z164 u20 20)⟩,⟨Z935,(R Z5193 u86 86),Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5582 u93 93) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2858 120),(R (R Z6552 u28 28) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5270 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z5685,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3209 126),(R Z6791 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4590,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1421,(R Z5369 u117 117),Z1421,Z1421⟩,⟨Z2332,(R Z5801 u127 127),Z2332,Z2332⟩,⟨Z3491,(R Z6907 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),(R Z4952 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5473,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6176,Z2560,Z2560⟩,⟨Z3718,Z7295,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7418 u104 104),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),Z4986,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,(R Z5511 u93 93),Z1758,Z1758⟩,⟨Z2632,Z6264,Z2632,Z2632⟩⟩,⟨⟨Z269,(R Z4226 u86 86),(R Z7753 u28 28),Z269⟩,⟨(R u84 Z1007 84),(R Z5215 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u54 Z1936 54),Z5612,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2956 121),(R Z6680 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4416 u93 93),Z436,Z436⟩,⟨(R u57 Z1245 57),(R (R Z5297 u86 86) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R Z5724 u127 127),Z2189,Z2189⟩,⟨Z3339,(R Z6842 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z620,(R Z4659 u117 117),Z620,Z620⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5395,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2402,(R Z5837 u127 127),Z2402,Z2402⟩,⟨Z3570,Z6975,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7532 u31 31),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5535 u93 93),Z1791,Z1791⟩,⟨Z2668,Z6356,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z319 71),Z4266,Z7800,(R u71 Z319 71)⟩,⟨Z1044,(R Z5237 u86 86),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5634 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z6733,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4464,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1320,(R Z5328 u93 93),Z1320,Z1320⟩,⟨Z2233,Z5753,Z2233,Z2233⟩,⟨Z3386,Z6863,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4706 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5421 u93 93),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2449,Z5972,Z2449,Z2449⟩,⟨Z3620,Z7061,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R Z4055 u86 86),(R Z7602 u31 31),Z88⟩,⟨(R Z887 u20 20),Z5034,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z5559 u93 93),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6472,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4308,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u54 Z1095 54),(R Z5256 u86 86),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2048,(R Z5668 u117 117),Z2048,Z2048⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6766,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4510 u127 127),Z519,Z519⟩,⟨Z1375,Z5354,Z1375,Z1375⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5782 u127 127),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨Z700,(R Z4932 u86 86),Z700,Z700⟩,⟨Z1658,Z5447,Z1658,Z1658⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z3670,(R Z7156 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4116,Z7715,(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z942 u20 20),(R Z5197 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,Z5589,Z1894,Z1894⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6572 u31 31),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,(R Z4366 u127 127),Z387,Z387⟩,⟨(R u71 Z1174 71),(R Z5275 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5692 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6810,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4596,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u84 Z1425 84),Z5375,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2342,(R Z5807 u117 117),Z2342,Z2342⟩,⟨Z3505,Z6924,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),Z4958,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z5481,Z1724,Z1724⟩,⟨(R u54 Z2572 54),(R Z6196 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3735,Z7300,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31729 ok31729)
