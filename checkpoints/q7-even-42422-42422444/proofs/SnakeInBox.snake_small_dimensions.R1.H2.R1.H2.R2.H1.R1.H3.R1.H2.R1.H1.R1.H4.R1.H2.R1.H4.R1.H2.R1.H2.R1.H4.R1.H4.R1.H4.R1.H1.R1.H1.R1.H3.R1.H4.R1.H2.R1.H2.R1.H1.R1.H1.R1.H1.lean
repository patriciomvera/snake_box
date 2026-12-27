import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s43068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 108863060230186) (lf 90117)) (node (lf 1302683) (lf 128653061865496) (lf 1302683) (lf 1302683)) (node (lf 34638576148511) (lf 1026920779055136822) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789635) (lf 1130500274499485732) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731907717) (lf 3277145) (lf 9731907717) (lf 9731907717)) (node (lf 12148056197) (lf 475164) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 1103512763341062206) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 125353654517788) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 900814488306401324) (lf 130303739125901) (lf 130303739125901)) (node (lf 13557596300) (lf 15436071014) (lf 13557596300) (lf 13557596300)) (node (lf 2023651) (lf 7010456379322219577356) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 16107233392) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959857203) (lf 900818889976905780) (lf 3959857203) (lf 3959857203)) (node (lf 53332287234073) (lf 1130534357481406472) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 91269531746326) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3522869) (lf 12751339582) (lf 1597573)) (node (lf 123705863954585) (lf 8855464059666025971736) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028256) (lf 981894675969933370) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676933) (lf 1103489671985922086) (lf 15906676933) (lf 15906676933))) (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 13422362652) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489772093574) (lf 123158724870216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 1130522267282505802) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 12080021515) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 900814491930394668) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 9150612001129799385178) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 104463000387596) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507017) (lf 774702701744455704) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387137825643986964) (lf 1080962875072053300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9150593986187843141784) (lf 1130493676355878932) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227913) (lf 7969714100451206758426) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 130856380121176) (lf 1409392645)) (node (lf 2886000675) (lf 864785690750451740) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1053962166686400570) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 138000118448170) (lf 16040911015) (lf 16040911015))) (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (node (lf 1450121) (lf 1026938369496236060) (lf 1450121) (lf 1450121)) (node (lf 119310502125765) (lf 8855491107652069310536) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090831) (lf 82472499068936) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516071190661) (lf 128652189450298) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1080989263351119972) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 6493974571253223391252) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738707987) (lf 7084369463003828371480) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841255) (lf 8412580088802280210486) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101288663) (lf 1103490770423824406) (lf 15101288663) (lf 15101288663)) (node (lf 3178773) (lf 7969849211738563002400) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 1008905279020367900) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715013) (lf 900825487046672448) (lf 55530236715013) (lf 55530236715013)) (node (lf 1974501) (lf 16443277380) (lf 1974501) (lf 1974501))) (node (node (lf 7600842271574581133446) (lf 83572212072472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1053936882281627786) (lf 136347898544156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12175328519692063694858) (lf 136354072559706) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194289) (lf 118756383326216) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615582834835) (lf 1053952273296474184) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460911) (lf 819754096684089396) (lf 12953460911) (lf 12953460911)) (node (lf 119311441649815) (lf 1103473177297993736) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941693) (lf 108861583835156) (lf 1941693) (lf 1941693))) (node (node (lf 2214830101) (lf 8412580072309605793816) (lf 2214830101) (lf 2214830101)) (node (lf 1414164371814629402) (lf 128655075131446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287299617) (lf 1130514567479771162) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 972867685371740196) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3440941) (lf 8781505956480817807402) (lf 155655)) (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 1080963974583681078) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 131948912001052) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1026926276613275712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 134703328395332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 9329164316) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 1053936877918699564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 87970325725196) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 16644104312) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405347) (lf 125356405981236) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509769) (lf 1130493675819008012) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 10066984982) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3359035) (lf 13153992772) (lf 1204363)) (node (lf 123708011454617) (lf 8855473066865280729112) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 109959619084346) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 1130514568285077542) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15503646887) (lf 109959619084316) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 138004682096720) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 100059450884103) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 125355869110316) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 8855491117547673960538) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 130851279847436) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307817394313) (lf 1026904284635299864) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517816152213) (lf 1008906378532044854) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586587) (lf 1103490770289606676) (lf 6107586587) (lf 6107586587)) (node (lf 3178765) (lf 118757591285786) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 8781532989073698357310) (lf 4630683653)) (node (lf 11476967587) (lf 981879282806915100) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 125352782102586) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 16845766704) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 1053965465221333020) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502125705) (lf 123159664394326) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411994799) (lf 87970057289736) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 810731505810817156) (lf 900825483422728203) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737416605713) (lf 1053936879261270060) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 9150666050922397696102) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130777) (lf 7305631310497920057364) (lf 16712130777) (lf 16712130777))) (node (node (lf 120407194820755) (lf 8633895965198249279512) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 864791192469504054) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101255839) (lf 1103500666028621846) (lf 15101255839) (lf 15101255839)) (node (lf 3162391) (lf 7010555471708161441828) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 10773348927599370608674) (lf 98964502642716) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490495683) (lf 125357211287616) (lf 13490495683) (lf 13490495683)) (node (lf 1974473) (lf 16845979722) (lf 1974473) (lf 1974473))) (node (node (lf 3288473613) (lf 10201686040) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 128657893703776) (lf 15772278987) (lf 15772278987)) (node (lf 974947) (lf 855758701360300040) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 109959619084299) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686289) (lf 963869282075623476) (lf 11879686289) (lf 11879686289)) (node (lf 16577650887) (lf 1130500272620437512) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563640382) (lf 7305766418486741418004) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 864774699795087384) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 8412679167994082541622) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 1130496975696117792) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195173) (lf 104464745218086) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 118759067680816) (lf 286739)) (node (lf 53328528777241) (lf 963853891597418520) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935550638) (lf 981890277923356730) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 134701180911652) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3457381) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 12885426204) (lf 56628540137507) (lf 56628540137507)) (node (lf 118211393167559) (lf 1035933475868033088) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726117) (lf 1130534361507938372) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 1812127763) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 9150621006130030886998) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 10330573015638421454868) (lf 1106046) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043033) (lf 1130500272888872972) (lf 136903762043033) (lf 136903762043033)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3522875) (lf 13288210502) (lf 1597587)) (node (lf 1008911880453079192) (lf 9150638986443679940632) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305052832) (lf 15301640250) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13208400242012121219142) (lf 1130534359494672422) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11610988677) (lf 3441009) (lf 11610988677) (lf 11610988677)) (node (lf 11208532105) (lf 15301640220) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 8486466154184659615816) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 5903588682303826657288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465171) (lf 12214255627) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 136350985551916) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1117012562812010586) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 972854491232206860) (lf 16712130791) (lf 16712130791))) (node (node (lf 972861642219094152) (lf 83571339657240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098977826827436180) (lf 1080963973643714614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698569883) (lf 1130493676490096662) (lf 14698569883) (lf 14698569883)) (node (lf 3293453) (lf 91270202834976) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 7969903271426765963326) (lf 11074084997)) (node (lf 12013854883) (lf 1080958476085461020) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 126452293746746) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 1130514568956166192) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433739) (lf 3219847) (lf 1433739) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 1035953265466703900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 131955757547606) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913600174) (lf 93467615510536) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447000599) (lf 12886040640) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215908654132681342992) (lf 819754092120686644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 1117024657439916144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105595) (lf 7010510426915794632724) (lf 2105595) (lf 2105595))) (node (node (lf 981871590588432522) (lf 10201022488) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1107989974220161190) (lf 8633977046484216512566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008926177661403294) (lf 1130493676758532122) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3293463) (lf 11006509092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 12214255644) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 136352327729216) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 16443621486) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 1116976279532273688) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 819749694074175532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206509461699) (lf 126459138850916) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 7969885227341442498568) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 14362435670) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833297) (lf 98964502691892) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1103489669972656136) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 7969885233938512265236) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 8633977029991542095896) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 8486484158687564480566) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 1130511269347491872) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 11140726822) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 7969885249331675054128) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 8855446045267516456984) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015575691422) (lf 1080969471201902650) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 1130500274633703462) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3408231) (lf 614411) (lf 614411)) (node (lf 10847144912192639614982) (lf 1035933474257109020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023109831) (lf 1080969472141819968) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177901) (lf 1103500669249847366) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 98965375107124) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 864785694911365164) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 8486511200076538052698) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 7969759128750899150860) (lf 2007221) (lf 2007221))) (node (node (lf 84122774184073) (lf 1117015861950873696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 8265123228703135580212) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 1130512367516958732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3547567) (lf 87971265249306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3375425) (lf 118760812511306) (lf 872488965)) (node (lf 1335331) (lf 1116976278928293912) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 16643981370) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911075) (lf 1130507971483648042) (lf 16040911075) (lf 16040911075))) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 1368201) (lf 16643981340) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 8634103157169387765832) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 5903624711100845686792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10182728842672787832836) (lf 475143) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 12470404365078690807826) (lf 1080987064327864416) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 7010456383720266088468) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437673631771) (lf 9150359763266782461976) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 105565330604086) (lf 34638307581975) (lf 34638307581975)) (node (lf 794715) (lf 16442900502) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 108862389141536) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 864790088797028380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 131949851967546) (lf 15235375299) (lf 15235375299)) (node (lf 1974503) (lf 1130522265537675312) (lf 1974503) (lf 1974503))) (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 1080990361923141660) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829979639883) (lf 125358956118106) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856716849) (lf 107761266884616) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546404981246148614) (lf 1026930675263766600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11216124835161333678096) (lf 7896026217641687826484) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564384967) (lf 1130488177992351752) (lf 14564384967) (lf 14564384967)) (node (lf 2105581) (lf 7010555462912068419604) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 1116976278525132824) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119861130412190) (lf 16442933274) (lf 119861130412190) (lf 119861130412190)) (node (lf 3244315) (lf 8781505953182282924068) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760533807327459983364) (lf 3342675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436579) (lf 1116992771199516700) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 8855401031261475225664) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630361895557480490) (lf 1130514569895690302) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9731940489) (lf 1105948) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511147) (lf 8264961094718503436332) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624713357) (lf 15301853284) (lf 13624713357) (lf 13624713357)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 15301927012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607889) (lf 8486367063997741006900) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 1130514566271811592) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 6125012669280108625942) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 981884782781349942) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913024035) (lf 1130534359092019232) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 8781505954281794551846) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 11409162282) (lf 155653)) (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 8855473083357955145782) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 16443015204) (lf 15369789603) (lf 15369789603))) (node (node (lf 10268778629) (lf 3178845) (lf 10268778629) (lf 10268778629)) (node (lf 15369412773) (lf 119852807700508) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 8634085138372831739968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 1130534361105285182) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 126453166161948) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 11543199788) (lf 97318390243469) (lf 97318390243469)) (node (lf 15839346828) (lf 131957099724906) (lf 15839346828) (lf 15839346828)) (node (lf 2023635) (lf 7231817308207136849932) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 16107044875) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 117659824472116) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 1103464381473275916) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 104463671476246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 3359031) (lf 118760007204926) (lf 1204359)) (node (lf 123708011454623) (lf 9150611964845915668504) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047604256) (lf 1035937872303685690) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 1008916274136809500) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 125357748158536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 12080734260) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 117659287601196) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 8634112174264247173210) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 108861046964236) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 819738698689249304) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347742228) (lf 900819985864540214) (lf 169328347742228) (lf 169328347742228)) (node (lf 1117015867454455960) (lf 1130494775867523092) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260681) (lf 91269800181786) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7305793463174249873470) (lf 2483134469)) (node (lf 3422871587) (lf 900814488306286620) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 1080983764853276730) (lf 5570601027) (lf 5570601027)) (node (lf 16577781959) (lf 1130522265135022122) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 1035947767908483100) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512069) (lf 1053952272424058952) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090799) (lf 7969669054559328321544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810731505810817156) (lf 131950724382778) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715651750) (lf 1035922480751755308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 8855491124144743727206) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 87970862596116) (lf 25233924214) (lf 25233924214))) (node (node (lf 85231410240267290920763402) (lf 100065759117336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101288655) (lf 1130512368188047382) (lf 15101288655) (lf 15101288655)) (node (lf 3195157) (lf 91270471270436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 1035926877187244060) (lf 55528357404677) (lf 55528357404677)) (node (lf 1459205866317692932) (lf 117660629778496) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2040037) (lf 16443293766) (lf 2040037) (lf 2040037))) (node (node (lf 1187857) (lf 864774695634010119) (lf 1187857) (lf 1187857)) (node (lf 1053937981793255562) (lf 6715425585324827770924) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233317385788735498) (lf 14630764634) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177905) (lf 130851011411976) (lf 16175177905) (lf 16175177905))) (node (node (lf 118207768879251) (lf 1080973870792310856) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686383) (lf 864790088797077556) (lf 16174686383) (lf 16174686383)) (node (lf 14430134471) (lf 1130494775062216712) (lf 14430134471) (lf 14430134471)) (node (lf 1153058959936815292) (lf 9932767252) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 2214830093) (lf 8633941001194523066392) (lf 2214830093) (lf 2214830093)) (node (lf 1414164371814563866) (lf 131953610063926) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821465) (lf 137999044706330) (lf 17248821465) (lf 17248821465)) (node (lf 3277089) (lf 1071946878650286116) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286727) (lf 3457325) (lf 104465416306736) (lf 286727)) (node (lf 35736342749209) (lf 8412679151501408124952) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691372719) (lf 1116992771602710582) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442819) (lf 1103490771363348516) (lf 15772442819) (lf 15772442819))) (node (node (lf 110511187435657) (lf 3375461) (lf 110511187435657) (lf 110511187435657)) (node (lf 125906229436549) (lf 136347495383068) (lf 125906229436549) (lf 125906229436549)) (node (lf 113812943986883) (lf 8634112159970596012096) (lf 113812943986883) (lf 113812943986883)) (node (lf 9224435015574619766954) (lf 138001863278660) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812111379) (lf 900814492802809900) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 1080958476085575724) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 16107159664) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 7010483400919983849484) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233365) (lf 16643981323) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930391) (lf 1103473177566429196) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 118757322850326) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3391803) (lf 118760409858116) (lf 1335435)) (node (lf 123708011454609) (lf 9150620972045170425880) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 14362001466) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 137999850012710) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127005875364007) (lf 14362001436) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897103) (lf 1130534362850115672) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 100064618299446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 126455380754476) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 9150639022727563657306) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 7969849200743446724620) (lf 7986798679) (lf 7986798679))) (node (node (lf 720660063086346376) (lf 1035911484024258584) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996881045) (lf 1026920777309962294) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107521051) (lf 1103500665894404116) (lf 6107521051) (lf 6107521051)) (node (lf 3195149) (lf 130852219371546) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 891817185193279550) (lf 4630814725)) (node (lf 12013838499) (lf 1008900880973791260) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1053968763756265530) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1103486374122078256) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 1080987063388209180) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490512009) (lf 125358687682646) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913796814) (lf 90169080578056) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 98966046916740) (lf 12885426183) (lf 98966046916740) (lf 98966046916740)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 1117019159881777254) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 7969714097152671875092) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86871821664394) (lf 9150404799263056248856) (lf 86871821664394) (lf 86871821664394)) (node (lf 135802505322647) (lf 109963377180726) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698602703) (lf 1130522263792844822) (lf 14698602703) (lf 14698602703)) (node (lf 3211543) (lf 7969786163542802956324) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 100059450884124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 126456722931776) (lf 15369543875) (lf 15369543875)) (node (lf 2040009) (lf 2007120) (lf 2040009) (lf 2040009))) (node (node (lf 5435957261) (lf 1008889888475185176) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 8486313016404165951532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 131956428636256) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 7969849198544423469064) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 14362001415) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 981883680853540916) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 16442785800) (lf 14430036119) (lf 14430036119)) (node (lf 210015244697662) (lf 855765298430066708) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 2214846487) (lf 109961363914776) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 8486466144289054965814) (lf 12685058221) (lf 12685058221)) (node (lf 140752589619360) (lf 16442982432) (lf 140752589619360) (lf 140752589619360)) (node (lf 3227941) (lf 107763280150566) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 130853695766576) (lf 548883)) (node (lf 53330676293661) (lf 981868290106933272) (lf 53330676293661) (lf 53330676293661)) (node (lf 105565935550622) (lf 1026926274868150330) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 1103500666968145956) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 106507) (lf 3506533) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 963875879145439260) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 8855491103254022799424) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941739) (lf 1130514570432561222) (lf 1941739) (lf 1941739))) (node (node (lf 5570224147) (lf 1080958477897957420) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486540) (lf 8486367059599694495788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1035945570495938646) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 7969732107153134878732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330573011789929414664) (lf 1032203) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388643) (lf 12080627764) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 16442818572) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 972859988790345750) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3244351) (lf 118760544075846) (lf 1597603)) (node (lf 1008911880453079184) (lf 1053925884144992280) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620231151792) (lf 15435874362) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13208400242012121219110) (lf 1130500274902138922) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774698310208405636) (lf 3457393) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1368229) (lf 15435874332) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 8634058121173113978952) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 76974940848136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29139004497941) (lf 12214951990) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 11543756844) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 9150612004428334268512) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 82473304375316) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134344) (lf 94568200896536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9002857884217955877012) (lf 1116992771199549494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698504347) (lf 1130494776001740822) (lf 14698504347) (lf 14698504347)) (node (lf 3326221) (lf 747685504442744864) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 972881979022901310) (lf 13221568645)) (node (lf 15235080355) (lf 94566456066076) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 1080992560946430010) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 134701986218032) (lf 1892581) (lf 1892581))) (node (node (lf 1695883) (lf 3416479) (lf 1695883) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 1080989262411497500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270217) (lf 136353804124246) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317645164718) (lf 96766150443016) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47832447049751) (lf 1008911876090232839) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333678124) (lf 7084369478396991160372) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14564384979) (lf 1103458883646619656) (lf 14564384979) (lf 14564384979)) (node (lf 2056429) (lf 7969741118750436147220) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236565) (lf 963853888912834584) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161174) (lf 9150485880549023481910) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159933796510) (lf 1130494776270176282) (lf 123159933796510) (lf 123159933796510)) (node (lf 3490073) (lf 118758262374436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1630343) (lf 3162451) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 981884780365135900) (lf 12148056227) (lf 12148056227)) (node (lf 1026930679425286276) (lf 12885934144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 58830516477995) (lf 16846274670) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 94567328481308) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 7084369473998944649260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314800843) (lf 128658162139236) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 8781541966586139164680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7895918115861830975622) (lf 14630871130) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460881) (lf 7379562419573154644020) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 1103490769484300296) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018049) (lf 7969903248337021779988) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112407) (lf 9150485864056349065240) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 8634058111277509328950) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 1130512368859136032) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 118758396592166) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 972874282441506864) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 1008889887871205400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 1116998268757737530) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 16443031590) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155211) (lf 3424615) (lf 1155211) (lf 1155211)) (node (lf 10847144912193109417990) (lf 1053947873035026460) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7896134315035445444742) (lf 1116998269160849472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 1130522267014070342) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 864790093830291508) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 109962706092076) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8634085152666482901082) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 96766418878476) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 123154363039840) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 9150566944242804670516) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905540248) (lf 137998105182220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 7010483408616565243930) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 130855440597066) (lf 1409359877)) (node (lf 2617548835) (lf 810742494416699420) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620096835744) (lf 1032250) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504007367) (lf 1130511270018580522) (lf 15504007367) (lf 15504007367))) (node (node (lf 647179) (lf 3424627) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 1032220) (lf 11879620745) (lf 11879620745)) (node (lf 12101460473106039095364) (lf 8634112164368642523208) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110620845065368920025317422) (lf 81372987424776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182836929063844724740) (lf 475147) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452267) (lf 1026915281496997932) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7231817312605183361044) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029725442067) (lf 810731499703140376) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437512784544503578662) (lf 7896071254737473241142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 745501) (lf 16845553686) (lf 745501) (lf 745501)) (node (lf 3260687) (lf 10738073632) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 972885277557784644) (lf 11074183301)) (node (lf 1351717) (lf 900818886352863260) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 136347898544186) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 1130534360165761072) (lf 2040039) (lf 2040039))) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (node (lf 783720904639398026) (lf 1117021358502264860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979607107) (lf 126458467762266) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317723713616) (lf 108860778528776) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546408279848181766) (lf 1026930675532202056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 8043600170231632674868) (lf 11879702701) (lf 11879702701)) (node (lf 16577667287) (lf 1130491476527284232) (lf 16577667287) (lf 16577667287)) (node (lf 2105533) (lf 7969786154746709934100) (lf 2105533) (lf 2105533))) (node (node (lf 1946378261) (lf 83571339903000) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 16845586458) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 891802891542118436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 100064014286876) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 8486484164185122619456) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407546245347) (lf 134702925742142) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10805715085) (lf 229387) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 8633895976193365557292) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906463885) (lf 128658296356966) (lf 15906463885) (lf 15906463885)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 864790092957876276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106505241) (lf 134699301863432) (lf 48934106505241) (lf 48934106505241)) (node (lf 1157561459784024256) (lf 7305604289999667413014) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1319071) (lf 123155503644696) (lf 1319071) (lf 1319071)) (node (lf 35738356211743) (lf 8634085132875273601078) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 1103473179177041956) (lf 7181459523) (lf 7181459523)) (node (lf 3326247) (lf 96768432144426) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 118758665027626) (lf 286725)) (node (lf 1302679) (lf 136349643374616) (lf 1302679) (lf 1302679)) (node (lf 69823216705583) (lf 1035927978309894198) (lf 69823216705583) (lf 69823216705583)) (node (lf 15772475619) (lf 16845668388) (lf 15772475619) (lf 15772475619))) (node (node (lf 110511187370117) (lf 3342685) (lf 110511187370117) (lf 110511187370117)) (node (lf 15369281669) (lf 123151745237020) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 1008911878103760960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234498250) (lf 1103490773510832196) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 792721505079361672) (lf 131950724382748) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915728511117) (lf 981879282807029804) (lf 103915728511117) (lf 103915728511117)) (node (lf 129755929673868) (lf 136355146301546) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 16107266160) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187603) (lf 119858847760436) (lf 3557187603) (lf 3557187603)) (node (lf 66526426767385) (lf 1130488178260787212) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 107762206408726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3424567) (lf 130854635290686) (lf 1335431)) (node (lf 106113677861009) (lf 1026904286380720152) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926222913568) (lf 1080973869248479290) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740152582149) (lf 3457387) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282355879) (lf 1035937872303685660) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 126457259802696) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 134704670638160) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 98964502642695) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 119858310889516) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 8855473103149164445786) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 9395896332) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307817394325) (lf 900803493189877784) (lf 119307817394325) (lf 119307817394325)) (node (lf 103915996995749) (lf 12214288438) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 16442884116) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 108861986488346) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 882809985938522174) (lf 4630618117)) (node (lf 6644129827) (lf 11543085084) (lf 6644129827) (lf 6644129827)) (node (lf 5033746499) (lf 119855223881786) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 1130534359763107882) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 3424633) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 1026943867054456860) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1080973870188331080) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 5903651732698609958920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83572884127876) (lf 136348770959418) (lf 83572884127876) (lf 83572884127876)) (node (lf 1450033) (lf 8855491092258906521644) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 9150639029324633423974) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 206716307161176) (lf 7010483405318030360596) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590831888008332066826) (lf 7896026202248525037592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 8633941017687197483062) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288607) (lf 1130514567211335702) (lf 15101288607) (lf 15101288607)) (node (lf 3227925) (lf 93469494558756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 1080962874132037660) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940559313576148996) (lf 119859653066816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876169) (lf 16845946950) (lf 1876169) (lf 1876169))) (node (node (lf 1140957193) (lf 10201653272) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 810742494819418156) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 125359358771296) (lf 13893198019) (lf 13893198019)) (node (lf 17248952497) (lf 7231979435594699227144) (lf 17248952497) (lf 17248952497))) (node (node (lf 100615985504407) (lf 109959619084295) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 900818886352912436) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 1130496974085505032) (lf 14430134423) (lf 14430134423)) (node (lf 69826975227967) (lf 118757188632596) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1946329101) (lf 8855301930079440338968) (lf 1946329101) (lf 1946329101)) (node (lf 1414162721943142426) (lf 136351656640566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272225) (lf 1130534358689366042) (lf 15101272225) (lf 15101272225)) (node (lf 3326241) (lf 93469628776486) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 108863462883376) (lf 155659)) (node (lf 53330676293663) (lf 8634040080386325397528) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691372703) (lf 900825483422728250) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442787) (lf 1130512369127571492) (lf 15772442787) (lf 15772442787))) (node (node (lf 13490069641) (lf 3391845) (lf 13490069641) (lf 13490069641)) (node (lf 8412526040113556504708) (lf 8456192028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 8855473088855513284672) (lf 118210990497987) (lf 118210990497987)) (node (lf 9224444022773874507946) (lf 1103500669115629636) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3422724115) (lf 11543863340) (lf 3422724115) (lf 3422724115)) (node (lf 6936768500368374268044) (lf 94566456180780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 16644030584) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 16644137080) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282405043) (lf 128654940913716) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 1130494775330652172) (lf 123709622509721) (lf 123709622509721)) (node (lf 3318163) (lf 130851950936086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3440955) (lf 130855037943876) (lf 1597579)) (node (lf 864779649745617040) (lf 1035911485635477528) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557105825) (lf 14630469690) (lf 106115557105825) (lf 106115557105825)) (node (lf 65428391780391) (lf 1130522264866586662) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 9731940485) (lf 3375473) (lf 9731940485) (lf 9731940485)) (node (lf 8486322024707295297670) (lf 14630469660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 13422805064) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856897071) (lf 5460866824533992112136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 100064886734902) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 128654404042796) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078771728) (lf 1053962168028708954) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798647) (lf 8781505939988143390732) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969714099905612644488) (lf 1053925882802176024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098981675319574692) (lf 1035927976698921014) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 50033349713947) (lf 1130488178931875862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7969849208440028119066) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 7969885257028256448574) (lf 9463472261)) (node (lf 15235063971) (lf 1035922479140667420) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 1080990361923141690) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 1117015860944044060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270277) (lf 126458199326806) (lf 14564270277) (lf 14564270277)) (node (lf 1080995317913796782) (lf 7969732104954111623176) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 98966248267908) (lf 12886007872) (lf 98966248267908) (lf 98966248267908)) (node (lf 62125695672337) (lf 1080958477025542188) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419557713788998) (lf 9150666053121420951658) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056427) (lf 90169885884436) (lf 2056427) (lf 2056427))) (node (node (lf 119857371897994) (lf 819738703521300504) (lf 119857371897994) (lf 119857371897994)) (node (lf 135801968320663) (lf 8043681236124437119030) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698602655) (lf 1130534358420930582) (lf 14698602655) (lf 14698602655)) (node (lf 3227927) (lf 104464611000356) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3260753) (lf 1122439) (lf 1122439)) (node (lf 10773348927598900822020) (lf 864791188308672540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369576645) (lf 128655746220096) (lf 15369576645) (lf 15369576645)) (node (lf 1117024664420122824) (lf 2056272) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 2214731785) (lf 1026904287253135384) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246211) (lf 136354475212896) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 8781505937789120135176) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766673) (lf 1035926877187293236) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650839) (lf 16845438984) (lf 16577650839) (lf 16577650839)) (node (lf 210015244632126) (lf 7969849205141493235732) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 4228128799) (lf 7896107267041817853976) (lf 4228128799) (lf 4228128799)) (node (lf 105565801316524) (lf 9150548930943806783542) (lf 105565801316524) (lf 105565801316524)) (node (lf 1859683) (lf 16845635616) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 108862791794726) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 7969849220534656024624) (lf 548899)) (node (lf 35736342700049) (lf 8412724187497681911832) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565935485086) (lf 1035933474257109050) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542276) (lf 1130534359360454692) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 1008911876090232860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211393151171) (lf 9150639008433912496192) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906726061) (lf 134703462613062) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422773267) (lf 1116987274916986924) (lf 3422773267) (lf 3422773267)) (node (lf 8707709974640019669132) (lf 8633941012189639344172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1080981566769725526) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 91268860657676) (lf 2040053) (lf 2040053))) (node (node (lf 10330573015638421454856) (lf 1138814) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388627) (lf 8412679166894570913844) (lf 12282388627) (lf 12282388627)) (node (lf 123709622395033) (lf 16845471756) (lf 123709622395033) (lf 123709622395033)) (node (lf 3482023) (lf 6125039693076896153626) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 130855172161606) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 9150666008041444212760) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620231151776) (lf 15704342586) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13208400238163494748198) (lf 16443064362) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 11879637129) (lf 15704342556) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 9150566955237920948296) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 7969624018563054534664) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29139004465157) (lf 1008906381149601846) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040468655) (lf 963864886713696300) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 8855473106447699329120) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7969669061156398088212) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490711117960) (lf 7895981166252251250712) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1098981675319459988) (lf 100064014319670) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 792721500716531744) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 1071961172301447230) (lf 10000375941)) (node (lf 12013887651) (lf 819754091852234780) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 1117021358502264890) (lf 15235342531) (lf 15235342531)) (node (lf 16712081639) (lf 138000521101360) (lf 16712081639) (lf 16712081639))) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 125352782102556) (lf 96218878664867) (lf 96218878664867)) (node (lf 972888033719779464) (lf 14362329174) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1076488969238724782) (lf 7969786148149640167432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 1008911878707740736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 7379517383576880857140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 1130480481410842632) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056381) (lf 93468420816916) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236557) (lf 1026904284635545624) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986125593821334) (lf 900819989488533558) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159933730974) (lf 1130496975293464602) (lf 123159933730974) (lf 123159933730974)) (node (lf 3162395) (lf 130852890460196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3195219) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 1008906378532012060) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 8486466149786613104704) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 1130511271360757822) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 98965375057948) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510409228) (lf 7379517379178834346028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314768067) (lf 131956697071716) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 972852292208951304) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 15033491552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174817457) (lf 105565196386356) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1130512367248523272) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952545) (lf 972858889278717972) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805829787) (lf 900803496814116888) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 8855419040162426601526) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 130853024677926) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 107764890763326) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 8486529178191163850776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356162593) (lf 105561572507706) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 16845684774) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269899) (lf 3457383) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 1080969471201902620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 117661166649416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 1130534361642156102) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 900818886352863239) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 8486403088396713525292) (lf 3288719399) (lf 3288719399)) (node (lf 1695943) (lf 8855446081551400173658) (lf 1695943) (lf 1695943)) (node (lf 8523817079) (lf 7010555458514021908492) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929289) (lf 1080992562758418538) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856932) (lf 981883683269722164) (lf 169328347856932) (lf 169328347856932)) (node (lf 1117015867454570648) (lf 1103500665357533196) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178761) (lf 7231844337501482516506) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 14496235600) (lf 2483101701)) (node (lf 2885984291) (lf 819749693805658140) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1008926169741606970) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1130512369530224682) (lf 16577847527) (lf 16577847527))) (node (node (lf 385055) (lf 3506547) (lf 385055) (lf 385055)) (node (lf 1450149) (lf 981902372551442460) (lf 1450149) (lf 1450149)) (node (lf 12101460469257547055112) (lf 8855473093253559795784) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110621361578709332299202606) (lf 7010429355525432049672) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836931262867980292) (lf 1138746) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 8634112148975479734316) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1053967665586847844) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 7305604288900155785236) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578646) (lf 8043645207327418089526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794653) (lf 1130507970141470742) (lf 794653) (lf 794653)) (node (lf 3293455) (lf 118757993938976) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 8781560015069509140550) (lf 13221666949)) (node (lf 55528357404707) (lf 12080021532) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 16443228222) (lf 1892553) (lf 1892553))) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 128651317035036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175256455500754599946) (lf 128657491050586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723713584) (lf 111059801817096) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279781031942) (lf 1035937874518523976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 8412535051706494795828) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384919) (lf 1103472077786349576) (lf 14564384919) (lf 14564384919)) (node (lf 2007277) (lf 104463537258516) (lf 2007277) (lf 2007277))) (node (node (lf 1946378253) (lf 7379562404179991855128) (lf 1946378253) (lf 1946378253)) (node (lf 32439015923739) (lf 125356540198966) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288929) (lf 1130507970409906202) (lf 6510288929) (lf 6510288929)) (node (lf 3178785) (lf 7969885242734605287460) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205143286557491204) (lf 3424599) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611185285) (lf 105557411708956) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 8855419045659984740416) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900334283) (lf 138001460625470) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456909) (lf 1138716) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 819749698637578284) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906414733) (lf 131956831289446) (lf 15906414733) (lf 15906414733)) (node (lf 2007219) (lf 82472767504396) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 15435874315) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 137997836746760) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 6125039690877872898070) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 8855446061760190873654) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 7010555475006696325162) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 130853293113386) (lf 548869)) (node (lf 1564831) (lf 10201579544) (lf 1564831) (lf 1564831)) (node (lf 96111964126363120197550110) (lf 1053942376819408950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1130507971080994852) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490004101) (lf 3318163) (lf 13490004101) (lf 13490004101)) (node (lf 125906229502117) (lf 125351036928028) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 8855464081656258527296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234498218) (lf 1130512371275055172) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 136348770959388) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 1008900880973905964) (lf 130304007577741) (lf 130304007577741)) (node (lf 15839297676) (lf 15704506474) (lf 15839297676) (lf 15839297676)) (node (lf 2056419) (lf 6493974566855176880140) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 16643981319) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959873587) (lf 123157382692916) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1130491476795719692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3252619) (lf 108861718052886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3522871) (lf 108864805060676) (lf 1597575)) (node (lf 123705863905425) (lf 8634112137980363456536) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421873) (lf 1117002666804314170) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 1053952271081603100) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 128656283091016) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 138003205521488) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013756563) (lf 98965375664180) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 123156845821996) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1035947769519194202) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 118756651761676) (lf 8523800663) (lf 8523800663))) (node (node (lf 119307280490633) (lf 10200776728) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996995733) (lf 981884780365168694) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586635) (lf 16845537300) (lf 6107586635) (lf 6107586635)) (node (lf 3326217) (lf 10335420442) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 7969876249829001691198) (lf 2483200005)) (node (lf 11208532131) (lf 963864884028997660) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 1053967664244621370) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 16443113520) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 1035951066443415580) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270279) (lf 119861129461846) (lf 14564270279) (lf 14564270279)) (node (lf 131407411994831) (lf 84671522357256) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 98966248267922) (lf 900825483422728199) (lf 98966248267922) (lf 98966248267922)) (node (lf 62126769446959) (lf 9150638997438796218412) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1053968765098475622) (lf 1761367) (lf 1761367)) (node (lf 25233924184) (lf 7231844334202947633172) (lf 25233924184) (lf 25233924184))) (node (node (lf 85232590957989897410068490) (lf 8412535036313332006936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255887) (lf 137998776270870) (lf 15101255887) (lf 15101255887)) (node (lf 3277077) (lf 7969759141945038684196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 10773132750418740527108) (lf 1116991671687872540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459221259681832964) (lf 123158187999296) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 2040049) (lf 16443326538) (lf 2040049) (lf 2040049))) (node (node (lf 2214731789) (lf 10200743947) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 7379508371979579588652) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 126458870415456) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837104) (lf 7305766411889671651336) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118208171548823) (lf 109960223506504) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460909) (lf 12080070708) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 1103478674856214536) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244697710) (lf 130851816718356) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1302559) (lf 9150449835259330035736) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 12214845494) (lf 12953559221) (lf 12953559221)) (node (lf 17248821409) (lf 1130494776672829472) (lf 17248821409) (lf 17248821409)) (node (lf 3178789) (lf 96768163708966) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 11811815472) (lf 548875)) (node (lf 35736342732825) (lf 8855401009271242670104) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144030826654) (lf 12885426234) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8634112179769926238370) (lf 1130514568150859812) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 13490135177) (lf 3424613) (lf 13490135177) (lf 13490135177)) (node (lf 1368103) (lf 900825483422728220) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 9150620994035402981440) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177963) (lf 1130522266879852612) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 1035922481624170540) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 7379562415175108132908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 1026938371241181270) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7305631306099873546252) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 1032199) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 119311441666201) (lf 1130496974353940492) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326211) (lf 7969876227838769135638) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3473723) (lf 111063962566726) (lf 1335443)) (node (lf 1008894837821472912) (lf 8855491081263790243864) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197630113) (lf 15033172026) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 1103512761730449446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611021453) (lf 3408241) (lf 11611021453) (lf 11611021453)) (node (lf 11879637157) (lf 15033171996) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 5682227753418909384712) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29138736029715) (lf 900819990092513334) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 131952938975276) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 1080983765792981082) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 7969885229540465754124) (lf 7986667575) (lf 7986667575))) (node (node (lf 972865490711134356) (lf 1080947480969052184) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1098981675319574676) (lf 1053942375476838454) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698569931) (lf 1130491477466808342) (lf 14698569931) (lf 14698569931)) (node (lf 3260685) (lf 8781505947684724785178) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 8781541996272953114686) (lf 10000343173)) (node (lf 11476983971) (lf 1053936877918584860) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1117019159478976570) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 1130512369932877872) (lf 16175128805) (lf 16175128805))) (node (node (lf 1302667) (lf 3187075) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 123153758814236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 128657222615126) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855513644349823500462) (lf 91268592222216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 12885426187) (lf 1237015) (lf 1237015)) (node (lf 62126769446929) (lf 1116987274044571692) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419557713788950) (lf 1117021358905032810) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056411) (lf 91269397528596) (lf 2056411) (lf 2056411))) (node (node (lf 119857170497674) (lf 864774695634288664) (lf 119857170497674) (lf 119857170497674)) (node (lf 855784546461073558) (lf 8486403093894271664182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159933796558) (lf 1130491477735243802) (lf 123159933796558) (lf 123159933796558)) (node (lf 3277079) (lf 108862657576996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 10773348927599370608644) (lf 900819985864507420) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13490495621) (lf 131954281152576) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 16443441240) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 1053925885017407512) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 810742499382820908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772377291) (lf 15033417824) (lf 15772377291) (lf 15772377291)) (node (lf 811059) (lf 7969876220142187741192) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 14362001419) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 1080962874132086836) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076770979996205891734) (lf 1130507969201946632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018097) (lf 8781505944386189901844) (lf 17249018097) (lf 17249018097))) (node (node (lf 2080595991) (lf 8265042148516679974936) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 963870384271835190) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (node (lf 3326245) (lf 111061815083046) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 8781505959779352690736) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 8634085116382599184408) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144030826654) (lf 1053947873035026490) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 1130496976098770982) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 352267) (lf 3359079) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 1026926274868150300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 1053947874377547840) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974509) (lf 138001997496390) (lf 1974509) (lf 1974509))) (node (node (lf 5570256915) (lf 94567329153068) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 8855301941074556616748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 1117010363788755030) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 93467883945996) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929301) (lf 1053962168901124186) (lf 88520954929301) (lf 88520954929301)) (node (lf 819754100241744018) (lf 963869284760207412) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930329) (lf 1130507969470382092) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3350935) (lf 13556645962) (lf 1089541)) (node (lf 1008911880453030032) (lf 1080947481909264408) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933595480224) (lf 16107044922) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012120989734) (lf 16845717546) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 1450151) (lf 16107044892) (lf 1450151) (lf 1450151)) (node (lf 48933166948361) (lf 981894678385999944) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 5682263782215928414216) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83417800140907063963435012) (lf 100064618856502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 8634058105779951190060) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1035951068054077536) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 84672327663636) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 8412490000317058220056) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 1130500273559961622) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 104464342564896) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 8781623061066245931070) (lf 11074117765)) (node (lf 15235113123) (lf 98959939239964) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 128651317035066) (lf 14161633475) (lf 14161633475)) (node (lf 16175128777) (lf 1103500667773452336) (lf 16175128777) (lf 16175128777))) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 1053968763756265500) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 104462731952136) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 13422878792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 100067638165556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441748119) (lf 1130485978969063432) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105589) (lf 96766955749396) (lf 2105589) (lf 2105589))) (node (node (lf 2214830107) (lf 1053925882802421784) (lf 2214830107) (lf 2214830107)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123159665295518) (lf 1130500273828397082) (lf 123159665295518) (lf 123159665295518)) (node (lf 3195163) (lf 7969849213937586257956) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9739988966106397196292) (lf 3277139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 1035927976698888220) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655337027) (lf 8634040102376557953088) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098538) (lf 1130512370872401982) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 229383) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 100067101294636) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 136354743648356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 81373255860236) (lf 2056437) (lf 2056437))) (node (node (lf 7896026205551489900678) (lf 15033524320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686353) (lf 8043645206227906461748) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 1103492968507588616) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952513) (lf 8781623037976501747732) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956091) (lf 9150566945342316298294) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024067) (lf 137999447359520) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 7969849215037097885734) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 108864402407486) (lf 1335429)) (node (lf 106113677910169) (lf 8634103130781108699160) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028272) (lf 13422362682) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 1130507971215212582) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3359083) (lf 1400971) (lf 1400971)) (node (lf 11745419427) (lf 105561572507676) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 119860189937736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941677) (lf 138002265931850) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 12080701492) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 8633977040986658373676) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8634103167064992415834) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7969786150348663422988) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394327) (lf 1117021359777448042) (lf 119307817394327) (lf 119307817394327)) (node (lf 169328347856916) (lf 1035926878798266420) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117012018962432152) (lf 1130534357749841932) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 15972810832) (lf 4630585349)) (node (lf 6644080675) (lf 94561892663324) (lf 6644080675) (lf 6644080675)) (node (lf 4765294659) (lf 1035947767908483130) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 1130514568553513002) (lf 16040911047) (lf 16040911047))) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 1351817) (lf 1008923970718318620) (lf 1351817) (lf 1351817)) (node (lf 12101460473106039095304) (lf 1035937873914544200) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507192090855) (lf 7969660047360073564168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 119856096297018) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8855473077860397006892) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7969687075554907602964) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 819738698957897752) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512780695877238806) (lf 8265006136212335362102) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 191321466421276) (lf 1130511268676403222) (lf 191321466421276) (lf 191321466421276)) (node (lf 3326223) (lf 130852622024736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 972886377069412422) (lf 13221798021)) (node (lf 55528894275619) (lf 981883680853491740) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715075) (lf 8633977051981774651456) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175112393) (lf 16845881406) (lf 16175112393) (lf 16175112393))) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438154) (lf 131949851967516) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12175328513094792527882) (lf 131956025983066) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723467824) (lf 9127460872) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 87421443301523) (lf 1053952273028038728) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 8855256909476329340980) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 1130493675550572552) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007229) (lf 107762072190996) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 105563317338136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 126456051843126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510223393) (lf 1130512368456482842) (lf 6510223393) (lf 6510223393)) (node (lf 3211553) (lf 8781541981979301953572) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205143287027277830) (lf 3490135) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369347237) (lf 109955995090972) (lf 15369347237) (lf 15369347237)) (node (lf 56630687948871) (lf 981890280339488832) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962059) (lf 1130522266477199422) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 123154631229468) (lf 10805715081) (lf 10805715081)) (node (lf 103915460059277) (lf 864785690750566444) (lf 103915460059277) (lf 103915460059277)) (node (lf 15839346884) (lf 136354877866086) (lf 15839346884) (lf 15839346884)) (node (lf 2056439) (lf 84671790792716) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 15704612970) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 8486403092794760036404) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1130522262853320712) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 87970996813846) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148527) (lf 1008906380545622070) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 1130496975964553252) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 7969786166841337839658) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p43068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c3a6833905be0bf4161519ba2ca0c843a791671baa38f47208d650a2a1b646928c4d037e463e06187b50f721dfc3c3879d10a645ce8b9807a816b026c00586ff0e0e193410181d11ce639243a9875101f202d48cd86e7231e33f28cfc8bf10a5464e10181d1082a106420d83b706b2203c3bf87b50fe2030c14d9192a33b0bf416f518f894a465419086d91d2e14548c7519b894a02e28ccc7f9110e215a05cd1950dfe1c1c32687530ea21b9c05c51978e9a350c62682c706a94656034806b1c4d02e604b83210e9e1d3405c850f0db2350c6928c4d058e0d54407877f0f6a1fc40619189232706fc6e940b98e9e38ac74b91890a2a464a05ac0f90136129400582031ce63924190874f016a02e407b918f1c563a5c8c491938ff21e3442b8483090e11142a38e9f232314642ec518f840601bc7208e2b1d2e0ce420c80e1076e146414d8e9f0ff211143c688570905463614b918b84720b8a8c4c241052d461e1638c4ca30b1d543a8870b0dfe0f5421d84109c0b01a43a68295224208e4719833905c536563a78b4d8ad6176259fc0530121074604e81d0801739cc19e8e0522aa461400581e708320f1c1548e491b2a0ba40f387530ea21b9c48b86d91b8e07bc8938de2922f1d3459f8b4d1689002e73991851c0a4554898833d00e2461c0fc841508320f1c1548e491b2a106c3a782e90016142448b80e10456175248bc74d122e2444359890e969b1acc5a65187867a1d543a8843b22ad002e04b82e901d2002a8c2ce0522aa44c471b518380ee000c0aa435786ae030a8c0c0a706a245fe3d5881191a220428bbd177018545f645f87cc991b1d3464c8c930d6632328bdc7cd22f322fc3dc51778f7642a40aa4e05856638121abc7bd06ae205e3c68816a2e7001c241400b86421d3c3a68351223e203c005806700d61dfc6da8dc30ffa42f416786711b89459e04a80971ba9459607b80ef1af9381619e809b22ca01c47398207082a106420d83c722ce03848938e051c6e36ec7248ddb064e07bc04a850900ce447c07b8e6c9c0b39248b98e04a2eb026c889517385ce38da8b8c8cf0f91368604d81d3016601546d0516f80ce00f4076818322db01dc88dc0c322361e728b5c8a90fb545a620c81f90875459e3aa8751019203ec88451658e9a093c1715163a16a0d428b0c31d00d2030c88f87b908361e1c20887f5076e0a528afc5470bb144e689c87f0a2bb0cf41ea515b919e1fc28acc8d10fad455e1038414a2ab1d543a9874d06260c5c04f833922a709241715151919e213a8a7c7d7229b23443db514b83f20ccc2158414a2931f7410d5147a2361f72887c70b0dfe01bc03883d5221d45160ff9102a287015c0595141823205c289fc7cf11521fda89ec15500ee44ee3e49139919e1e7289bc7df226b23443e1513391ae22da898c74d2253027c89450a181424282897c78d0ff144b646c88a191a62282895c7f901861e343de41d18e9e0742894c33905bd449e3a79125813a0732891c09d03a14486120829483a304840e8511f86a24476061880f2237233c3da51198e9e1d3407b8351101e1dfc3da80c30a1614348885117840e106288ac2bd0875444e02a80b2a2233a7485e8ea2a21f035406b8418a21b0324885c0cb083122ce46e86dd0f2b1e54459510988761052883c71d0f361da2882c2832175440e3a7906d813a0742413c51d0bb1104e38e906c8823104c06d84108f331e6441350dfa1be20a2129c25104a61c4a880d0e70f371e6c46a50ff82d20f5287ec71f0e8143ee38e876aa1b3436441450f98e8a43de1cf90f59186206e469881aa1e31c648784793918a1e4c41e841e8f371e6c4608744a1e71cac23e854ca1e30e341d750ef8e6a22ea876c71d0e8943ae1268034a1d31e6c41c50e78e521daa872c79b10721082871c421077a20e4411c8d71045207640e84210f2620f2870c8d521bf235c40c50dd86fe0e7a86dc151077922ee3b9874b8e2a1d2a3e9c8bb0de51e5e3cb87d2a1b3235c46050d78f2620941de487b91ae21ea86ad0d10e25434e463881c86cb0de41b280e0a1a300bc018860ea19f0ce416d50cd869e085421250cb88c6005c42288cf0ef9432634984ef09fd431e3b386db218b235446b88aca187027c124833905b943062b58563025542fe1d4811d028542f6050851708a213da85dc71907ce0eb285cc197216f04640a150b58fe242ce467880ea1630fa43b150af819a037411750ad80da03fc0d18090a1572154854c8a90f9d429e24e863b0c861c4a852c0d301b200d2126c24b049a1c4a851c0730a2e126a850c51909ed427e39985cea13b03fc0fb819d0459426e29080e0a133047c2a2509783f6174284ac50b0a59424e07f81f7033a08ba848c0ff00da06a42678090a11f06942d1508d832e422e08c8144846f031c06a8232846308dc0648230a113036c11950878e9a315a842c42d2107040c1bd5081890241fe294907d909e41ee467886684ef04fc13b8034a0f30cd436945d383f608b411787790ec5173e2e980dd0b9d0a2e29e853f0e221bec1d6828b04f200d283bc24f05b541d63a1861720e7230c446c8d3111941c634f8762a0df1c4438182a907a941b63a1876920d72304834c8d711a9419e39187448dbf0d2c36f5065870e0fc41ef5063849e0cdc156506186960bba25dc47d0975) (q (ReplayFast.packedGroup 6 0x80489351d7991a39e28eace790a263a0a881c09d0e9a440a8e9d1c323a307fc20c510385c20b7c01780db2205473e11c82e0a39b1c743a151c79bb60fbc3a691cd08060fc464b87550ea2471c21a51cd83a20fbc8e683f703a202743aa874f0e161bfc3a8874d07a62f140e6c43503ea07328e6c70b0dfe1d341e98c06a39717bc83a51c9a37a10ea8e3c1f5224d07460fe81d0a1ef43dc6ed51c5813a07fc0e651c386820ccc05a51c18d5239ca8dfc38708060f828dec0fb22e9235646b88d521f51f0e3e188d10f3d46ee1c083e1237320a446b88c10e8546be6ea86711bc146b608880b8a32f0d1405a8341232d46a631f86d4a32f14846d7c74d1b5d465618d831d1c2d462629086d0a30b14842ea511381f246ba856c0c9019e444a6d7c6d50cb21b426d6d0ad1b5a07a46d7514583ce37a40f481eb1baa07446da4dcb859e030c8a687fe9a87233c3fe478d8e9e1d3471f90bd1c791e1e45f87f48eff1f84315c8bf0f410f763a7874d0a26145471490bd1c4d02e603380c322f6057205ac00b1ce6392405a83dd0f0e38a43a6874f217a389c28a8db300ce18ac190870b0dfe0f548c2841103f202e420d83391a86385c04b80c30f6a38ac3bf86d9101e0d623c3c0b51ce63924190800b0e9e1d3438586ff00d2443c1ea9185221a02e406880df0672465485e84f7004200c421e844b228a1e1c6e18dbf1b6a145431791890ff21e3442b8483094a12ac2548d571b9606a40484787a2ce1d343a790bd00d20c8471b8e651bb6090428a862f03de0a5c3fa87870f7239b407b80c2a32b0f74734518791ae20a28b2c44b0a0d458604982ed0155455619c9156a267037420c4c8d8e9e1d3485e8e9699171d346458c8d0d52325a88ec39d221343d43a150f783fe449a856c1eb03de373a59bc7ff10220d521eec00b016a46140fc91271bb639cc00580b5230a02e419c8e370ce20f7428980991c920c843a987510dce39b407b86d9166d377e02790ac9a8707bc8938dd286a743dc3a140b98e161bfc0fc83d5083102d60058e73016a0d4c05c8e651a7b18bc70e4d2b9c5218bc749435386a60f7268fc8d10f551e0e88e83548c5703dc71543dd801638721a9ce730016080c0e880b507ba18ac88491671a8639cc317824100d239241908d1f1a560b3c3fe87ff0efe1e0c40787f322420edc208841b06a634b636c8e969a5739cc31786b50d461acc72487530ea21d3c3738e971a5e316407b81bf22c1347e739862f1c920c843a9875105ce383415f86e71d2e459428786d9166e1acc1638c58966f0904034874f0e9a34a46298d2b037e1dfc061880f0f720d643c3841b0fea10441db91208c571d3c3a68dd31bc218bc85e8dde87bb080c0e880b5001639cc1ee8dd30c5e1fc46ef43dd9ce6442410180b51c92002c1f783dd0fe2389c31486710b561d543a9874f0e9a347c12d82e7061e2cda1eece73221219c410181d122ce02d472483ef0c560f7417385ab1a3d34ae3da87fd018606fc1694d1f8e9e1d3469686a91a52199c3308d2b1a3e185c87d862da0d2222a2d6c7f11d2d0f76315862d048201a433883210eaa1d4c3a7874d059e1ff43ff877f0f06203c3f99121076e104420d83530d522d246969087061e09fc2d683dd04b634f430b86f32266222a884c203016a39cc0058e170c5e1fc471e40b584061fc405a40b98e9a027c19c82df0172132c8aa820300de1d543a98751009a03e415f8091061e067419c9108a2f3025c034824123120b3c6f1c7f31b2b23443ff4d4384061fc259fd1790fe9245e03491888fe314746ca40b5840607447398e4900161d4c3a887070dfe193405a87f1167e1b9c48b4b3f86421d3c3a686d923260d341638d23012e46547158e971bc6462428a91a90fe9245e3a691871a851fc605a800b232a1bfc383864d040607447398e4906421d4c3a889171ba646243f8877f101e1b9c6f180f70db2465a48bc7550ea602d41628917061e025c00591950dfe1c1c3268e731c920c843a8874f0dce2cfc36c91931c563a5c12091890a2a0afc3f991650f0645843ff81bf059e468e3528d26922f002c37f87070c9a39cc3a987510dce1d3459e8b430d4a245a05ac00b232a39cc7248321016a02e470b8e3d1aca145407791a31b1e46848d651b783d207548dac0c3015246ce3da88cf0f51468e05a800b0172359471e91a3234312bc72040b98e9a027c19c82df2342455205ac0b5040601bc3aa87510e9a02e404f833905be0b8c20a9155003e03e4048819d087546c607482ed06a946be04d804d01652b465268a6304c22b428c9c74d18a21a946254b3f8e9e46ba05cce731c7a145410181d122ce02d400591950dfe1c1c326806f1c920c843a987510e9e1b9c72080f70db234946268cbd232612b425380cb1c8638ec0d08b3e816b002c37f87070c9a080c0e88e731c921d4c3a8874f016a455489880b91baa1b9c72086d9235f349462681bd15b146b601c917300f60a5c3ce80150efe213c24140b98406074405a84a5001639cc72480b901ee03a46cd40b5894a002c10181d11c9239cc05a91a322ca02e28d5c5130a2a3a4a8d4c787037e46928d3c8590f23030c3c887bea2e71fc43fc877f0f1a1e7442b9172a347002c8d091950dfe1c1c326820303a239cc8d18e48a34b1ee406151a38ea61d44373919aa343) (ReplayFast.packedGroup 6 0x462e31f8e4ea25744ac195832d1c3d44ae71883291d0543a689582968f7b1d3490b4299853208146dd429983ce036c032870b0dfe053c14c90e92452493c1f7832907720f6492b87bd01ca07ec921918b1b0e1fd490e88bf1bd220cc92447bd83ce0ee41949257012a037406d80650e9a07ec921918b0ff2221c3de80c32456489e3a7874d0a26145491352438772495c1f787550ea21d340fd8437177a490c5e25251a4a20a6a92bc2012305495606e874d01b6485a929c6711c71450e1738d972286381a928d0b506b1493e14c924aa49b1a8405a5229853248a4925c1fb040e37ba923c8d3117322e43795229a1d20a640a782010e161bfc1f783b907b248a4859918324870ee419481fb012a491c6f98df703f6079c03280f10a1a490a923c1fb012a079c032874f0e9a42f46fa84d91bee03c4921c0c30f7222fc3fa918aa30707ec6e750e9853207ec6f34e758e9e48a4608c3f107fa31125dec74f177a31fc2018c108533081c14c47c980ca460a14cc299030603b410081e700ca39d48749243248e37747268111240647dc3e481d5119e48ec6cb879d00f20c0c01e8e06a48f079c73a90e9030603b4194913ca1d339d41008299030603b40f380db00ca374c70f8111240643a48fb87cd1b1a074c45f8da3106642b49238e17064a49261ed84069ceb0a6473a8e1ca48f0b94032921d05fa38646fe831f007a0d4403b923d8c56204a874c2011ba6025414c818301da079c06d80cf00ca1d340ea82191bae1f8c1ed88a91c2e1ebc16f82e50072029a6ebc111012a375c0e14e7584020ee46ee809521d203b40a781e70192033c032923b1cfa48f401b8039007a00fc6cb8e071cea02cc18182e509f2488c73c831d0a16447a14cc18301da053c10081e700ca106c14c83b7082238741dc8ddd012a48ec8748e7d247a00e401e803f1b2e381c73a830309f2488c73c831d0a16491688d807ea47b08046ee8111012a08240c180ed03ce037406a80cf00ca1d3c3a8874d00f21e74467877d0f92005c0ab843d0a8e13dc2e78e790bd611042228e751cee130424d50e981b6033c3a68239048243a291dce7d095e12e491d8e770ab239fa91dc4a501ba035425784b51cee39d4224849aa47303b490dc06500fd375e3a787d90fae22fc46887cd0fbe055c10d8d918a8e176c2e74299830603b410081e700ca0a646e9809524061f243e788cf11521e743dd8d910186375c6fe9183807a01da6ebc0ed0192033c0328077006e00e46c683030166386417e91949b23081c70f841d2436386214cc18301da08040f392431b22375c14c8dd1241648ec6ea4299830603b410081e701ba036c032874d047644f48c1832b110e37943fc82989b23079c9219239030603b403292030f92233c3ce923d1b2200e403b5243830603b418e913ca47b01940c181e724061f3c45487f70f92233c3ce80ed01ba036c3a6923d227a01dc1958005007a48fc14cc2992483189c36a523f9c8a482c70a523d8306079c076923b864644f291cc0650306079c91c92030f92233c3ce87cf11521fdc0c180ed03ce037406d80650e9a44f403b831d06460cac002803d1c020a6490e86270daa391291cc18301da08040f380db227a0c741918dd7243a375291bc3250636393291ac64b0da948ce1968e44a46310741ac4dbf81ba036c06a80cf00ca1d3c3a690bd09ee370c019843d08960ab46df86270956120a917c0dd01b61d34916c6410da9462e06d80cf0e9a448414a918b1bd144f60329183110e1fe414a8011000a44f28c1c0650f4a1f448c14b3f967e0a6a915d2171bf148a63a78bf907ee2e9a913cdf5217a37ca912c8a91069451e06191470439488e72683b91b6d453600b80c3229a1e02402c8871009454e10183d09c031d347008e33013e454a90fd21f1bc9482e124920aa44301bc102855d02e5487e1ed8e44909322fc4244859906e216290ec09b0e9a0bec16f521b8e9a14241ee8e3124330cd490bc6e10da146ce8d980c2a42b1edc061514f87b6030c8a781c2a427030c83dc52920f61ed2908ce3307b63932907c09f23d948368f78424a4171d3404f82f705c148263bf8218a40f019407280a700f2481631587aca40704440aa5201866610528ffc097059947f61fb841ea3f70cbc17151ed8e9a47b28fcc8d91057234c41551f780ca03b40f5821902aa45f43f051f59152200a8f9c871106e1eca181c09b01fa0c0c8a151f1845217aa8f7c8c510791e463c88870a3db093c19b82e2a3d72e348f4ca0102662ad2872c8870f1520a68728828918b231c46251e78f7a030a8f0c381073d43a61718e38a167106c3a690e923c2421a3fec7fd21660d428e0c74d2381474e15283d0a38f1b646294b158e9a2c245a483f7162947068748c16a1ef03ec11650e98e9a43a41f88403192d43a63a68c0707ee2f120e8c41f21d220a20e6c70b0dfe1d348e3908721ee07348e18ddb03a2474c0ff841507aa0dd41548c5318961b348e041cda38e07346ed51e187fa2eba4a0c2af07a10736843870b0dfe1d340e883d3175e07348f08c16839b1d344a0874f0eaa1d440e651e38a32140a87bd1c721ee478c6ed51e5a1ea0e728f1c1d1210e1d5438586ff0ea21d3421983d3182e2ebc8f0c3fd1cbd477e10183d4a38f43dc8e351dd8e4e1daa8e3d1c71cbd476e1c0839ca3b3))) (q (ReplayFast.packedGroup 6 0x914032874d1c9e34b417282e1005e08e412482951c1a0edc1dc87c91b8605ec0b84d2d865a34b41aa4da3813e0cb404a81f100ca030c3dc88bf0fea214c3da88cf0f3a09143a684751b1238a46958297053608e400a8005076e0ee4171848900ee371406b85472355362604a806501861ee445f8853048a1d3c2228d891b46037c2ec8547090212bc7154da3813e1edc46887810f6a233c3f3879d012a01943a682df05c60b9400f802f047209246fe803d002e01dc133810b02f60e640a48da29b13111404f806501861ee445f8853048a1d3c3a6862f0912151c2ec80df05c608e487441bb813e025403280c3048a1d34197920b22220b7c17182e5004a08e40dd8d891c1f1d3c3a8851d0bb217540708559020617aa6c4c7b5119e1ea404a8e071b3106ee04a806501861edc46887810f6a233c3d48d89007a31647148d8d088a06ea62cc06518b136263db88d10f021ed446787a9012a01947078d89088a00e40ddc1bb014d48be196809503e2019406187b9117e214c122874f1c7e385c9158e3d0fe2147405c8db4a45718bc6f88e40a45347dc75192290a163aa2914ce45013e47b471883ef225607c404a824500ca1d3c06187b50f72233c45f879d10a6385474e87f10a3a373405cc5d902220ee42a380b89c2b111470a919d895e3aa270ac09f048a01943a7874d090201ec2a38039007a17646cf8e1501be4672913c7b9117e1fd43da88cf0f3a391404f91ed1c620fbc895824500ca1d3491f832f04761f24171829502f6009401783b7077205c46e651f78e9a14848fb921f867e48b28fbc74f048a14842ec81f123ae481c8fb921f0fe215648d48e171c8636d40c3913d877244f290fd21d1d26142c74b521d8a22143474f5207863e0ca470c51f7848a14840f8809500ca1d3406187b9117e214c3fa91f7240e38f48c6833b2481481e3a785210bb2151c0f880950fe246a470b91af1b6946a63a6833b23514636032874d1c4e38f404f833b231947de3a782450a4217642a380650e9a306422284890902189c25786d5067639028ebc52123831d3490c51af82220ee405c4c598c5e43a2629c7510ea61d3436c86e718b21acc62951ab82f605da8c7c64d223318bc6255111865e48720ddc1bb002d421e8a58df69d070edc20c4e4981fa141a3d0c0651d3a1e847484e07807202aa168c62f05a137e631588009be3142c03284451be137ce0328df1895e120a6f4c54702f605ca6ebc09f0e9a0cec17180330e9e146c27b4dd58c4e43a260cc0650e9a38fc74f809f23da0cec07882e3095e38a412483291c1e030c01e8c18848b07ec1224dcf86ae3a5a122c24501da37b26dfc3db038d36c66de8dc505a6138a6d0d20f1c6d326685e8e790ce21382649c7bf0185322e6e685131b8920d641a8325064e39dc1ab8e82906b483c71c8e3d06ae20d262ac83518a931f63a7874d2221315671c83271d05311e0618c198f6a233c3ce807a853301940c18156848b0a6415b8244839b07348d78de489c719c42714835864a48ca3d0c03f095601ea3b2c8cf10ce14aa204c62b10d50d5e3a6923485a70c941ed8013002a071c26d82d2848b392414c922f04890b46032918e848b0d5c92582450532483c005922b06ae08048b381e700ca1d543a8874d08120b4406181fb0f72373c6f48437117e0f6c60e8c1710a619c43d0424586ae0914204c1fb1bf10916032820105320d5c005920f2456492c8b381e7048a1d9433882d101861ee445f88530f4210248c147a185a2037406780650e9e1d3435981fb1bea42f427b8df3087a112c24184ab1be110261ed874f188a0d5c1008299241e459c0f3806501861edc3dc87bb11a222fc45487d710a620d420483b71bda07dc3d081110b76070a3d0c2991b7e3712122d167039a09143b2c1fb1bd109160f383db210e1d9412287ff11a21edc06182d183f6489a122c74d05a60b44122823d0696314c333866118aa41d462343578532037406d874d0f421b440058da10f420a6406e874d01b61b4400587510eaa082421b83571832483c915820122ce079c0328c7d22323aa263ec2010532483c8b381e700ca447c3a686a70d5e325a60cce5f069603743a680db0da20a6490782011832305c8e0921f0552322a60cc34b01ba1d3406d86d1183230743528e7298330a6490782c71c6d0d5e3a8875504120a6406e874d01b61e84368800b086e483c100874f06ae368464c8c7d1832324c1638dd51c7207040de8403040a36d40c191f69b43107472f43578532483c06e874d01b61e84368800b24561d443aa8209086e08040f380651b42459c3a683571932306464986b9243e3a0a6d0c41d1d06368428785130a2a475a6d0c2010532483c8b381e700ca1e0a3d0c2090532483c3aa87510ea648a4005843724561e84159830e962b46ac74e85111d451e8692786d704020a64907916703ce01943d08da1007236c41748b151bba48ec0ea9206962b10749218b1506ae2c6435c8de49b6308041028299241e079c0328dd51c7236d40ea841d0222375c8fb8403153d1e86032803d00ee1e8445f881306aa48c41738e389b430a64907820103ce0324032820524b236c47038dd11b1236846ff83db1bad49661598298a4af1ed4061524f840a060c6dd5243883a0f6c57f522ba46e0c7c71c5229a45e0a6290bc24121d1) (q (ReplayFast.packedGroup 6 0x366c69e862f1d06387c193914b018607a46f34d3d80ca06ec3a782450bb2151c2ea85db08ea470473984af1b36145437f87070c9a025469e8e409d0711d43a7874d1a5618bc05084f71c2e00cc8fd4e418a2a464c716c48720fa14ba6cdc51520f5363e25781bb238239cc28a874f048a17542ed85d90a8e019422290809b1b219c2944d3d837e030c1958e1c837714747328e6d0172148428c8d3d0376002c2d58e789b131ee445f88530f6a233c43384af00ca1d3c2228df1090218bc2a38e190b9e1b647164d3d856e06ee0dd85191b1239a429086ff0a3a1c1c3268e730e9a19c469e8c4a9b1302e42908e7303760c9c28c850901be02541228065037e030c3dc88bf10a61fd470e82410c5e37c414e8e831cf106ee29080b903763624907800b1c71362629087510ea606ec37384af1ce6146428e850901be034c0db87070dfe1d3432685ad05be0b9464681bf189a361e3178c531c3131368c98c4c991b1eac04a80651b12394436c87828f570c841958e188b5b019403a8e331c2e18bc8cd41bb9b4202e42908e730a32147428480df01a6025412280650e0e1bfc32685ad0f5632340dd91111c72385c8a5832b245645148d341bb8172365c0dd914b03d2361a646c7530146140a3d5c74d1c7e34ac73c82df232610541b78c4c8b5b142404a81bf037a16b41a181bb222238da0ddc5211ce614642848d8f037636322d6c5211ce614642848e3f1c5206ee19581ba868700e422280a90f5a1eac45f88d110a621a469640b9848a02e407180ef01ca03c472a8e4107b6366c04d834313ae3a9c64685ac9bef0ee43388bae8b5b275c1f7870b0dfe1d3474f85ad1b8e38ac1ec83b923822ebc3388ea893af147474b4343817203b407280f11b36026c0778e551c820f6c071824500ea1d3c38386ff08ea3a6c2ea8ea723820d0c754864d1bee38ac27c85e50c5e275c26a8c229d4f01c419880e09d37146474d4343a3823a7c7548671068539066cd91111c813a6e05c80f10b563a7a1a1c4750e0e1bfc3a6918f1c5502e61a180b91d353a863a6850f243e31f274dc0a10e9e1d3428c84f7089642f4743843d191a00fc03284b500f61e7c747c8d1108e118a05cc0b90a1a39b24ebc4b109563a3a05cc74f048a0d0c28c85d50bb617642a380a10e9a13dc225843d217a02e419281f1012a019406187b50f72233c45f886710a6275c7438c8d1d1712d42944e4981421d3c3a684f70896009c3a983311c92038258ace9b097214a24ebc0651a5a12042558e8a868702e40f882450e9e0d0c28485d9243a275c74987f10ab237147508187162a0d5c751850f1d3d0d5e19f8356962b3714192913d1c51275e05c8343243a14241ed85130a1613644eb8ea9067e48ca4ebc74d0e9e091428485d50bb20fbc38586ff13ae470458a91af1c621fc41dc83d9175d275e1f782450eaa1c2c37f87510e9a3a5c3f8855907b242cc60b84370452275c6e381871d4d48ce3a686d50c7e3a5a914c07f24471dfc10e434381720c940f88095048a01943a780c30f7222fc3e683430b563a4c3f8851d1b8a176408885470ab2055c0c38ea0a4331d3490f52178e9e09148d085d90a8e019474e91af0ab204440ab81871d551ef619887bc9b8f16b46e34dd580ca37528d7ce9d0fe237328d5c1f1012a46ba8d0c51d0a423a72711c4af1d3d0d0e05c8325012a07c403280c3068616ac71187b5119e219c74f84af056e39448cec6d90a553966032800700f538b62ed852e9c470d0c23a80b9064a02540f880650b5638a4695921686871d341a18e231d46148490f4e2381720c9404a81f100ca030c3dc88bf10a61edc46887ff0fae09143a782d31cb2037c19f85d90a8e467424043439c5a39a405c8325012a07c403280c30f7222fc42987b711a21ffc3eb87b5119e219c40782c507de09143a7874d05a634b46c88e230bb217541a185470902122425886270d961b5c72a8ea70bca48c46fb4e5981720c9404a81f100ca030c3dc88bf10a61edc46887ff0fae1ed4467886705a634b47114e2d8e9a38b47518521243138b605c8325012a07c403280c30f7222fc42987b711a21ffc3eb87b5119e219c1698d2d1c460cd47544e23848a01943a7874d1b2217642a384890c4e1b547544d918a423aa2696c0650e9e12bc2408d910a5102e60f880950172135c6968e0d1bae388c63e850f1919388e28a850d1d51383626b878d0a1a39026d1c41d151d34b63a782450a3217642a380a10e9a13dc225843d004e00cc85e83ef00ca368c8f68dd705c644ac19780c30f6a1ee446788bf0f3a214c3d08e0d1a5a389a706c06509021224255862f1c45368e3a782450a3217542ed80a10e9a13dc225843d09ae1e3471d8da30956213c46788670a52390205cd2290172143c2898e9e817348a419681f1012a0914032874f01861ed43dc88cf117e219c42987cd0172483c71f8dfd1c7a1fc428e8db50bb204442a3855902ae061c7214dfda41e01943a78445056e390471986d9095e14bc6c884809b470914032874f0bb2151c8d08480817348a4196809503e2019406187b9117e1f34122874f245e368c6d985ab1d261fc428e80b91b8936ce12280650e9e389c3f8851d1b66176408885470ab2055c0c38e2c9b6f01949118e591b6e061c0ad4d2d813e1ee445f87f50f6a233c407879d065a) (ReplayFast.packedGroup 6 0xb424cbc997162a07c428e8e76962b265c168920f0a42315405c809500ca1d3c3a680c30f6e23444308b151c7239dc64c8e72962b0b44907852118aa025403280c3132e02e43a7874d1caa2c541ed8c41188a19c43598c3f0c8a14647494b158a3a38f24cbc99703e2397a4cbc2d1241e148462a80b9012a019406187b711a221844cb85191cf2111426e499785a2483c2908c55012a019406187b711a21f5c3da88cf0f3a12bc05c899707b6275e0e3800300f5265e28c884f8f7222fc42987b5119e219c90792271bfa38fa1eec05d028906ee3dc88bf10a61edc46887d71be237cc0dd8e7885a3091416883dd0a1239021eec3dd05a2091472043dd87ba0b440698333048a443c7078e6487bb0b448a583dd03d237b21eec3dd1ce6387412282d1066610641db809500ca0cac317884e87bb0f74736484f967e030a1eec51f07ba39923dfc32322410f76168851b06661efc73484451be202e404a8e2285a30b441ee8e7c8d731d3c3a6809f24a6265a1eec2d1017209143a7870b0dfe1d3442785092382275c74b90bd0fe20f646458ea907ba0ee45fc86b917e5275e28a8ea8909f07c4168809500ca213c8e0912b01861ee445f88530f9a3aa46c78db305a2213c0f8809500ca09148e0912b01861ee445f88531d52363c3a785d90a8e46ac6e3484f81721d3c38386ff0e9a034c06f851d0a4214646c889d71c563a7c326862f1a4630fc693867107ee1a949178c7b1a4a0dbc16f42d385a613723dfc74d0f7d0b4658a82d11c3e02e404a824500ca1d3c6e185d90baa47042a385db225639cc6d7874f0e0e1bfc3a68475095e1384317864d109e349c69188cf1bd31a94433852e9b8702e404a851d0a42146473b8e731cf218bc2228e231be136c64288d9991a22182168c2d1162b1424286850f0a16470463e42d183e202e404a824500ca1d3c3a8874d05a217642ea8547238244ac06187b70f72234445f87d70ffe218442987cd09c22c5490b8db300e642f43f88559235636c42f5922f020634b604f832f01c12c563a782450bb2151c8e0809503e2019406187b9117e214c27087b5119e219c2ea85db1c4e46ac6e1855d1629138603284af1c590b460f8809500ca147429085192256030c3da87b9119e22fc433885305a2389c71484451a590b4604a81f100ca030c3db88d110c21ed446787a90a32147406f80d301721d3416884af23423a4c27084dd0ce2001c6cc42d1812a07c403280c30f6e234443087b5119e1e7437f85210e0e1474326851901b202e41688e931cb21372168c09503e2019406187b9117e214c3db88d10fae1ed4467879d017209143a782d107b6071c61f81070026000c088862f090201e46f48dcc85a302540f8806501860b44913507b80ca030c3da88cf0f3a01ec00290e886e30dc40704e7f820608ba72ac7b711a21ffc3eb81f1012a31f491382d30f6e234443085090172025426e8c7c9b3338f488882df1b320b940554e2d88ea1204243843d088a3a6c6958ea29c472144629c8d110c2137260cc5db0a511efe31386e10d9906ee0f880b9012a004c22281c707b6306205cc0b9037603b407780f11cfa421c72a41bb8e9a06ec73f87bf1c5a0cf4916800a8f7f314c3df874f048a06ec2ea85d90172388c3a88e970ab217aa73fd07b1cfe493473f82450376390273fd07b0d421efc05c874f0e9a39dc73f90bd23a941ee62987bf037639cc8e08e2d1c56395418e8d3c9c5b02e473e8c53837602e462992191ce6143c83d800b1c9a0c84716507b817206ec3a782450bb217543df8c53243239cc287920f0a8e02543a8833120f610648a583b7078e36b4840c5eb0ab238f46e18327235941ee0dd87bf18a64864739850f106a38b2629c2450376314c739850f1cfe390405a4e7fa25638b2720c74f0baa176438586ff0ea20ccc8a584190bd615741ea4e2d8f7e1d3c12281bb0bb2151c05c809500ca36be73b87f10ab236f473f811103de061c6c3c0c322f6055a629c7bf03761d348e08c5306321b5431f918b063a389a629c0b9037647043df874f0e9a34f473b8c53217a142c73c4d3d848a01943a68341082a106436886d508360edc36b86270c7e462c9288e2698a71efc3a782450376176405c809500ca39dc3f885591b7a39fc0f78187097249123dfc7bf1a7a02e462980b51cf9314e3df81bb017236bc1a08e7c8f7f34f43a78245037617542ed85d90a8e02e404a80650a1a12bc6c3920f1b3639cc0058e391c9a0c9c36c852f10d621c445f883710a61efc24380c3037e314a6cdc33f1c59361e257850d1a7a1d3c12281bb0baa176c2ec8547017202540328def1ce61eac6c381bf1b36030a6c3c6ff08ea1c1c3268d871c8137be257850d00ca38b418c8341067638e470f82411bde120421e84451d3639e26f7c74d109e215c467888710ce1fe429782970dae189c3654d3d856e34f26d6c1b703d236b46f78ea7878e1062716c50d0e9a1b4436a86d71bcf189c7164d3d837602e404a8065238239cc28a8d3d1bce363c42988bf0f72030c0f48e23210e37ba711d14b1cf9363e28a84750e9e09142ec854700ca363c21e84451d3634ac71184869d371d3c3a68e83814213da6f3c32b1c55363e28a874f048a17642a38065091218bc7154d3d817206ec8e08e730a2a1d3c12285d50bb6025403284af1b1e)))) (q (q (ReplayFast.packedGroup 6 0x19ce08a912b012a019406187b5119e203c1ab82d10ea21d4c37380b90e9e19cc36c8d2f18860fdc1ac4673822a44ac04a806501861ed4467879d017201fc16887510ea61b9c1ab85ad00e6195463e8e310ce601ec25284b9096a3aac74884490936151c2b091ab1b9919ce04a806501861edc46888610172001c26e465586ae0b443a88753022a1b9c03f80b90caa483c33986b98e9e1d347398e771c721b6485e893e8ce7483c16887510ea60454373807f017214743a78e9d1c7a1b641ed8c428cab0d5c16887510ea60454373807f017214742d642d398fa0b4c72245ad8e0e1bfc74e864d03750d5e16887510ea60454373807f017202540328e4d1c9e396c35c81f1065a027c8f680c31c321ee445f87cd0a3a09143a785d90ad6151c2ac8db6822b01fc08a835717e648621abc2d106ae148469e9195063a46a471343579c9e147c8d483571a7a20d47194115822a13862909218822b01fc122874f0a4204540f881ef1cee071e5a68dbc822b01fc2708521012a01943a681151cee387c8d4831d1c7209046ea86d50d96034406586d70f060b941749142822b01fc27086a101720254032874f0e9a0c7c06187b711a21f5c2d683db188231140e38011022e045432a8c3f0bea1c9431892471131195631f8dd51c4d16b604a806500fe138418f80c30f7222fc3fa85210b5a38f44cb80730c7e129425a849d089238ea2d6c74d067646a436a86272319138635082d101720254032874f0e9a393472781f1217a147c8d48e5106ae38cc9088e19240e09046208c451baa030c3398c3f0f6e1c9446886310fae22640e388d3022e045445c407f85a202e43a787070dfe1d443a9874d08ea01fc37384e1001639cc32681bb0f56386431791a31a45138616887510ea601fc37385ad095e02e412280650e9e138490786b91ce617642ea86d90376151c2ed8de689c30b443a8875300fe1b9c2d684750172025403287070dfe44ac32684e1018607c473981bb1c991386122874f0f7222fc429915f09c106ee36c87aa80ff16b425780b90e9e1d34350807f07de0d0436886d50cae195465b8413196901fe2d69219048a1d3c03f81f10bb217542a385db1bdd01fe2d684af05a2025412280650e9a06ec91b80c30f6a1edc3dc88cf11a222fc3ce87d710a61fd43d083db1c3e41ec890807b00fe189c1db800702f61b5424080d70a8e05440bb8dbc83770b4442781bb240e0c7470f41bb909e16b4257809500ca1d3406189971bae0cec92081ba932f025403280c30f7222fc3fa87b711a21f5c3da88cf101e1e7405c874d1c2e38e483d807b0c4e000c00286cb038e0a5436b83f106b1213e1688e4d1c66375c8fb45ad85a202e43a787510ea61d342d6920f0a42002c37386b9109e07c47398e390a321b6449fce790ce234a2427c0b905a216b4907852100161d443a986e70d723154257809500ca030c3da88cf10ce467473947a18172025403289d68d731d3c3a692111cb6310462286a5188516b6257847505a202e438386ff0ea21d4c29086e70c9a1e842d681f11ce61eac36c86b91c991eae3a7874d1a5e34a43598d248d73019470c86b90c5e45ca2d6c2d10a4202d416885210f4216b404a8065018611d437f87070c9a1d443a986e7095e1eac70f8e310a320f6c6c48d2b18991eae04a907b0c5e39ca3d0c7ab1ce516b63a9875505a21d3406f80d3036e12bc29085ad05be0b8c124831705ca025403280c30f6a1ee446788bf0f3a219c429884f0f42323470a8ea28f4312bc23a84f90a561b643d045ad88ea1bfc383864d0ea21d4c37385ad1c89213e70c8e011cb608ec62c48358646386235cc24501be10641db80d31c0a38621a1c66918410b4612282d106620d0c28486b9109e373c73985131069213e35c85090a2220d67248e9e8d731424286850f0a1631f41ab8e491d250d0e1a18e6c89c7030c62987b686870b44198807101720254122874f132e138c0f881ef1b5a452c0818dbd01c217642b5809b014224fc73b8d971cf206e41a144e3932e0b44198920f012a09143a7875109c6452c20c83b7078e1ae490c8e730bb217542a390808d73138c1688245066210641e3899701720254032874f0dfe1d343848475095e2c546458e73064e17642ea80c30ade176c3da8589119e32cc6f48cb689c7265c168833100e202e404a824500ca1d3c3a684e3106a030c3dc88bf0f9a48644278e731cee42f470786b91cf1213e198920f00e202e4122874f0e9a176490b8e490f7a0f6c620893f0ce2383c74947bd8a8e019471e856b0ab236d47218111030e055a271c99705a2483c05c8095048a019425787bd18aa030c3db88d110c2213c71c8e7309c6392473c484f8f7222fc42987b711a21f5c16880b9012a0914032874f0bb2151c7248481109e004c6df47bd8f7a0b42645c4af048a01943a785d90baa151c2ed8d9a98f7026c59fc0a10a05265e1688331241e09144cb83ef229610646d683b7078e2cfc5f98e73012a019471b832701861ee445f87cd1b76480c0c18dec97e7147c7324b3f932e0b44122833108320f1c1db841508360fbc8a58dad01720254032874f095e14847398519162a0c9c06187b50f6e1ee446788d1117e1f7443088530f9a2cfc2a385cf0bb6138c6fa8dc503060872271c44509c52cfe2408013088a05746e24b159b42) (q (ReplayFast.packedGroup 6 0x1f12439c8cf10e5217e46792568efb233c3be4843919e217a420c843108120c642188309043210c410480d9086203243fc88910fd2176444885c912f22d44524891916a227242dc8b510b5221e45a889090f3235c43c488591ae227a43bc8d7112d20de41b88768a7320dc29c4871906e21c2426c8371099220e44388aa8fdb221c3f64875915221d2440c8a911011f8e45487e28f1f23443c7478191a21e02423c8d1108d1fa646887e88de722f43794879916e1bca2dfc8830b7d21de44285be8a7321e429c487590ee14e2439c8730a711e3e43a8538802f1e3c00b478b8f16005a3c4c789002d1e163c280168f031e0400b477d8efa005a401c0ed00ca200a203c3db03e20c9420347bf80d21efa0e1c1e9038524fe04f90ce925b016c85f43b18e320ec21d9c71907651a1e3a68686855b01c415642e3813e0b8a16dc09f05b50b7604f82dc85bf027c16f4929813e41da170c09f05c11a2e3a6868a8b6f1d3c2db449d80e612720b8c06f02e105de037817682f301bc0bc409180da0242059c09b016505d6037817482e701bc0b946258e2e1892344c74d0d111a363a6868c8d0b1d3434243af8e320eba1dac71907690eb638c83ac839702740e541cf813a073a24fc073093d128603984a0893701cc24d48b988a2428a432c05321212186038906280ff01fc6bf485380fe35a2427c07f1ab520d603f8d54906701fc6ac481180fe35ba3fec7fd059d202e34d87629007482403b47ff83ee01bc0cb91408387025408581d303851fe62f084b924511fd630580348faf01bc3eb47f1916a202a3edc05502891f5e10281708fab0fa418747d187d61f3e34f830e8f9b0c7c079841d06a11f1e40887fe8f7b1de41f490708f771a7c27f45d38ba60fa411647b98062052a3dbc1fb0bca08ba251c07309451ed62ea85d70a7616da3d5d1f50fb510e6194806903e2492489087f5117e20ca218c4390eb610c23d0c83710c91d9646787d48d734484163916289c3024c07482ed0086029a052d1d901490a5e00b90e50ff102966ed8e5f014a0ae435c80a5241e138403f8d691af21d443a98d810dce0a5a35cc0a50b5b0ad426d452383ee038226dc07f1ad913660b0812a85a3112423940b9892615ba052cddb1cbe39a405285ab01710a5e03f874d1aca35f41ed8671238d09168cc81cd80d20a5a0dfc19d0cba0242061c7bb018502e63aa870b0dfe1d441e880b8814b1d3405280cf01b6079c0df8ddd1bc2374c04c8069065249540e68de52416444416f85131ba236141728043022a039c8c141bf848a39a4168912b014a07ec0df920b22220b0404a807f1ac636046ad8d5f1aaa01a4289804305a7039c8db41bf8e161bfc16983d905a206fa169c20501490b4692a80a4859b16542f5424580fe148a0dfc2c100fe35941ed86b8814b029488887530a0504568d980aa814b1c1c37f874d014a475c0e681f103de39e470f8e391ce636f43f886710c9a39dc08a862f037e312a052d16700fe16b48eb81cd05a61d94291870b0dfe0f64168874f0e9a0f6c0528e291b8a3a8c034824102220ee45da8baf0d660a7428e85d90ff2151c44387d102b902961ed84750e161bfc1ec82d10e9e1d3435c8101014a16ac62082450ce20ee471840a587b61d3c3a68929125a2e9c5d784d9048a19c426d81111c62468412085d90a8e46ac0ae87cf11521e244018017059a00dc05282e50166367a3b2c07f0a461bfc8eb87070c9a0b4c0e6870b0b5a0f641ed87651c5237147518d2b07722eb23b2c2d323ae073438586ff0b5a0f643b2478d94d60ff453e476587b60b0435cc07f0e9a358c6ab8df71b010b4e8eb81cd0e161bfc2d683d905a201fc3a78d651c7238fc70b8db500d204441dc82d30a3a17642a3815d0f9e22a43fb82bb1bfe08ec14a42d38e9e1c1c37f8e3d0c9a0b4c2d58bf08b5b38dc8eb85ad039919ce1b080e08cab0d8c07045ad858201fc38386ff0e9a358c6b78d791b020f6c33887f10c9a44646ba42d185a20c941918e1e85a30b4471c4523858235ba27bc8a90f8d0d0e20e8218848b0d0c6e6407f848a01fc6ed43578bca15ba1a1c6711b690916122912685a739143178e1685a30ca470b41c781861d943da41bba2a21e7208ace1f1ce61d3c38386ff0e9a193473b862f1a4502e621980b880ff01fc0788e6c80ff01fc73640b99cea2ef203fc2d1017209143a7870b0dfe1d3403f850901821434287850b18fa3a8469e8115217a1fc473c8e29037647da08ac1150a1e14342858c7d0a1202e43a7874d1cee3a4c05084f71bae383422583db1d0e12d41a141158a1e14342858c7d0a1202e4122874f0e161bfc3a686d106761e3408a90bd0fe239e471481bb87b237141ed83b9174d0456285850d0a1e31f43a685090da20cec3c686cb01721d3c73b83db1886148c32e8c2080ff0b4408a80b505a21d443a981150dce01fc05c8095048a01943a783570caa06ec9078c550d7207c406187b9117e1f340e386d918860f6c3de85d8838f04540dd920f18aa025403280b900fe0b443a887530dce0d5c35c81f101861edc46888610ffe1f5c16941bb8caa0d5c16887510ea60454373807f017209143a785ad037607c40f781c683770454895835705a21d443a986e700fe02e404a80650e9a19cc7398e1f0d721b640dd809f0c4e1e0c87482e5239d) (ReplayFast.packedGroup 6 0x7647854f9ba1ae236a780cf011f351e663cc83bca3db026c04e8f991dfe077c79b51d7877a1d143ccc7991199475615d843a9cb31c6472c51d18b7623f28e7c0a1013a471e29d85b6a1d300e48748078a3831ccc3a551bb8fa6236a751c3e91d453ce6399859111753c0679c81df1e013be60e981d51df146de7b28fa903b23c9a8d7d13b02a946b637486ed0a9946ae12a82570e2546a604b831b23cd469e2f285d6a34701a411d877ca34304446c3519b8476099a8cac1410769464e0c3815aa31f07fc0e5518d8e4a1da28c5c1f901c1460e081918183f603828bfd02b096a40f28bdcf63096a3d7a8bcc51f09410bde19782f722e7092416d516f80a2024246ac8d51181459e30d9165a0e61d0a30cc5f10c31458e02f8d78a29f38ac33b51498dba1e5446451459c72419a6fccdf909011e863d080169c0314342578e01090d450e3388b369f1f12e425a8f8ea28345ac3d780a8a27b03ac36c80ab808602aa895c0490271449e04f833901c1448685e91198d261a1a888c0ef00ed1f0e25b80790f8604e2887c7810f3d44060fc8416a1d31e7c68f889c9b0f019c6c350e581fe06a404850cf8c0e1ce438950bf819a032c36847c786360d443e391fea1671a6c31250a7863608f417382ce81570bb4055917f06a9428e36c8358a13707f40908178a1231564843c51d09413a4628b8e90a1031cd43a5483da1a620f283dc2c70d4a402283bc403220141c61998418916722cc3b450638bde185a755c6331d5321dc4454ea386ce10ea750c27b07593a7e3b98762829b046c0e54147829a00740a34e9d8d4a1da26d7c7150ede36ba74bc68f0ec53a4e29086d29d23114424e4e8b8dde1862743c821073939f6387862487c70fdc1f14e658e3a17fc2778e650d0939e639d83d29cef0f9c14183b49ceb1dd43b14e69811e06d2732c6a10ecd396e1bf83fd077939661f387629cab0e341d84e5187ce0eba727c4ef0b6d393641690d323c1392639d816907a5391605785029c8717fc3424e418eee0dd421d4e3f8672105271ec84710d138ee38b880a86e3180c300803486bf0d7c1b84e39a3de108271bc34b05e138ce1c083e49c63092416e4e2d8132025c7114e2b918a228a714c3670865389e46287449c4717c433c4e1f8672474270cc0990a26217a70bc09b01f6038270ac76109fd383e22484c1093538368b28e829c0f347c4284e05890638060dd807a9bff18143424dfd807e12ac2418df9837601e26bec1fd0242072a370c6e106f5029e0538d7d043537de09381ca9beb07cc1dc815497e703bc191824117e537ce0b881790aba06d26f7c11b1bdb07d40e54de9889215ac6aa4de781d601140554d698d2235a259bc2e7047a2cda6f2c5e90ec51fd601e807a8c9318343fa46478062047408f84a30c8e19243894de18b4a17626eec6931b3d376e30787129baf036c1164dd586660dea6e9c45508a61c4a217c097064a453a216c42f085a1d8a203d225080d374608c81990289373e1c683ac9b9b14742514dc78a1e143481d902f0c7e130c24e4dc581fa45d26e1c06f040603826dfc039096a233e46780789b7b1a4c3454dbb860a02ca6dbd171229136d60cb822c8a4701bc2914db381ca00e403b4daf8d2e1d8a6d6c2071add234e11e82cf11a609aa6d0c145029a04741d64d9f8da61b446cdc6050d15365e2f085289b2310fc2404d8f8d8203826c4c11902f13616313849c9b0305cc018849a9aff086c0548d7d9a3e1f7a6bcc9d708e535d62908cb69933147464c4d6f8682426a6b6c51d0ad612826b4c5ff0d1535963e287ac9ac71a3c3454d5fa436356e20485289ab31dfc10d4d578c46312a6aac51d093534f646780769a5f0e041ef4d2b8d36140a694c5e10435349e2db85d89a4b032c064841486170c2c18487629a47217c8a44cb786821b4a65ac139196713dc3c44bf385d200e45f94c998ad6128a646c24d0519322e315807a98fb112424e48d781de12e446b4c598886185262ac02f02e5314e21f8482862304640b8430d86221d841864b3786362cdc1674c4d86821052625c449098611ca621c05701f60c240594c418d261d8a61fc02f02460ebc146487f8c4611ca379c87f0de53086315921a900707a40e9803b10052fce1678df900ed2ef634a83128ffb025c173823d0ff92d366fc807a962b210421049d7889e1134389499785ca02ca46bc6d90a1e14aa469c7eb1001234618e88c781d2010c17688c687af0f5c0b948cf8f3e347c05443d78e760f421e7c3cf0e0a0f5a35cc0690d711fe603287f88ffb0c6c3fe47b980421ee2463c093230104560498114917f01a487448bd8e4646ea45bc073214d22d60359172915707ac8b74277828209da0dfc06f037d22a60788e8a914b0c7c918429983d60a6244fc50d1be522760498e0691370c8c8bc407b80ca01ea03bc06500ed01f6032807c80f3019403c429580d20a52055c09301550b3e04b82ce838b02540e2448580d61212241c06b0905029e04980a689bf026426f448180d61202244c06b0911121e0358486853b01a414e429b80d20a6a0aec06702b9055e033815682b3019c0ac415b80ce056a0aac06702a9137604c84dc8153024c05447d3918e1f4a447c8c7113521f6463887c904b231c4124889918e223a403c8d3100d1e1645f87848fd722fc3f547c5917e))) (q (ReplayFast.packedGroup 6 0x11dc25280d7018e01c4037806d0bca178c7ca84a7252a05ec26d8ecf1d8235ac76c8ec925461d8c4cb8ec702223acc195832306520c747718ed11dae3b4c17c84270dc13ace253806d1db2129475980711d9e21fc765823b01ea01bc76081eb0a1a361c23e88be9f2b009c7ca51ada35a18c223bc02700c701b40398eda804f009c25a845d00e63c8a013c02524da1294039807100de018c95d85e5257e03b49608997004e40c47c48fa71fe20254088887f1fa200f411d87c90f3a45c43be84770531009e0138019094a11cc30880ed00e601c401184af1fda21fc7e7803d04761f243cf87e904da0e640a552c1a55240a295fc073257b3eec2578fb8a577008c00c817b028900960128974a573206c86e526da4da01cc7b0526da4da4ade2578f62a56b0b9420d83eca4db01b475d4f9f8e8221e4460400d90aa467c85491a5001a055a012c5db0a4e00947cac06d1dbd3ae638687010add0b4e04a82d291e307ac7ca40258a4e3d8c0128eb9034a23c275cc527207a381475c48f1894a38142d14025894a3814037802502f616042d18f8b03063ef2012c5271c0a01bc0368025036623c42bf903c804b00942528e050b313c8e81880d9895640a2012c527094a0364038806f004e008c00c80250a8e3e7c2558e6b1fe23e247dd90290ab6154c07681eb08e621fc308861d1fa23c8c389487f804e006443f4f9f80e640c24cbc0d50299149e25280d91c0a01cc038806f00da009c0118019004a149c4c08e631db63fb47c384b9255240cc4cb8f610b461664847847302f6151c2ad85531f72184430e862303d61c4c7e78f23807a1f2411d879d0f3e45c43f4815b04da0edc1cc8396932f01cc4c0806d1db601bc7c380711fda149c29280d5025a05fc0848f9f0f3a1e7c3d291711a3e205c6fa901f256e3c8c4cb92b524da06aa95ac98100da01cc76d806f256a3e1a4cbc07300e23fb40638019201a0c744cb8354a56f01b40398edb007604b406a806f004a02a444e81df05ca3ee449f926d20020ba48064f9f80da01cc76d803b00de3e1c0bf80769e1f077c6b24f059e0a3e7c0ec8f0e9e0b077c0e98f04a56b05fc47252b38e3a1d9a955c4ef0d093ae62bf89889303149475c8980a50f08ec940528587ee43ea75cc4a7095e01b475c8ed8a40f111426e51a183de4682762c3f307bd3ae60138019094a198423940d981b203543a785d49d6f206c1ce4eb18bde1852757d2070e8d3ab67578eb91d5a075475b4eaf9d5e3ac40ec8ec49d5f077c0e98eae9dbb098430d4d658152359409c4eb380da024c04c8eb309f23b72702d2871c0a1294039806d004e00649558edb250a4aa2955c4a500da009c00c84af094e4aaa958d2a91db538163358956802b00540028e04a55f00fc03c8465108e1e7a956c3e906de10ea955d2851db14a5e037806d252d4aa625784b5204d4a9e3ce915109014a9670380a8a547009c00c862108e54a8634e87629bfb10fc6fe529f9d0e418a94ed23d06a94a6e77081851d814a5e94992971d7601bc036929982fa3b0294bc06f252601b47645295804600640a25293a526060c0c48f32a5273d0c0bf8f7ea28345040e2529181aa031c117528f87fa439c946c41f2517210446f491f923e2392943c66b250d4a2634e82871cfb39f41d65287804e0064331847300e601b48188edf205212ac4ab52858cc611ca941c7a310aa12bc240800700f14a0618e88be916b22d40e650e383de07c4871527f83fa49f62b081a102e549ee21f84a9090149e611d927786560732645c529191621aa93ac04d01f20242939c50b09ba118c4248862a4e3147c24e4ea7867a3a9a937c0cd01961b52936c103085608cc116926b8bca06c20aec1ef02220572934c0fb0165499e29e926588b21c4a931c19702e50a76191829ca4c338e43a3525f99be16ec55b525d910a206292dcb89156204cc4fe52598eea17aa48fc8f90266247a92bc8c3111a185292ac73b0e25494e3bc90b0a4a31bbc1d0524f8be21852926c1f9224d492e2778504a49317c444588850ce9491635185f50ce9490e04781b0a4830ff42104d9b8142027c6cd523f886648ee1a286dca46f40b477184ab206948d67678feb09563fb2919cfe51fde19c47fa4889911222c2918c5f10c2e3a1e7438894a45b48b4486522f8136027c34e8287062948b604d809f06ce09ec186493d84f60ed2486c90d127948ae43d854ea4530bb478b5227888a4532912c65b0559487e050809b1a56487626685009a57028404d802d003634ac23985009a57028404d8d2a9267162c8e0490d921a24ca4bfc2290875243648680d1019e25fc20c89950806480c4ca866f01a6034404f89850da241ea4bfd21712fd48668348768a42f028404d86930a054846201907aa41f1a2c346868f0da5482e3508768a4133d0c79b81d51ded481e461881b23c1480e34b8c7aa3f7185c8fbc887103d47d64618742a1af0fa404d809f06de435a8ebc37f02660e7a05cc73701713f2628986bd1106479a78ec40308253c4617582e71e39248e461881b23b523f678882e91f9123a647e88e90266248a8e8c72f21b518e631c87129e030fac78050d78d320c4a417c897105d3db62f886169e0309ec18a4ef99df23c024b9d1d112e53d1639191d692e7033c0148179239e25ca785cf6d03b23caa77ccef91e8a) (q (ReplayFast.packedGroup 6 0x27864f08a96a6e3037420b536f842626b2713c82d0e3a389a9b6c3e91d3d4dae109936987e245124b3c02512cd4d9e1fe9144a6cb06f4719536383fe10529b0c031004205229afc53d006948369068740a6bb1ca41fe8768a6b7116474153598eea4d0a9abc3f7239a43646975355a3c243d48e653538a360cec17180331d054bc638f92f124894d469a69325a64a236a891c1fd2245207640e90dca69f1c7497b88a2a63b0d9c98e534d8e4a1aa43b35347a68e340a9a5cf670db23d8a9a4d17b1d754d1e3548cfa997b1a943598cbc9a6b1a943598d34a68b1a943598cfca6870dac37353418aea15fc64e533f8a7e1c4a0e3c0f7038d4cf68f78742a2ff45fc770533b8a36495a99cc3f70ed14cde6c481b29d3f1c5474f50df9c66437c8ed53358d46340246ac8d50e894cce23e86308f371a943cd5331a1da1d043908b96a65f0d9c18b532da5b63302995c6a5220d4ca641090dca64f225c46e8768851311c41448624a64b23148e653238d524632990c1f501c14c7e1b79256a63b09fc18b49e1842227824abc02512ad4c6e2b98ccea633093c19b82e2a62f046c0a553158aea27da989c1f504654c461b48316a61f100c8df91f90ed14c363548f1ca6170cec36852c58e3a1c8c5b04c8b81e2322a83bc72920ed029e07380a69be708146f94e658d263992217c1f1085d1fe607887f8987f046461f413b809204ea475c0e711d54a0e39292c4a4e703c49414f11888249ca47ecf1111f9428e07b90a29c0303c470046478a3e191a6b7c09b1add4b4608592d0a2c3010c8b052d580d24b528cdc03d23354c2607580a8a34f07ec8d34dbf81d636fa0dfc0ff037d200e0c48802914b03cc45251a98a1646a2983c20125ad379607e8de4a5a7010496952ad8eee4ab2931c1f724c53a9e1018ea6a4ff048493f530587fa439a981c59123812276072889c9c871a44721522f87d648ba499c771126524a619b8928a603015c14652ff8cb219a424e40158c5e005297ec095012e38ca97dc52125f30cec0704e0f8a3a156470742f384c20bca97bc8c50e854bd645786dca5e700740188472a5e338ac3a252efa27201da976c71107a9121621f84849b1305dc6c481b4916b146c19d86830d9d005600a88b4a5d721ac8ce52e98a424b9e10385d4853b090414e52e580b6052a785cf0b1f594b8e39587210e4e352a970c9f90b76269a96fc73b0e72127a96ed2db197e1a8c66152db8d521a9465d52d98e7615ac1ea48278ac6209a6b7c06d01f235ba89fd13f02b54b3e11d8329052937460278dd0a52308040a6528981d6143c08a52778c1200d23cdc71d0f35495e3bb86e6a353110426e51a38c7e49c26dac1f701f636d2888c3eb25113e56349860b09da1a12791c03b22211b361018416848f091c15646cb8d96037c3664eab8d521da446d8825111e0eec37786329c7b17bc83186a91d55379617d8dbb80b202ca6bfc4b3008a143421f8d7f24f63a3c4284d7f89660114075857708c638f4294499b8aee15f4676499980a6134404849978042126a4c0c71f0bde495c3a149358c5e49da3f5c7ad0fd609aa3cdc79b0ecd23ae0208d7e8dcb1fcc14a46e38fe60732211c1eb01e6361a11bd1ff100a46a2031c0d5018e08b2012c02500da08dc211806302fe060477040638846018c037806d1d8212c47c54423884608dc012812d0bca4a5a211c237004a04b494b817b252108de475823700da018c76f899700e201bc2f289811c0a26643718935079e0fbc21146e39c0a2664036806f1d8201c476783b908473acc4cd4237884603bc03184af201e108c0728063095e01b426d80c7003239ac79282370dc61b946dd8762846f265c0398063095e3c8c21180e51e4a03b495e8e6b00da136c06b80c709fa10b41bd83051bca08da43fc7ed04d5108e012803b00ee1e7c211887f004a018c2578d1f0076035401184f91e4a02a40ec81cb1f4d21fe0128063095e01bc7c4810900e23fc43ce803b094a40dc04c8445234621fc7e84955851a0b0a475c06d004a04b403781ab11c9108e03184ab095e40a2031c07300c6108c9549030884723ac7ca85e50845149e3318598884701cc475806f1f0e3e54818857100e23fb4702852713324b3c21183ef07720f3c49a442380e64034104901f0856255421191ef0e8d4b3e252807100da0d1443f82c29f2b018c0398f949ef70d2c21248eb80e63ee44758025259e3dea96bc5b320d93dee0e980731f4923ae0318025031223ac2ed80ed007601cc03792cf00ee1e8c3f1821b03d607a47bd48eb80c600940c4812d00e601bc03690310356149c4754d5983d603b46ac52d383be4b4a96ac09704821e02969c0e701510f6639d83d8a5a301040ec8138a59f035401181ca9aff077c6bf4f0f8082039c78752cd8eb2141a6acc1831ab201da965c8c90e8d1e463c8852ca59308ec14a52c7858e4192962c6a90c614b0e35483fd23194ade75d92b71ec14b0676d84b7204d4afe25884a91db14aee2578f74932f01cc4cb8f959f2a12c4936c4af20793e5695190329d0b3a5425a8e84804b3e5493684b1095e009481e526d804a3e54039926d254712e4818526d80e640ca48bc323122d41ae83590e69f2b00944cb4eb391aa47324cbc07300da3b6c77084ad1dbd11de391910921b9009e0118019029500969368025004e) (ReplayFast.packedGroup 6 0xf441018172a9cf2f6c2bf8bcaa89b0324a264d11a5c634429f2d3e50b6d53961a086d4a9c7147424e4e5b8e52396a605cc5b07e2302aa70c3f70841537e1c6925487af0f5c1e752bda57a3b223ccc71d0f3243b2a62c739298e1c4a5d9cbb3298953761fb8ba2a9b70fc462b54d98892532a504cdf3035527be50489eea9af31c41fb8c38a9ab0f54a69c1250e2553468088fd305ce4012a67c73b267d533634586c305b5532e1c783910069531e1c994c6a93f01c406b949ea99308140d954c7872a00d2647c9eb0b063282627c7670eda1c9462783f7191d531660d8403178d33b61ea94c507a11606502858119d9531619c82030829522ea458c70a9871cec29f83950e25530629990f2a7ef4fdc68654bf9876476c5c954bd82d20f3aa5dc71107a14fb69f68c70a973408c808841d1f7952de1fb83de93b70fc44ed54b59dae3d740c48fb6a967150c2db54b1981e100c5dc4bb387fa0fdc5d954af97ce30ec8328c72a95b0fdc1ef91f90ed952ae08e811f0e252fb638e8beca9530e541e854a783f6175aa52c1f90829528e49191cca9430fdc991549f80de0354a4ec415079d526e38f8d12a9334c94959549787fa441aa4accd5140e15ec656549398c631742bd89dea9230af41d6548f87de3a72a46c57d1405522e631857d13bd52264fc857d198d514ea298502a90f0ff42095485937a16145be5483963616144d95481994e1614500547f8b0a27daa3ecb230afa26caa3dcccf0afa2802a3ccca70af2333aa3bcc5d0af2318aa3accc70af2327aa39ccd3140a15ec65554718fae15ba68ac71d0e423452a37c71d0e463022a35c2c528d534463928d10a8db0dec161546b89ae19e2a34c0cb0192105aa33c449093d51962f88674a8c705447c55461a88a0eb2a2fc3fd083d5176352914921d9516e2c485eaa6671a8c999545787fa515aa2cc3750dcd515e352945586964a325f6c7270e522fb2a29c5191c1951469458768a89f0ff458a935ca89b03342ec544b8aea332a9e5c26127954f269e48616a4ef1cdc38986078c0e49da699cd330069512699293d891ab1c7446a52cba596185a9cbc777272d48ae2ba8b229d0f48ac46046199d0e1862a23c34b0dbe177c212544584e60a0401a5443a0ea510612d90ba8fa70dfc39487d2a87f1264326543d8e7643faa1dc6970a0d50e629e90cea86f03dc3e352cb910e4b2aa1ac281076508de18d82368f0703dc36c83210f053e7e3918f9ea867144c26e50738e8241cc7b6538f884231c290cd219115934e61fe86a5271d34de15983d49a6b34d469b8d38a8631a94993542f8c5a3db2896d42b225a1db2a16c5b91649489691282c2a64f4c9ca15c5f10ced50a68fb8f6ca84f0dfc918c26124615096a0d841e907b20f41cf54238a321742a10cdd30945507e2b7851d0ba9503e02a81488aef503c64e857713d54f8e39093e2a83b03342eb45818b0232aaa0dc795107d506629085d0a82f14f438954158d4a4f5aa09c4d72823117427f540f8ae616044fb540d8d4a4d72658c7251961502e1a586dca8131c0c2db4d378d4634daa03c7590875501635287290ecd500e46488910c65500611e8785100247fa8b5d16b0f110f660b483d8a7ff1a9436d53fd86961e4a9fdc46b0c49453e8a78742a7f31ca43b453f799de15fc65653f599de160c50353f38d4617d43194eab8e523aaa9f8c37f0e460eea9f6d3ed18cd4fbe5c88b870afe2df29f6c57f18b94fae27384fea7cb14642eb53e38bea1a8c3a25341a7ca4d049f153e9a7ca282450293e79336334a9f2ccc919da15e465053e399a615cc65553e18e3a1c8c38f8c04995f17d435186769413160c2ba857f13d927be4f7857d0b0a32ba4f7c9ef0af228229efc0cd0ba14f76301825897771c8c3908bbaa26f04e489b821aa7b71c7487c53d98d4a4aca946d28d0ed14f5e8a491cca7ab4734460906927514f4e28f849aa7a333a42de8ab4a79f11f494153cd84c21c749e5d39923994f263758e86a78f0d8c161481d8266083c40e4d3b8bea34ea699c7390c121c4a690cd210b7234ca5ccc33905b9297e52f8a610b762e6252fc5b90b7a297a9e2d3c10c2d4f0e8898506a78341cc3a0528781e64a1a9dfc3fd20d61774210928b21cd41ae1fe906b20cd4ef666e85bb15694eee2dd8b84a7731acc9c0912d23194c7e34c931e8f271e4c3a153b798ca4ed62dd8a90a76733842dd8ab8a7631a841a286e6a75f33642dd8ab099af335c2dd85b9155d335e66b85bd155945968b2924ea75b4e0489693a8a757017c239534fa69e4e029d4c6b30e4a1d9a7cfc37f1f3d1d1623e85790e894e9644786308e8b4e943a253a790ee23029d2c8c9112218c29d1c2610bde47ee8fd9384a74317bc38f9074a73f0dfc3968878a73b17d43599332a73716f467653999186206c1ce86ef20e94e5e1ba8432a72b47dc1d153938b7a2e1a9c8c5bd19dd4e3e946935ca71b1ce41ea51e5a3ca419a9c5c37524ad19561bb8654a7131c7c3a1538784c24e161bf839ca4cb115c932538384c20e8a9c0c5f50d6619d29bfd12d0ce924be012892ea6fb0d14187481d87fa207222cc4590c1d4dee28d86e6a6f31acc8c64b15962a237a9bbc27f061d30466088bd8a3cb0dfc8f2412988ae04a48528e82a6eb1cc43264a158426083c50a53738e6e1932997c3e9265d))))) (q (q (q (ReplayFast.packedGroup 6 0x2984a478acd0cce2b2c56387610eb21aa4551834506ce292c34d8693158a2b2453a92f4954710cc1f7932311ba2a8c3318ac4aacf104ca9a93d6a91f298456381bf0d2e4d445654a61837e1a5c54a81bf2ace29829e5d5351d3929d6450942b058e2a12530cacb0cb6298434d8ac494c32b3438e87610eb24734460906914c2292c1b386950866523c5644a61959a1c749e58a61157e2a1453a84031d65559e54a825b0d362b14ab38ac70cb62b3438e90750be21a4c56455678ec21d6491f8acb2ace199c566523f8d52418c9d2888d07de22bc91f5569881610caab3d063110e23248e6553587de54d2ab2c21f2a871034218553787de0a3c1e84f179122237255fc3e71b9d2a8e35485ef110e22443ca861525061b6c253866b154506fe54a8abf11862324460888d0f2a41a40df865b0ee62b1c3318ac52a6e199c56586a92646418c36e83ef068a10cc1f48f16aa6f2afc4618663158a196c563888d2a8506fe0df8ac50cc22b2ca9b86a90ca62b1aa9bca95157e55a4566544387ce23fe1418dce837f2a545668abf118241a40df92b3159a1c74a9b8acb14964f2c53088ff157e230c41586a10d4a1aa45648ac70c0a1a1c54282c512520f7c1f7840314ea0e344bac73907a123fe377837d288506fe54a953715962b3438e8abf1182208c83488c9118620ac40d88ff12ea0fa41b39565265e0c3c162956715920b5c54281bf08264c8c69786a1158e29843028dff1d42373c1da837d0e0a0e4453a8055077600d414784510c9906fe54a83ef080629d421895690d522b1c15482c3079e01340df5569918241a495955678d4a53daab2c25b04f655a2a9bcacd2a6e292c1ba83e90eee10cc1f784130d424c7aa9bcabf118622345668659158e1ddc38e93cb20c6298412d90bb0e16396255fd53715964734566865b0cc619ac5638ac5154617bc3548abf068a0b0436e88af116222344478615250612ac2538ede957f54dc56591cd159a196c56386a90cc62b142f78773157e292cab2956b0dba3c5cab3861707ce22545428a611042476a78bca4b04c20bb41738a6107ce42ec1da843308760e3c8de893f1e2d55ae45788ad111a41a4831932304c20fbc53083e708655596ab28acb2a6f199ca9b5565aaca2b1c12d86a9239a2b343b98663158a418c9d28895111a0fbc41088af0dba0d1421983e72ad32a148ed8a60aacb196ca9b4abf87d20d9cab28ac5157e096ca9b95678cb61dcc563843307de4e943338acaa74b4c8c3169062957f5594562836707d20c5c8e68acd0cb61dcc563843308761c942f783ef01f607e41178f39157e199c3358acb15464c8c354847d274a236aab2c6632a6f473456654f78be2221c44b95370c2d10de35294f7086e0d149eb55638e9e3962873c05f1e3d3e6e3948f9b21cd5586216822caabf03dc8ce4c4780ca311a93dc50d0a9249eaaaec09f066e0382aadc511088a120216fc10b03d2071212bc2df05b6095c342555982424c1a3e1c03b0f85555e21f84a908c54c2e341930aaaab17fc3435547aa8e20eaaa9cff30772408aaa8c0ef00f50fce1f9841ea7b70e049ed554fa1c24782aa6d3052a974a2ca70492b87ee24aa2a7c1090a6e153aaa4c2930c65551e415954491f325d42de88f8aa8b0e041f0477f81da08643bf8078aa87096c8315541870221e2a9fc03d191554f601e953b8a1a322a887d10f00f554e61c383f1077554dea15825b058a0c3aa9ac34508654b3e1f590f0852f08ec14b92cea63b0fa498e4e3d8e4a38f2939c50d24e5428e19090a2aa5f05f4a974ffb8d1e3feaa99c3e71c810a2634f8288a6a71a0c9a94d6f840e35ba8b0c0e922c1492e349924aa4c7046493155318e6a54963b895249f9302647e4517780ce45da871c1e921c51b8619a86e09b8f142c6e346b985921ae2006c067001954be0f594ecaa5b12d401f8078aa5701dc00281cc9bf3060c93984af21520a6400980031bf1468604a91a086db0144875435d86da0d740705529809e0242750c3eb1d41549e1f58762aa4b165c3a5552382f254861c883aeaa3f1a5c3734e399c721d0aa8ec38121f304cc87c551b866a460a41ec83d29c1546604781690b1e06c2a8bcf651dc205fc7c5551581b6037436855138d0e24a43265511a0223f4c79388d11fe5543e04d80a10a09543604e80a10b6d542e74884feaa1305b41ea54cfa98e533aa83c09d0142033c3da550582c20f52a81c7030e0a04aaa7ec3f716c953c6301827505420e4c12c54e78e1e1c041e9549b8c0609d4a0bc2a104b14cfe1ea83d3054a1052688c71d1a2126fe1fb89bea5c7539c5f2529983ea41b264dc05d0291302e6058c9aa5271ceca0b525da5c6526a914c38d219d465e361868685df0b1c1774fffa5263b2494c8eba9ffb497433b4853a32e214a7fdc6bf0d0d1bae375876a9f971cdc99f4fc59ff648a47e248fd91fa3ff27e3d00520220ba47934f1f814253c278cc74f29f93c4e7898fff1e3e0bac7e54f139e260b9c1768f189e273c4c1748fc6aa030ff41fb8af0a9ff0fdc1f054fda98e4952197c32f05bd495629d9254a9f70cbc19a8686a9f30cbc16d54f787de104a0fec1fd02e53f368058f2105da3f32984c045261153d612482e0a9e707f40908170a9e3112c01a54ef81be0b6aa76c10902ad53ae19c82e29d373a6c05254e987aa) (q (ReplayFast.packedGroup 6 0x399c11d831d0a2207348cc84888f1f1e3c73084b31cd51e3e730824512d61b140bd87170dfa1c5438c8c9d19562df465192f504be184c1cd866d05720b043138e1b287a391c5e5831d0e4607343a187f30fee230c44092470b0e16e408784430f1d359e25b84b91d11358611d8d5d863a0732242cd1f25a509166b586c512d600dc0bd82450909354e2868528890b1c5c38a8e610cda189c2428e63090f380473544858c4e575431f864500b2017c7388e1b1b26380c93c80e525dd09160968571036a08246b586c512d600dc0bd87170e2a1c6425b8c9d19562df462e8ca300fa569c3ce866d17964bd48a8915b0c4e38e412f848507f2398c0e686451c3500de38b8715006e001401d80410092011c6b88d531aba19b462584f905660af43138d731aee35846b38d7b0a220c742568245090d25ae047857112d604b40da4dd98a1a41fcaad496fab622c9a4b6c5ef273d25ae04784a502f615c409686f50df625ac4b695c912de15bc7318d6b007601f43ce879f22a244d4aad8e67271e364c96895591bb14e3e07d8232a54b03ac952955aa5c70ab41614b3f83e653b24b7c08f025a15c49c7896d92d61c5466487170ebe1d7438c81fb19a6332c5c195b125ea48ac12d823301f6040c18b496b811e12940bd85710e2e1c642ed896d01be2cfc26a865d0b0e22049f784a3199a4b8c6658b83155625bc4b5843d0e3e17bc09a81310f12097c83a53ef811e1354096938f8ad606c28e9c0f12a592cfe2618b3f1102023c0bd8e631cd649cc6b54b3f8bb612940bd858692db15c43da896d0442023c3ae84d50a3a385c283496d8ae21ed411087170df21c543ae845d12da385c27c865d0b8e1484666868519a6332c667871f22c925b6ae182210f6a1d7459f91e301c11ed6ae2896c8d8b1d7c3da8c4f0cd21b12627c2291c811b163da944f0ae2571cae28c4f0b8e172436280e0989f15c4aec46c5ab8e1ed42e093ef23a6576c35086c52bbe577410487152bc6313c46f88410e2a574c9c755e38e2a3432aefd5df293257862dd8ce2abbf526455d55dd8ae21d5c2f555db8eae0d8c3ae86e6ab8f4b8c66a947727de39741fb8c2aa3a71bd437e91d2a7df1d5c3ae915706c64fba971c71519a51ed62b8812d0dea1c5437d866926821964971856f29c63a4401887b5035d38e63918e388f6b07ec28e86f703961ed2a2cc1fb04654b8e38a9341029e05a497187570eba1484a2c95daa5c7513c2b887152682576438a934102ce15c4ae280e106c61d7c3ab875d25c64fb49cb93ef86821b9a971c715268205a4971814f08361c549f6871927de0dfcae355d98dea1bec01680d325fe15bc0b48972a89f15c4ae186690ebe57641bb80890ae204b43ab87150eba4d04ad392e32bba082437386a10e2a4fb4a2793f6abbb1c6438a93ef025a15c404493412b4e4b8c1bf875f2bb24fb40d6814f2b8d576e38c871527de4b8c1bf93ed2b8f571c9fb55d9844a3902aebc05305a1575638b82d0aba71c545f28d0d080630e2ae8cce70b0627faae7c7150e3257365c88a0502662ae2ae5c71911d157260b381fb0359571e1fe8f9aab8b1bd437d806f00e615ba59fc75d167d570e3ab95c1844e17aaaabc0492aad56fe1c082c707c950bea178e9cab7b1a543028686a29f17d4351914ea6fb0fc4832841f058a4df2addc34529ed56e62ac88b8ab6f115c2d78e82ab6b52ac01a55b3a52216daad8c26125e9546e07787c8a99f03fc1174fe3a99e00d258bc5212a350e0e1c1839e96272c645899323162d3f6e7f18fdf0a1e3f6a7f1c50d0a2a3f8a7dac0f101da3ed2ad7c41d063e231aad6c74f0ec544de08481eb226d56ae74d844b014956a6201838707bd569e0b481b0ab431a9433b559d8f8e50aa368c5210da13fee3028ffa9dff5684ace8efeaabf143caaf55a58fe6347c8b055a38d7e37faad0c1df1dfd52ee9d28a3899230ca414d4c158e0652ea5e1cc91182a100c5e140158a2a00527cec0e500f5324e0f680f519253cf629086ce83a341941f881d09e1b4a2c9204f039e0607640e98f0c9e073c0c0ef8f9c9df73cf477d559f8ef217aa79ecf4903aa3cf277fcf0903a63bfaacec1d91f311fae02182ed0fd64582acdc7ed0f6156661f3843a8da30d0436848158fc6205294dd29b031e060c7c55597a2b20712acac11102ad564e08881c4ab2346ac16d558f90e214a26acc0391ab15636174831b06a1562e3118e9eab1346ac49f5587a47a0d42419d1d91065561622285110905560e01c8078ab0304940bc557f870e0f82abecaed23c22c2aabdc201039555e610281768f8f08f417387c68dc70c8c371511f812e0c6c173911eaaef3fb41dc901eaaeb21343d955738cd649d2ab8c7710bd534a607a8d2883fb04840fe556f809e052211ac0ff046955b60bb8175019200740484c858a2e11442514acf959e32144f48211153d2b3eab68acf041e286aab6c217042626c26cbc4ad1b2d55563489554a5ab019c03483be8dc74b54371556ba4ea0b0a3eac6990fa9523e8be87850a6a53b29e4c11902e94e660b481b2a5eb4bd437493c8a5eb4e643a1529d81de4a7403d52298a6e1e028ddc50b0a553a7e02f828c959b532c01a813f075d2b2e38f86b30ecd2a8e8dd876a952b51f45984a758e3248a2530c74d0d263a7a444c6db111218520dfca95037e) (ReplayFast.packedGroup 6 0x596ead491bf059e1eae3d581c48f33100c1c381510afa1e62b2cc2c72b5148ee34a95bd061e1a8491d5657840e175ab2ac4ef1b79594e05980cb21920b729cdd39b157159463ac84feac9f1c3c38083d0a3170d048c5563582f6051c7ff49db823641b24e7c0f32c6926fe4df89db07fa100c4e755af83be56bab26c10907720a5ab25c3e721e1592602c8f1eac8f1b2c369851b0d1559162c08f649d13179474456438892126ab20c03f096a5842b1fc63f22f158f60cf8172ac1f0c6cb07563b895e5842b1cc26b0fda1e92b1bc07301c200b424e563586424692629c50d03d60614256854918a6003caf94c53830a12b40f5854900190f1628684a718a5094612883c5055958ce2ff8624ac6307b4b184eef88923bbab18c41d043944ee32086d29d131464744464ba276055a251c33f0c960ab425183b70a8e0572b17c3b9052916be2ec85af0b66393ab16c6931bfd58ae3d388711151365e2868d96ac5318fc848562781da063c03c400d801a1202b12c0210121588e2538d90a27744ec90d5621a3560b8ab0fc0f1188d58761018178ac37142c22084de856b0ad421841c78db2071aa69c12329a5349e10386831a4d586636c8354ac2f07b418f885eac2b025c19291a4a2730a5489c921aac2708140b9401180220a52b08c0f100f5583e1738354ab6f1464adb50b5a16a0a6ab06c0f7065612bc00a560985ce226a82dc88310dd3bd607b850f0db214b231cc63d0c713bbe26191a2991f323c77784af20b5323e25384ab1de916062c08c8f0b0a15fc4fd5209875a43c477fc05b028931462c18ce498274e249d39608980b3bfc9044bc398d20fdc6184bc1978631441f88c04975b300464483f118912eae5d58bc10806304a5d5c3fd07ee2eaa2afcbc307fa0fdc5d645558abe15543895501aa022bcc57f840316315406a808afd07e22c32b05c5630ad2094a4edc9bf13b627a24dfc9bf13993dfe7de8ec9030e3dfa605cbb3181558262f78634ac0f531c73c5605936629140998ae8966f03dc59b56038306056ab00c1f702e5576e04b95daa1d3039487455ff80aa052aafed1bb0ce221a46cc84deabf701740a555dfabbe0c52afcc0f1097214bc2048078abef07fc09555d580b25752afac44b08e557ce6c3800d002612024dfc9bf13814dd63029374abe30fdcae24ba987ee0ff45d455ef8baa541c07055ed895227aaa6ec3fd29b957ae5f38c3b07e231ca658c727196157a672c8146abcf007c0198472a16f017485b49778142027c6b1497192e215d44bb41d18696074286cd06721b24192780c09b013e3c0298ec69d2639577e00d802b2bbd579607b87c6933b0344067841913393c367869304abc700a400d8144977b026c04f8bbcabbf0dac14655078e9e034ca8355dd8136027c3ac875b0629576e1929176a44f367c3444f979f6e060c7c14f4182fe3d7241ec38110793c1e1078f411e0e07647cb4f058a22489a77dcf051df55026050809d281157660d38144aba71ddc72c520f81a60344050809f241d573e0ea821a9c532164649499d8136027c48683e906ce250c3ac831292870fa47144913922626741638942ab97480c6cf55c99d22140aae3c03300620e5aae2ca810b7a30baad3c0310a8255eeabd85b695332a7454f93231531319e63385bd15214f069e0924eab3f16f45584c3d985a16ec5404a85950a30f42de8a82950b16ec2dc8a84aa8f027c0508d68aa5b0fac13d830ea8a30fdca2894e0870b0e14098839ea89f0fdcaa394e0a7df0bec889538f8a3632da992d20511394bbe26b9464a5a31c5468451e381fe45ba8ccd0630c66096c14782c29c1712bc70550978c9a19b275bd0d712193a2e4468e8b1d6d3a262d990969ca703c40778e529c0348f41ac415982120562121c23b04860e7248fc7230f6b44249c242458dde0e720ddc1bb2ab500de01b82450302062c0c695cf0b0a1ed40998aa10cba19a45598abb26a22ada3dac719123e572c3da4245806e269c1228d778b7a27ea122c0370d8a091229cc539002d25ae2e380e08f6b2df43af87570e3236e46f58d6b05720b0432e84cb213a03fc70d84331716398c6d6862f1ce11b162e092e0890f098494f42458e3227dc5558133170500de2b8812d048a00dc04781b1036a08943da86c512d61d7c3ab875d0cba0adc159886108660c3c19e8dc3090e0ab24b5c7b50d8a09140968571006e023c0d8875f0eae0f1c15b84328f6b04b42b88037011e06c44b9951912e11b1601b8245011e1974362875f0eae1ed41b0843305860fbc205825b0e2e1c544b58cf71a1233fc9d28d0c92d725ac38b8eb319f125ae9f0896b274234024b5d3250ed51ed601b8571048a023c09687b5036a06c40fb8225045203844b584e719ad25ae01b808f025a15c40d886fb12d635f42db496b806e023c2b8812d048a06d41148cd6890f1d7400f80b323c500de12286c50ae21c5c3af87570e2a1d7401b8073090e022404195d509124d0433682bf0582126421d8433043e449c18793c2891308a4acf44878ae204b438a81b1036a08a42b59340806f091436287170e2a398c3368627091200dc2438d6a89131d7c3ab84890f1f0b0421d44898ae21bd438a86fb045206742b79340848b09144b580830f1e575438b8473089610f436287150cda0afc15c82c10c4e380c70d8e471cc6))) (q (ReplayFast.packedGroup 6 0x1c44b1056e3824658720e7c127039d1536299854cad9b100c8ee56b18e461c745f74df583d237d2b57c7252df158be10b96ccac070ca4b174c5381ea314aad3c1eb2c0513ae27595a6ab1b03a4ac652078a22481ab35c7732cd55a8e3a696a2acc701b4b5856238a1a588ab1ec69f2cc5573e1e396aeab8707dcb1e55a38d2e13fa7dac0ef1f69560e07295828fab0dbc3ea4f9d80723e72acac5952b854c2e28d930a85bf074c16f555d80e2557292ec73f24b9537e34795a2a5d703cc975436d80da0db2a6ac39529a9533634794cc8f07143c3c154738e421d12055c0e90155371e2848dc68ff3063c3fc4c3f803a30faa11c71929bd49563a79254a4bb1c7492e533ba8fe51ca2dac697267504a62da8128a5f322e428152ed8d0a1a2c28f92f8a1d716cca11503980b643aa6fac0e72b9d0cc61989182913f07bcaca4011a2fa1e1c0088df4878b019c0f991e6841b08ec49a87fb10b218bc28a83c5205640e4793820d094a120c222889ea07308ec49a915b0f3a010cb1d8ee12b4a3bd61609010841b08ec49a87fb10b218bc1e2902b041a227e27c9038841b08ec49a87fb10b218bcb718787102621c43f9832b0a2a01ac2228df1113e3b84808927501ee428c77a92ed117e08347de56e3847624d43fd88590c5e024c04c8f27207240f41e284f920554bb66ef819d1eca3e2c02381090f01227e31792790ff6216444f82c11dc14b062d990a0a57f0cec3418e30a0b31c0c9764ef19de24afc6474ef1a5823bc482c52b1a56240c29b7c69b08da13fa54dc7732dc5278e4f18211042e2a6a4f1d36f13c55b36a7091ef2d995c2e1f89706ad030544b4051ad88fa46b2b37c1fb2cdd5c263509498ae0f0e1c8e8528b8e4e0fdc8fe928b0ed55c160b9953102f15c0e15282a90d9d45268a48742ae031aa4209505f894e417ab7fc2a9079d5bf63548725243159ae398874aa5431c5c95054638afa518a9bbc05924d147de8f794e0a0bf17bc3184ef19de2417a6a8c69d07d20d9c9bb4d4f87d21ddcb354d3188e6016428144bb8a4a12ea1d0c61723ee0e82570cd31037a2b826a4d0071e520ba48094d459a8a35243598d4c9a8b1a943548d449a97352c6a886a31a9d3e5e7cb8ed6adf72b340a090f0adf317d435986328c13181430482e2adef13bcad98543028a017402a924aadeb17bc9a696f39e2e4a0ab78c68b0d0a5bbe19d86d29cb31de472c5219a4321b6aa3fd6ef0af251fab77c9eb0afa32722bbc577194227ec2bd8cc89b97025c6e556ed80ba11cab75c56f023251c21d0c38107414e569ca9062add33ec47c081831d9d5b9e16196e5867a0ab2371c2410dc55b8e1f396e1875a1c143a556df8b7a2912b6ec2252d9158ce3489632adb70e1c92351998bde236446d888d111e46622bfc57f163619ac598865d16564d44599457f8afe1494598865b0cc62cac5948b330bde1aa436d8889116212a44479282adb314342955575808a118caba80a8adaf196c619525184c24942122c261111a206c1228616a41717b4374920b0d0d5b56b2a96d38e1a393ab68c06700ca0652b67c3f711a95b362c190ec8bbb0fdc38e876b11aa237c2ee884129c1248e49190ec9ac719246b156cb8aba07f2b64c373087537e62868df8ad8f07ac10d56c58aba55e2b61c1331521594e27795b2aac3040cab042fd8bfe595434d96332496092402b82fd2ca55b063b983e70869447638f911ca35b1cac43d8877235959ce28c9672a9b301cca6c56bf80ba4d842394fc581460ba47e256bd9ba6126ab5dc01f005e05126ebc0cb1bad5ae602e8d78ad6f2acc4ff813317155ad602c8d78ad671a94a1556b181fe4932b57c203067a103ab56c3f1080631821edc0f3083a0f6c3e352a7ac7614349534f0581323c12b55c0c5019e08cab54c2a128795a9e1638caea6bf047c9af42b5856a0f3ab52c2a5081652f2417c677105e0f7ab51c69526d934ce1c68a751a655a861b882872cbd5a7e08d9298ad3b374c24f569b8eea3a5ab4ccacf04623ef2b4bc71929963a6c38950ff8e6e0aa487f94bd02d21c4438586fd0e1e15bc692851d040e125c07094c50666020cb3f82c2ad2b1a2c27c8314a5571a4c95547bd8dea1bfc3de569380660b6c170833b1f295a463069654a283011407381d522814946446881b24a2185a73ac6971ce95a3e1f8820f1c713a5e3a68e96a1c34e14870935c9b1f1b0c6c7568d87d6532c1d9568b87ce0ed2b44c3e7157e016c8785687871a05041d85685871a3922b41c20f24c15a063a381910f2e232ab3fc05b00a206c2b3ec38d287959ee38e8ce2a84b509436e56798d3e549ab3bc3eb04f6373ab3ac69f061a4d4c281494187ce0e3455f8941086559ce2258e82ace32adc0998b8ea7cf2ab40998b849337266c9f385831991460605085192301545e3ac8761086528de7c48f6302fe3b7a517c1f5299d28a651b8a29275a28ba98ad3151409508e10094229d83545cb388f33031a3b02b38c18703023aea98ad31513f559be85785d6acdb1c0c38883d28c6f11f431b566b86de10ca778cc8f096a3bc2b34c6050bfe19b2444c5ef11114a6e3d4889c9eff4a6c7bf5667836e0f6c2db84d7277159961c082612b7e0b1c17981d9074143e61bf90f8acc71d3ca93c7192a4d598635186daa387470c20a565f8d3a1892b2ec6a12aa9) (q (ReplayFast.packedGroup 6 0x338a5adcb5b0b76295250cc2091e1920e62c28aa08dd7026c186408597361d6c98185c9178e0aac0ae825307d60fa404285710dd653841048c7e8dd720ec41c882b20d24a143758ab9107b06f467040d7884247bc8e6408587d22e6c0ae85710b92035c41e812d02d21cec3b081af183606c44ca8a190e2215bc2e3808501c120f612991c707d22e6c0ae85710b920fac41e8c7e99070fa49008c8298ff31fc1ca8a18907b2f1c1558b9b0eb64c0c12983eb04120fdc41e8421107241a487d8a669737094c5cd91c69e17281c55d813317252e6e1f5815d05562f1c7858b9b2b9a0fdc87d88df108253840c581e1134d2e6e5e382ab07d6094c7858f3f137a3cd452e4a67973616ec5334f3faa9e2814aa7883d041e2ae279ac3f7041e16ec5cd954b21f53c2e3ad815d0ae24702724c70f0e1a355e0b6812a988b31142dd8a8c98b71cec62d4c7f82d206bc9cc804f0295306e3ad95c094333924a1e833d08290f66a718eb886631b246ff42ab87d2094c63283e9276905761f4815d0b1a172450c82ab01af05a439d807100e6035c2b784150e220f62155c15d0b921d6c2c685eb0b8e089c50c83e9066205a439d81b118360aac62dc56f183b59b419e905885571d84042c08508a2112427f408582d20fa4545967f010a0134a7182ab079e452c6414c1b882a0ae4a5e4a8b81a2531c545433187d2527c1f583312296105471f833d287a0e54aff92e506190cc60b483eb0ebe1d54a7394bd298655740a595ff25ca006c198830c978f094c61e4a1982ba094c1f4893314312abe02f8d5694331d6c2e484110b1a17ac104912514322f1c60d8aaf18392f1e5e38a6b974e16ec5354bc79e1a316caf59144943308242c68a19178e0fc48a28fad2a9a2b825e3ca190b1a2f1c5e4cbf90b7629ea5e3d6cf07ee29e45fb81bd1f59286650c8bc9178e2abea5888d4943316347d490231426100c0de8c7e8f1b284c3c6481581e60d4440a821c942728645098a9e95171cec8ae9606942f034420a4a13880629b20aeca131516285c12983eb0eb6051c2e485c702ba01bc2b58aaf1ee217ac03591251e7e01bc1f4875f0eaa1d841728dd70ba6427470b84151eea038c0818ebf1e163bdc2868f5b007207c418f8114955f44941f5814707d23cd46eb8e17155e10547854f358eb617aa713d3e713f105762e48a1707d21d6c0ae8d25094708b42f5415d84a6172489285c707d6051c5098a8b142e151c1f4875f0eaa1d6c3b082e50bd6174c07180ff01f6040c7858aaf1e7e3cd475f8ef709463d4c1dc815d22e24a6a557c9bb07ee2abc09989de955f16ec5bb49bb955e5c544dd44a38ebe1d5479f8f351eb63dd475f8ef703e2019c18f803923f23dcc9448115113a3ddc28687ad1ee245f4b05845109452abe0998b669427389c5458a1704a60fac1f485c9224a47dc5578f4b0b76284a7a5c20f026631fc0de81471e7d2abe8fb8a17155e094c2e491251c4e2a2c1f58fa1037a284c09981471e9547de12991f7151547e62858114955f2a2c12987610eaa1d7c1f58a171c4e17242e980fb155d47de2dd8c44955f17248928147155e3bdc0ee8f3e9c4f2a2c12983eb0b762e72545ca170eb62aec71383ef23ee23548e08a8aa3ef285c3ad8abb23ee5b3c8e08ab8a3ef0fa45484e2784a60fa450b8abb187a2a441fb9022942f094c2c58a1723f2389c55c96cf1879389e8fc8a170b160fac1298e27137a083c5c891f716cd389e713820f026620f461e4e27a67e5734b8a8e27037a27e299fca0527b627428fcc253238f578455d4a178b160fa463983e907d6285c54842538b82094a50bc9df16ea303c50b8c709e332d8c8df8b5284a7094c13e4aaf8266281a2eec1d70841094e12983e918ce0fac2ee8b870bba0fac2de8a5c8bbb2abc2de85dd15012abeae2928507ee0e0470288d911be206c420839f0842074c5574e05a50a47e4aa246eb98e20fdc37594fe98271c7c609425384a64e6a641ce3f061928a61f8957e94330fdc1f88a7a93574e4c52e4397abe2319a13ed3911575094e33183e907d619acb8d937f0b16164411881470aba172c27587330a761d7c3aa865b0b9a381486a8a19238e09f41298fff24ea0afc15c830d2356183c6418713003a0e5a129c3e90a761ccc1f5971b0aba19ac9bf865b0b9a162c2e58e0514321d543af90d5238e09f420884d70b2208c40a389ab04a626fc77c427daa1a0fa413e933e84a719acb8d85910b164dfc3aa875f0a761ccc333865b0b9a43548e384d71452381436583092ae6094a4d5c9ab135a4eb44d842538eaa1d7c29d85cd0b962864275950d07d20b0c1298ac90c1e02bc05895ef1e320cf44df900ba042402c36c9024a1ab37dc86a81caa6ff1ccc29d875f0eaa393c2e68df703961c4c00e85ff1af243223b6d37f0ed95c6e3ad91c0ae33083c41e570f89de140a13ec3e9293e13ac27794c72e1e02c413e830cae2f31ac3598c6c9c4f389caa251f7a3ee43b2b8aca8102662742b89c8192e2341a4982570f9c7e4c641e7570d9eba3edc0be8f8299070c3416182e301960242564c2b726320c32192c329064a3f9250cc35b06d257ba50bc71d2a39278e4f18c831592083c50b49e59432279410989aeadf32184156833f2aa9553eaa79284975b074ca704bab97562eb2aa2c3f72a89588638286fd0e16) (ReplayFast.packedGroup 6 0x5706163942aab77083c7bd55b5858e388a5e6ca6f0b762f32abfc35b2aa70da4070508981964222aa7c1f702ed553606680dd0459552e1c09230aa4f506c1ea551393320b0a563c70d0e222b1aa70d6bb076519ce1b986729e9708ac2f5401980323d2a8fbc01923ed457600c915c8a8700642a14541803215027f1c0191fc5115e00c8456a073006481c4a8b80322a2a976c01925d9534e00c96fa8cab006432a4d638032358aa65c0192d19531e00c96a0a30300648c0535f80324d7a303c0190c0d49de00c9276a1ff006487f54c580325a5a699c0191a65363e00c8d8ea93f0064b2450e78032439a8c5c019231525ae00c896aa8c30064a62437180320dc2339c0190ce50d7600c835c959b00645664b1780322c5a78fc0191e3d511600c94caa8370064a63541780325112926c019249934b600c8d2ca30700648c151278032449a1afc01906bd385e00c8e169b5b00646d6436580320d9213bc01904ed0a2e00c828a81c300640704035803200d2a01c8a111314f9e38c8e74a7b756c452d53b58b7a32829d6d5b116f94e4e45c864ca7233c4436d537f858e20ba9bacca10b7a2a8299fc38714520fc47a290e3084204440eb81c50eca16fa977c6a125dd4cce114933aa62b2e7498a80b2a6431a5c2f5945301f649a45ce93158042428297dc6052a254bae26b95a2a52f1a7c9b64c9f993e16ec55052958f2a56ec36e520d9a6213fa8cccd312191264634984ef2caa1a243028d7492af22bca0546498032192247cc01928c1239600c8273288a182c2a140d59ef6506ca0540c7858a5972037c7612bd101b608c8172804b534c0b9401992ae19ac00c40238bea4cca00cc02511ca00940118019028a031c037806d1d821edc94b4071857a0ed200ac32b0029009e2be9680804b23e4038802501aa0af40138abf20e24522013c027132145261f389898ef208a421a497b8d3639624bcc6931cb101c64ab806d131201c4332865d058625e44bd825b27413c368198ff30c5e41024c8c02500de01b411481aa92cf1a5cae9496382660d4a4afc6a3281524de088893692bb1434240494d868e24aa49bc5a5038914e62d4853892571c7c351914880c702dc03c402580c6239447c8025293e255c2ca806d00de06cc49b894d04122644786892a926f08244a680d71c7224da4acc0ed01de4832012c025131124beaa98f8a80c705ec0319295252d018e0bd806280e71dd49724025a93e199c331892f0cd6253403689670e5200944b1895900e64d7446e87950dba0d1432d919912b901ce03980710d421aa4352895d26ea257a4b3c66b12cd24be335892ea5cb1a64a93529b8bde500a406c88b112a461c40688212cc94a4e1599096a51f1a14345833b2b214a2619c9620a45748ac59351f98f76444a8fbc09d264147d68fa8f2501ee3c6a8fac0e901d6403a8f7c7570ebe10ea007d47718e10036af9800f0019416e06784148d7b43ec82d850f06421b6435e516d8a1e4baa859c1092165457639d856f1d721c243888fe2a29f1c84b584fe3a5263f8a4cdc99b262944fe2998c6488af028422b96fa8a871d3c38985418a86150401a4a75a0821b64808445788ae29d2894c69f0a0d43f60fc8232a0bb1434287850b20b943ee28786d90a5d42ce0f995da9f5b07ec2f54fa18e86230c450914905ce19da7cdc71f0d464e247be93a1229223243e3879501ee1b6a7bec71f229d2e6e2ff8b9a9ef3022454ec22702092a261f483eb15722a7456f8a8926ae2992167c24106460b3a7bac41d0ff93dce2608e9091e323c40f481ef1ef923c64788f788c97061c3254f5b90c21a1a7a0cf411dad24f61f5893c9c0f24a489483d09bcf588c7038de69ea707cc1dc913f2c053d2e04f92fa9c5707fc6fb4a1381de0194190851522d9005607280148f1b1e345098a8c969f43f47158cae969701b402795b4968315e45914b3996722d2c5a793a516813cfe30584f50d193cd6047866c8cfb1c3433e85b69c0b270c5eb857d17c936ee28781c69a9742ac44f4d45807603b40c480769a330afc1da4c7f812e0c6c8d2420da0823f4c81e9033041a3fca5fbcb270afe2cba5e4cd451a952f1e9038db12ab52c5658a9322973b140c6dd84fe973709fcb2f4b7785ae1834a0b4b5b81120b0a570c4ef2c592b1eb5e864c89b30e5426c4a798c1a0962533cb7714b206f45b1482987e220a4514430985fe0c2485984f91b7920f6047858f27311f0656385bb1a310aaeb3a86e684a75374614415d84024492042c08504a6335a042c2530a8e0fac0ae82ab126602145e383f114ce20f45708b5b173a20acabf8a7907e22e74415957f0216206c9c28047070e3c340c581390f823e6c8b8952e94331d6c50c85ea96b720f455d872307e22e6c8fa4ae197260fc45ce882b2afe297453cc1d31e1920f62a38d0d2b9a05ec78683f1070e176c982928f1f36236407981eb2a5e20ac8be957f0fc220f410d4a67810a0aac5e383f1070e24cc12983eb14f2299c1cf881920d2461cabf930515c129e604282ab178e094c1f58a7916b52e7646c928496b71c8c1f887431186230441590692afe4a1453481bd173929e6391838706a529aeb8990dc810b0aac1f5808504a624cc5358bc916b631fcaa78a790b762fda63fcb5b14e231fc5f281d31c0931fe5ec81bd289d2e6e415957f037a)))) (q (q (ReplayFast.packedGroup 6 0x5441c382c71e8a0f941f7843315aa0d140ee82f08f3315e42c28a1113a627144da8a0b141a0e1c20182c70d4a17c4417453b83a2197439f89ef0b42453c3a088c11046230c45089c90a76106c3cc8be117ba5174b59907305ce2bda3ccc799160f5dc45004799a76a1e624e4d77707ce33e46838be70f8f453c8398cd5140e096ca3193c9076914ee8a78741119a21044609069069a14ec5fd89c9178a58bc5d7453b8a7631dcb668c168a7741dc9df945f160d074629d81d119c50d3687688c311421c7499586a528ba2eaca80942b069a41cc1a582c70f8d0746ab381d10e3a4cf45ee8ba515ee2f845dc83f72c154cf638e95f118da2cb499e945eabe31c7435295f1290e303c58894b12c0d57c65d5841283a330ec6838b3317ce0b1c0e88c732acf0f9ca4bc97f2292520e103907099c714ec32e873f19c6442aa18d0ed119a2104464879518da2cb4a4b86de99c750c4a4183e719c643b4461888d1142559c5f08af717ba57c47b655678ef2106cab393b5156a16ec2e08cdcaacf559c3528cf299c72f9c3918741118620ac4508cf91a0e30ec5998387058e388c1f285ab0b82338a57dcbaf2ef62beabbbcbe70e461d0446188cd2eee21045a4945f192d520e2e09482aeef20acbbb5743a9022f9aa41c74711865e0461e9077290320ac56654318b0a520cba194811386274450382c70e46100ca18453b8c4e14ecbc4c9172f0f335c1f3922d2eb6510627588f88a77197439b86270e7e1604ba487230e82230c4468cd70a76473c3a792cf0b46442c38c891709d60f9ca208713071e0e44a229417076a01745a5917eaf0b2aac2dd8cc6af070a0402e83b4af032f642dd8a70aeff1d0446185f1227e491a582ca3f0b762c12bbec4972e492be651e85bd15f15dee5e294db869647f2a2fc34b083e517ca6d57799a0e41dc61a5777959a5d9ca70577587ee4caabb9c4eb19ad4ed6391874111921e5446188a120e617c499586a528ba568420193b4aee330d466784032e0d4f2e35288af11b24f2c36e54418bda1c3ca208616aedf2aecadd8b32a92f517c36c9496aedb333c0a88a00aea7486c2858d5aa27f44fc6314a47806a0384110975291f3511447c4917ae92335c63395c50e4616941f883870e8638e446188c11056208c8328a29122e54e24d0d74514520fc49b481d7148e5c1c4d0576b825e07322fdd76719f10736411815123a20efc11d8329039a1fcc3c085fb0a6a21e2bb4d36719f15d9e3529496959b341c61d8c73258e2cca47ccacd005e23e2bb2c7590eb60c3abb1cd031a162cbcb2c8c36aec31acca4b575f84524524baed337040606cabadc28102825a2aa70d4e118e55d663bc822905995236a468cd097b72f6c2c189c2aeaf08a40da575587d20d9c4bf5753836a04640d955979f06061c76b4917922e0ef40f781d70222565c3f95751863a4a7250dc5bd14352f06430830e8abf157c5e0574f98622f746798b29258e31a25f5c71f17d5299e5338f1898a331444fe574d9c5607fc0a683aeae4b1c441c89470a9c32c44607965918d9339e1c794e097d71c843918bea97435c946734aed971a2bb45b7965917415d2ea8a8418ae932f6c2de8a70ae8f15e46655745858e43623ccc9fd19961e6461857438b0a27f2ba0c1a508695cfe08c9612a85b50b4593573da9560512b9dcc8509fd33ae6758583140509d6142827500695976235965cae730a940705737844206aaa61c7170e9a17fca61573582ca0f3a617cc2b0aea30bab99cc850a015cc67708f6503123ef2b97c519173908ce06680dd04655cb686894aaad1b5a34665572b999a15f44ff5729a1a2530ab93d41d17395c962de8ab2ae47498c1e7425784ae1a22b90d71b07a95c7e92d82612c095c7606480cd0ba95076064941ca897067c1ea4ce5a8963392304c3390c115c6e1c6817302320ebab8acf8903063b7ab5ac4ff2d6a140ab88c9bd0afa2e0ab7dccd52d9f15f450356c9828e3d92b58cceb0b7a2ada7a5cf4b01c13a6e8e18e9aad5b4824b5d816d22b95a8623484fead2f08ac1b98430ad1b15f44fe4d338e720aa4a8287192cca34caa82c3952a095a1e1fb9106ad0305840d8559f871a592cacf811907a959fe0b08034aceb5354a74566585025a1ab2ed41b1fc5567ea0b8abea59f567c672427787d60e34967827707594ec69ae93b128bd10de3bc8229086d14f629e9276ac9308acb64562194ea40f29dad5e50db54cce8e69711118144de0be9136a217035c65548c583f2442c11740d7918a035cb108aa1276a15c464f85c1266649629f6c3e7272d3286114843081af094c4629621195a59249f680d71542084c650564984a631742b880d704124962b10cbcb195a41dc60f560b8d4a581e1639326abe70b1cb5955f1a8ba0b9cb5955ef86ce55ac99748c5918a32aaaf4c2c5241523164628c1f195a2f2c5508b7d080622f40ed935492ff1de44bf48c59956327c656871d183e2f2c6548aa108062314af4883111be1da49918e9d0d4232945708ca6abd32a848df95a9036e0b142de8ca12daa1de4653963d058e2c6a462cbcb0806317471c81d7118a46faaedc6052ca9231641688c52bb557863529294abb71d0c8e6872317a953761a5945e8d8f1b1c36480e084a7094c5db82532d5a3032129c25307e253745ea5393a72637fa1bcc3790dcd) (q (ReplayFast.packedGroup 6 0x224446188a110361c8c2528669032a27fc50189bd0bea1adc351924512560dfc9c290dd1f3e18cc318834f0476011c29b854b19120fec7a24195a0ce230c40d87231776009c4be81f51715009e0a890671182208cb8588cb0f2e23243ca88910e4617d435b847f12be3df4351892b2cc218cc1a78069052208dc8ff820b1002009c0ca862b007658425ddcb8f2ce24372200cbb918c6277c200873f0b3e085235acc6b18de008c62e4215842a55b4a314401977219742528bbb0e8223243ca88911186228433486b50bb6100463a8c790bea1a8c922892b2cc218c4285955b01ee41fa200c6691776199463589df18de31a43a088c9112217d4351863300d21e54b30892b01ee3df423f88c1104641cc7cd911f08025c1a3e8c27b0fa11ad639f859d0cd2318c4ef9463042a05dc15c82bf0996036c06e86cf04190856a318177279207dcb98419382a2009c0c9820b042a311a23fc5f50d6a11fc31846b78bea1adcaa44c259602257c612505f84fe27820fac8c3103623049c281f521b9416e187831710c255aa7e2c1e11ef5320697786e68693083cb41842526ce5b441fd83f906920b9c7118fc9285528561079683077206524f0c5f51efa1a8c49582c50c660d14186828f2ad5085e10b8a1513c23202782c6a320be59821bcc69706f1035e39f80d69e031d3c6204df98eea1b9a6ddc0f721f51536393854c80df1d540374d9781ea365a699c0ed1bf125e63a68978889b113484c4d278ee6250a68ac3c32dc5044e089948e9a1f01a4b264ce38a1657f214bc069052d325e032910e991301ac7824c87871a482263bc5211a4d315e1908dba989712bc9534c498e4643e260bc3451f892ff6079961680df1d6c0374bbfae5633fa562d1312b111f0e0c687c2952f48bca6340238e56008a0fac04710460dfc96a976a839b117c2f98614825f19740e881470e7e189c2cf8f650ca6496c8f585f1028e3d943a392cb118623044508e2d135204bc0f081e503b63ef47938fa91bae55340fa8e16825f0e6c02389a7155629c447b812f0e4207324d4c1471eca29744de8b571706076ca3194f31f51085e54b89a9042e2b12108ca6d04222efa5fdc0550a0d2f1602e8da095f74f240ba83911ca12b261b3893d04f62b246d04a3393be161462e491793a215f461541d183a22bec48b8ea1127a09ec1b387d126324a2416181a30861245e57d81d1127a05041f5869f1e0223e413d8b411d421c1438896770c4e28cc24b89170b1a15bc2e485c71ba22ebc0704a338cba074457d893d02820fac34f8f0111f213ac61e96772f02196439f80d714661f1ca3c85791e3a1a946684a3383a259dc57d8653127a05041f5869f1e0223e42758c3d2f02453c32c8ea106fa1d04464879514660b1492f827b0fa20d1449e81410d3e3a8438787050ca60adc36e86a10c9a312c45c84fe94671d04461882b2b5241945194baf854e0d6c1614ba988d2141a5a0c69f015e4c42583c20f24812b2602a804f15920b0a57dcad303a123be39b870f11de5112569c69f04f60fac49e8ea1071e36840588317062a0d6c1714a3399125dfc64b49ef94662b746038c972d1e315a3ccd1cd2bc223220e8c6530cb20742229c73f29165bec9998e04886f57aca5883fd175258bc5d241dd8e325ae4a1a8d7883a307440ee843708a60f9c55f96b1057a25fa229c43708a6077221bc1d128de46e44e441dd886e1ce41c682a907aa1e6421b838d0e720aa41e883d504060fbc0e88719238607740b99675023217b472a825b291a34549e28c8714425a0c56941dd8cba077221bc1d128de1cfc32e910b086e1d04461882b1391274e55b8be312c325841fe8d0a93935d8c5f149c5809607324dac59f0bd52586b418a0292b731bc5f18d03165e5d1461b453b97ea16e45fe44378b0a280a0e8c65d03a21ce41c682a907aa14eca1e966508a60f9c55f964b04e6498c0cd8199086e01fc22b871900fe35e4b2882bd2b3110de39f87c7086e4d02229c38d0e720aa41e883d50406114c72a920103320b0a229c73905520e341e8845311db034482d4453871a1ce415483d107aa080c8e195052cca34cca0b860708a6313432647c785e232b229dc1d1071a1ce415483d107aa0fbc32e853b0f8e0f9c55f8c3f11da2352477c4970c9923b655f825b071a1ce415483d107aa080c1f3971b0e3a0fbc4da895b0b0a23bca1788ec92b72584a17895a936b5a241c6873905520f44acf8607092e1b449b947c78a760e3439c82a907a20fbc0ee947f11a907761c6873905520f441ea820323864804692841503ba03441a6453b871a1ce415483d50a761e661f38abf187e482229dc38d0e720aa41e883d50406470c1f787192402349420a80d103ba096c1a680250bda51fc9658a2519125a0c56a434d871a1ce415483d50e3205b4a1c941683bb3954a9482c283a31974313873f221607440ee853b069910de21b9478869b0d348a787990e82230483493d928622f823ccc57928ee2d04a3c945717ad0d361a6853b87ce525cbc4434daeee0bc62bc8cd483bb074432e853b229e1cfc88587990e822304411859f03ba0d341f3877905e22c1c5f0434da29e1e643a088cd10820d3457d8799069a5de20eec7992eee341c5f383e7229e1d04461882b100e1f1c0ee42f1a65654d4a2e41dd8ef2343c5128b3b1892) (ReplayFast.packedGroup 6 0x30ea0fac74311921e54448839905ca2ac42f8916520ea07443348ab303ea2ada1a9c02706a6277c4de87230e86233442088c31056206c39f891f21ba096c4b1925b0d3a199499d808526fa27424b1c7230e86230c40d90dd123e011c460882306fe4b5445085f11c5a459412f89a1248e0e142dd84430f12005c43a884d0af2118a23fcd77134d0d4e01389630e461d0c466884108fe1c8c3a188c11046230c40d837f06a6475c0c08e5b1575258e3918b7515220dfc4b149a998e652c475949a1808e1d0c46188a10be238b48b2825f248e043c2218cb32255259639187431182208c1c383f1077a061471c49618e9e01ca4acc2c52b5104be0979748929b0fdc5d247d192ca563c64947458b4651c20c9d6c313bd04be3ba963d2f01009e0978193004e0b2e2e09780832704bcba4413d9762300c60483f726f104be0c9812f059604f40e887230e8223048348d03119a210468392c315ae289c5838d46870710fc62542cb825e064c16587230e82233442088c120d21dd434b93b113dd0b2e09782cb032504f6391812f027a1d021a7d72d02890b2e4f193671a0d064e636812f8e460b2c0e8834f0e8223243ca812f070625343a2412f869e0b2c0e881930d3a0e0c3a297671a022d3c097892a8e8b25843a243838e460d3c3a088c120d21f42165c19307060b2c1a786530e461d04464879510ae2536bb388ca85970e0c391874111922244461881b0326009c13f8653010a0b2c4a697671a0219944f0494d926243745c74931ace2280a465cb3312be340242bcd0b2ec233f2402cb1118de31acb538c0e8fa331cc9ec8c6e8f2f1b2c82043bf8ca631aa1a7c66103250d2660782c7162107d602586a31efa5984318823d03ea588a165c669069d064e1df81d105961f440c98cf12ec233e20c9c3bf03a20b2c3e89067119a2104464879503261c8c8399067119a210446587971186228441586d7159a5d845958ab3069227fa0c9c19313a65d9cbb747ed96564b1c61947d18e461d0429cc8c310565382165c3bf03a21c8c01385470fa2419c461888d114220142f88e2d20e64f043f6804b0a720734165906b187520164fe8ab1041e5da23f6d06711920fac0e8866913a61a7cbb3933525291f461df81d10e4631a46358a910e82230c464888d11221e5492787d118ba1fb47828c6e8fdb1a7c1f5836b29ee5c5c63947d1918622347b6924f009623243ca8c6b094a19a463792f12cc216ec7884539994a5d8465642cba0ce230441188c310561c8c1c38a2921b20b2cb6d92d5022e14e23a2cadf2ec22b622d3c7052e4a1234a2243bf8e46009c3a088c31036169c35b83bf0e461d04460882311862284415881b111a151c9278f6d0de226f452e820f26ce2e4a378d38708011ade6348b11270e2dd22d3c7230e82230c40d802707060efc17287230e82233442088c11046230c450882b103622342a3924f1eda10044de847f94ba083c9208b928803012c71685f10e460dfc86e825f1f3e4b54221810f0f161e2440288750b4e16a4a328e2314520c9c8ff43bf9712496c86e43838e461d04461881b16ea277c8eb8a90869f0dac34c905a804f009c5f0834f03a22fac01387411182208c5008c6d199e5c2c61a434f804e2f840138747027b230c40d8b8d23d24372097c345058a54b2013c13d004e04bc3298661046f2f2c5eb8bdf27c62f8a10acb5717ba082ead88af6825f1cfc013813d041604bc336420b8e7e167c32c8bcb17ae2f7c23e9087206506466128c22827b100483388c90f2a1cfc013859f03220744105813d042a064a105c6610802082c83388c11046230c4158723004e2684ba7873f0b3e4f0422e95c50eea50ecad192591f5a30f42738dd71c2d082e0c8840120ce233442088c310561cfc013859f07d609ec34c836b26fa0c5c93a807f0e320fac73a95c48323100483388c90f2a2244391873f004e167c0c8820b028e04bc7b2866d2d6e417c2fa895f0d462c6c3a28b2284171cfc2cf8a03042a33420c8c73f004e167c20090671182208c46488911186228439186d70cb219840c890730be24f04716804b028e3d94b5b89a90d6e0dfc12f95b11f3e5c7c96a8443021e0dac3c59011102e0d548d889591e4e49d477041918e7e167c4fe82151995009e200819103a22fac3a088cd108223243ca802713862f7c538820f084a0d143348be312be3df457b82c50fa10646013819117ad06563658f6683231c8433484010e8e233442088cb0f2e23243ca88911186206c0138be313862d5c49890cd025e29c45ef81332a3a083cb41847f129a257c7be838323fe064440283c4804f009c4fb80270802419c4648795032a0744334813c83eb099c3f68856827b3344666895f1efa24ac09e8b22832b009c83388c310362e0c8eb8aaa804f100483388c90f2a06540e880270cd2064e4ff8a0312be3df449589b3027b0b141a287d0804f10040ca81d1094a19a433280270e4605447439066804f0e6483388c110461c8c378853725aa009c4be8cf120e627149e040278e46054483388c110461bc41df85350a6e232c3cb8027052204f44c18cf5142a41cc01e8959192d04f60138cf50e46054483388c110461bc41df82911192224423f91d107f24b5429a853711961e5c46188a120e64f04716804b03261e2427b813c832b197420090671192))) (q (ReplayFast.packedGroup 6 0x257c09e95a309ae4d3cba1412f8e8623241f5869f025e2f8caf08be6842b08540138bdc842b009c20082cb004e0854013847f0e422f5a23fc02708022ee43a191651186230422e88a120d22f9c4b28be3129a3a72236c3ad07621d843ad81410a0e49a4166445389aa1a7c32e973a8803009cba443b384b64bd2039c4032645009e013872300e61d0c46188cd1056210420083b31869100639180270e862304834930515b901ce6368027804e01cc3918743119a21044609069118620ac4ad89c5076728a40eb8421248257aa1a4c1e12481009e3308026862b027c04d8314804f01cc1a4802707660a1c3918743118620acae283f114524b1c5838e3887671a5c39180730e86233442088c120d20d2401383b30b1a49643ba85c104124ec421083f118890ece1a48073010a1a5c3918743119a2104461882b111a4b3cae285751ed901ce039847e850f16343ba85c1264101ce013834908020214039922f050e050409f8a9708d623e2143c2870d3e0ecc229870f27f5114e143922f0766532c387828880e70d24633840100e6021434f872318de114c63988dd29623a72200c4010e461d0c460906918de50146394453934231a2200c4010d2e0d240138c670b1a49642e08227262a514a200c6610692021434b80270802319c2c692590eea08842e3835f0dce1a84a4c8c7288031a6404f809b2bbe0c4a1a4c723004e0d243a188c31182233441590691082100422989610de21fb4236869b0e461d0c4668841118241a451988570eea2b32519c7230e8623048348ade8fdb1a6c1f5828726fa2b5c4ad46f18692100422989610de21fb250ad259237a50ea4e2cab7281a2aea378c7230e86233442088c120d2271467c86f107fa3a7467a49c58d3e0fac3918743119a210446090691186228441585f122ca41d412d937d138a256a4b0c73f142a1c8c3a188c31056258491592c7185d25863918ce50be241d412d8743119a2104461882b07d61a7c9be8c2e92b730dca068c3a8bf703d42944453869210042fd89611466176c3918743119a21044648795118620ac4ad8b4f0b764cfc581895f08a52d3e5409745148925862fd8a330e460d243a188cd1082230483488c30eea1a5c9d897428bf710041a485fb0e461d0c461882b07d61a744668841050e4df45c38b4e8bf71004519834912c20fac34f87230e86233442088c3105617ec839825b26fa2daa5c3d767187517ee2fd8cf492c31dd44b092e5187a10441f88e5e80e701cc3858ea096d730ecbb38c36946710041a48a3316d65714ba28b03148a4dac5934b6b8d361c8c3a188cd1082230c41583eb050e4df4ae24b4f8cc230da519c7230e86230c4158a332b8a5d145149369160f075c5224a3387d61a7c3918743119a2104461882b259e5714839857584b64df2193ce2d28ca388c1939400880315d4200872306921d0c4668841118241a45198ad70cca215c56fd40d0f8d2b6660f857918552b5e34d87750cbe2b369d887c694671cfc50ac6652681215e6688579195115d620083490aea215a236c69b0b2a1944236936f0a0e321488984d490af199432987230e86232444888572ece3404656802319a927be2de8cc892c72aac559847d154115d633084018692009c20089630e461d0c4668841118241a42ba8b8f281a2e4a2bac9ef170615d45c3496382f6258c39187431186206c86e882b1562076c5148c308de31dd437849e1ae8e328a200c349004e278420087230e86233442088c120d227bc5c79767172527be3ba869727622e4a378c697276233e2200c72302f6176c20087431186206c86e8ab103c25da2200c7230e86230c40d90dd123e011c460882306fe4b544668841114220ac2f893c11c5a1bc4a13825f1f3e0e142dd81e1080214d499f92610f0a0fe4400886323fe50aca198e2293c326ac1a4802702f64b3c391874311862334420882b0de216f42dd933f2b891bc639190732782012c3a188c3114238b42f888c1104620ac40d837f21ba097c7cf92d50de214d429b8cb482a70fec0a983bc8d6f295c2dd8b6a8d6b0fc451481d31c7114e632a86e683eb48bc49e8ea1222205040fa4353818a03441bd434986a60d2433286530e461d0c46488910d6a318a1a9c661069331a429c87230d6e0d2439185f120ea31bc5888fa10d460d4a1a4c743118622848b2845d2b46135c1a48e2293a7321426a49a1934231ba4e2c45d12c91ade3918c670a721d0c46185f120ea096c35b83eb0e862324637869f1343578463946b787d617c44b0913f248e0df41d6453998ce31a435b853928ee1c8c8b2874311861174450896518de4ed463949658d3e1dd41b58c812b451ade39187431186206c35b4539894a1c8c3a188c30a722dd439191650e86230c4468f6d0096228471685f11182208c1bf825f25aa491c631810f0a6a432a29cd2b916e907d62359444804f009c5f0802718da4ccc683402783ea009c39f8e0505962f6a0fac1f50a721fb63918743118241a44619305290114e60fa847f8e4614e43a1445383a21fb21a9c1d118d507d60fa847f0d8a114c01341f586a607d401385850e461d0c460906912ca07443308665194a32a49618cac92cb009c3328a3283eb009c2c287230e86233442089a903ea2a845838cac83eb009c4d489650e461d0c46688410afa0d4c0fa820f2482) (q (ReplayFast.packedGroup 6 0x421c7ca8c9708b613c465b4c979e3e36f213cc07107ce1c6413c8b998eee3a5a56bc6c7054e37fc27880e0917725e42cc4457a2f21a3213cc27b04e60a0cbad807107ce0acc15e897f04f259a4336859908ae089410f8ad70752498c9c6922d11f21b1c7ca44578e9a0f9c218843b184a1d6422b893f0d1509e61f382bd12fe01c43b9827911761a4cab1909e84f301c41f3975b057a01fc1598b99245a23e4305803104f61dcc219865b12fe09cc0d283af0e22421c49f8c9704f236f264bc0710c16116c27a8cd6991f40cc9368ee099033fb42578ff098f3591c3434c7586760b6a627cb4f20f2591c30590a4969f1a1c34480a10c9101fe1f38773087501c61f38071169e01fca998ddf0769312e1ba86591675302602e973c98073b347f084af1fb92d3e5a7807107ce01fc8f18e4080ff300c03886670d2e01c45a7933b00fe574a601cb4f00e2199c2cf4b4f80e20f9c5a782bf076a068c7204b4f80e21ddc1f383750cb22d3c55f8beba1760e3c59d4b4f80e20f9c627937500e254ccbad877707ce5b7413d80b30566199c62785992682087c32c866102f62d3c8bc8ef108e613ac8c24b4f86ea1b5c20d8b4e95af43c46254a5d81ce451a4bdd4791a09257e56b8d0280e301c452e90bb0e1631d44af897b17d634124afcc0300e2257a601c3e714ba2afc916975b11f230246014c7580e24f42601cbeb1805297620d839900e20a0c52e4c4baa4606c252ecbeb14b9300e1cc8071083629724d8c031004205124d7cda1076901c60388c0307ce2fac1418e771b42017434d8e7c9347268c4d89405135d311632196bc985f032c06d822e984b0f9c4bf84310b325d72601c3e718060ed40a08dcf00e22fac91688f918131a6c2358e7c98070a0c5f5807097e703bc18e8351102618ac3c3952a97d71cfc0e8866c80e3106c0384bdb871a2b7a4eac3e70e32275213cd0e7089609e42394bc586825d2a5ddd2491ed92ec601d80391ded2e66877838d0e6a512a459d2dd11652dae076821c96775b9c2194acd87ce1c640a28da10722047c86882bd0e2629de4298432943b10ec462c8c5086527b63bc9648936f1a9490c40d9a5622cec06c8ede8ce340fc81b8671200525864b08edf095a3b6a4b0c4b12545256e11d95a51ab91e5e2de8a7680e30f9c03889610ef21e5c2b8933b21022a6c57d874b0e0a1cc4a4a83af0d96016c0a28031093e0afc4ad8cbd1f1a40d47718549030e27b24add34516d63b8a3cbc96112b6167c3bc89b70f2d2756b258c870e7252aa4dbc3e7136e0e3439c8941081a0aa4b9049b795f63e2c50289a199a605445f2495b8cb626845cc895b15f61b2c96e8f8d13d62f2c0a88c9c93432e644d0865b12b62bec4db89d5143a2f5c66a8c2b08060e1c5d84a1d82a22f6a4eac6cb159a4cd47c649b7940e270c4e88403070e2eea164c2c9136e28745e289d49763196c4d08ccd17622c8a5edcbdf174a2bdc0118bc5a8065a9a5ddc65b134227fc4d98bb18bea1a8c9bf4b9992b62e625d6c72727392e666688d0b14062bec5f181510cb62b3636593451f192586566896127352e1e34f85d292c315dc2cd83e70ee61d2cb7087050e620ebc365896125ba4102566cd090aee166c1f387730e965b843828731075e1b2c4b09041116732f4662457f83f608ba038c071159a15fc8a483e712fe0fbc1a28cd31a1a1a9439388b2959b34242bfc3e712fe1de4a9885972dc20aecbaf4071a7360f9c3b9807111762a6cb3587050d960ebc566857f1a6a4104771937516d712dc258902d28ce40d22bfc3e70ee601c454d88bb0e0a0ebcb3586cb0e362dac5c392dd208205041f396dd04f60af4059857f0866430c6a44b878a4a40f42b98ccd19aa1a8c8634b6b87ce1dcc54d88bb0e0a0ebc5668141195205ec1f38b6b2dba09ec15e82b301662d3a5b5c57319a12d3e8208ee120223fcc793832b01de38046d940718ee60f9c0388abf2c96069488a4b3ba552129c76c4b0781be44ca038c77307ce2c1cba0807108652c1e103965701be106254bc0a10a0129765c68a9714b92b7e1d683af00b6422a249c4930e6e5c942b783ad075e14fc77f4add866a1b3a56bccfb19e648fc6834ac999f64e94683479797921e5a54bc66b1a0929766368a5d152e34142b883e70ee63ce445d90ef15361c141d78acd2ebe329c98d8ce8952f341454b8ac8959b068c8ea4ac987ce22ec38283af02822a6c3b9817b2dba3a8415e82b3057e09cc059901108663fcc7708f2717e62e648024a978b2e4f4252ecc6d12be3412519c05d2dda00c40a2495f92be4f424e2cbc5076926861f38ac892cb4cb4661496180b60514018849f2066198c15f8473191d257e32d893312b62bec5f08ca7199e5db467d847d210e3e1a4adc3e7157e592c1c68735190e046469b494da74e1d0a3f6d0a12b451bc63ba95a31f5a464232fcfad21ed114e04784528c9f19746424575a776297223fc88d1142493ca09946488032cec6a095bb14490b2e38e86a51f410b265108023143908de275941a842b433c3039460827b0b24762412faa8a2eb48f04027804e2f8401384010596009c097813d0cca194c11b413d804e04bc32f864f17ae2f9c5ef8bcb0bea1acca39412f804e1004165802717ba009c10a8bb9229e45943a1845d11862324460879520d204bc57b81d117be) (ReplayFast.packedGroup 6 0xa0c73b828b0e0a1c3c6ef8a77034e06642b78d5d0c4a1d643c74a77809e5cf2477ca7700fe01c438c922d04f63a8449e87050e1e013c5e288ee94ef01fc15f807f00e20f9c38c83b52176013c382870f14ee2f1679c973c94ef2434477d0bb00fe0f9c1da804f1bbe01c415c82c10cda23bc2188341222d25063498c78918b32e465d8cc1274a330a2e6c2791a922c6a24ccbcb195a329c9088c1e892f3d047c1407f87ce01fc3bc849714ee125c1f3870b2921125e24b9443092e01c439d838d00fe12642e683d507ce25fc38c82a9190e25e4b9445cd87ce25fc5ed449980e2125c39d807f0ef2126421589408933125c03f8071093216349cc44998e760e3455f83e715be0abc1ea449787ce01fc9f3849904f6126403f877900e20f9c48688c512fe10ec1118d470b9a0ebc388870507220d5c03889330506505c24b866c8b9b01fc462890d0932016c1f3897f0ef210ec1118d4700e224cc141827326be19b439b85cc918b0af424cc07f00e223141b38498918b48b485d87050e220f9c1da87790876181c3ff85cd97d60d5a24cc07f00e20d8424c842b0b9a16340d981671989173603f849907ce0ed46e290bb0e1e1c1438c89792e7a3024010807f00e217045838e830a0112661b083e7076a371485d807f13da48b438287110ef201c421a87ff04460d5c07084991d222f1203fc4db00fd0a9e3a995ab0a0d01fe03883e7054e3ce4399807f157e172e1c68d3680ff01c4153877323823ce41f38cd7243e172c2e6807f185e460c462407f9cfa01fa181cd9b1a690a9e18182a700e21cec1c696892c962afc1f3871911fe09cc6bc8c972e52321cb42967d02d21034ba682af19d2026c54b4ce98e7635e47f1935f08b216dcb28941f211e10ea64bc0710e760e341f388ff0e325a246bc964b0d261d8c349965118f63a443468d6892cf1a4c63d864886070a9c55f807107ce0d3415480292cfa321a153c96706060a9c64b8e770cd9325e71682830cd90a9e74b82a700e20f9c24b8c97076a0ebc1c89416992f01c4153830317d71c645dd805b075209cc31d8ce8977719141614303854e0f9c64b8bbb076a0ebc18183911aba1404228941697770a9c64b8bbb17d5325e00d809b01422434280922f05a12fae74883671b8a2fac141828105a214025f5ce9107ce42ec5e2cd5d0a012eee153807109320f9c1b0837306ce03846e2949100e20a9c39b83e70e321c443878d5d2b22140431f85cd22410a9e15387770d2e558c1ba93ed0d2e4ba4373460787ce2faa153d22d054e181c882866c8c0f01c41c887050e221d14bad83e72ee623e2153c65900e20f9c15382730502181c1d7870f288a01c413d969304b6194c39b82bd25261a845dd8dbd178a42fca8b8b9c977713ac32984d709da07446908bbb1a09181e39b871907524d7c93b813f0b465baa153c07122161cdc1f383b521761c443878391071e388c3a28141054e0d9ca7c8607192e0362153c2c308620a9c88b460786c20adc8c486069d2f243434f8c7a9a6f2b7c69b4e879f1240841dc8ff09cfb41c4b604e399b420084a714e2da45a01c41f390bb05861c44382838f0cda5b9470095170862050447c8e7d0892388e84787ff0add38168578b0708613806b7288b3055935a61c687190b465ab2303c7370c0e19326aed78329b1351e3ff952102e132066408f309a83414c25a9046941f350450784ab096a412a6a0d0451dca12bc8214d358e9a18146744ce59df63ab42558f031dee33940ea8f3a99d33f2c29e803499cb3d1c2558f48999306bc93a4cc5957e106265ecf931f1e3b0a65aced5203612bc80c4a0f9dce129c7744a0d9422283c9958a0c996745cc345875922d2545a647c6410585320625c84af1e5d30964b08c8e88af22e422b496599023b3a45dc303239122ce617843084f322cc4b2407184f20f9c45d83b50e3242ec38780710e9a1c1455f922d071e2d2c2768c2511761c6485d870f00e21d34382871118971a4c9474c2587ce22ec1da82790e3242ec387804f00e21d34382973d1bbe0e4438883672eaa10c48c78b3b9c9e335a45dc2bf04f11a3605084ed11f113c6239844b0a0509e603883e70e322e64278827900e20f9c3468b3b157e339c4e288bb2c6619b259dc07105061a341f38a610cd9005656b8b3b030e3e1c77e80151f192cee7939033002a410256bcff3030e3e0254dc473089627563498f950c1631d4345468d89e209e403883e70d1a42ec1da82c30e0a3684322864100aa275434992fa93ab1a54997468d84f2196c03886050e9a2754329828104e609ec3468a9b22151a36302847308961a3254dc27b04e609e432d859f00e23bc445c86050d1b1a4c6de833105b513c613c807107ce0dd41b382bd157e339c4e290bb076a58cc38794f91b420084278868d0cda2a6c4bc859a8d1b196c2cf8ef1221513c645c93d30d1909e61f38279157e42ec1c784f10eee312a278d75b04f22afc91690bb288a0e3c03883e709e20b0c45d8c25044a087c56b96f90cd92b5e1538ad701c22c1ca8b48bb8ee6196c59d44f180e25d6c13c90bb0e1e0e441c7836729f232cc64b8abf09e2442c33688bb1de222e431f868c917701c445d84f184f213c454d4cb3ac663c7c6b444f184f25a2c0d283672eb642ec1c794f9157e48b4a2283910e1e1c44038865b2d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3ca66868491df52e449789c09177036c064837a8e8b1044672878d141d181e3a6801504621c641da83ad023a1c44382870f071e10446d089c5009e181c347928f0cce442c2d185810e8a4f2445c8f7f137e411c459ceeb095641323a2c6671b42013c3a28e39177653e47fd46e181b6032416d8ffb22320ab437082c28c0f0ed43038853adee173a303c3b51b42013c00a83ad071e1c3c3828711023a181c06580c9019a0b6c0b896f7283e44642d1865b0da5181eb7b86068d7b0dec97146078a7a05c4a0f85a30baa037c1bd92248a7b036c06e82db06f6446489d82c288af1284a778456855f1c3c64b9444802b0054157975900e10abe038866b055e4e6a17bc4eb2a0e00d2157ccd70a7a00541f382f71b9e096c15780710cd6510cbad81d124ba30bc35e94408a7b005417b83e71b9e0accb3e42f7af0e0052157c3e70e322e6400a83e7055e43c409f8dcf04e601c41c6975b05ee181c01a809f01a2197415e82b3241e14f455f9263280d1af64b8898c8c0f0bdc1f382af1b9e09cc87896770ad224fc67445698c16325a29ec3d5271a1c0490742f7802a0f9c15790f1027e373c139838d2cee1d34bad8071011e1c6439d858f27325a14b528169043e37b449f865d19821c3455f867d283d0abe157866900e10abe34982f7055e005491683e7076a24f4bad860711f10bde1578015245a0f9c1da975b05ee23e2157c0152eb60f9c91688f90c1600cc157827b0a7a0bdc219893f192d0bde30582f7192d14f6157853d075209ec00a975b07ce48b447c874d00e21c643ac8773057a29dc932865d0e7914f61d480152eb60f9c91688f900621d3438c853d0d2609ec00a975b07ce48b447c85690c0f1a3453b4569806200cc1b082f7189d0abe0388015011e0f9c15783670cba1a545e082c2855f01c41f380152eb648b447c82af011e181c305803329f2325a157d0bb0e0a1c4400a975b07ce23e4305874d0e321d64346928e80ff0b6c63c401580e219a41f3807f13da1de403880151cee24f4b2583b5075e48b412d82811166511433580b30ad2197423484eb0a02135c22884e5198a0abc2b883ef0d7a2f2468288ef112e23746868bed0ed11af68a786bc892313d4abd42af93da1de4219843506c2088c070401580e20054335849107520a0c13d827304b60f9c03f89ed0ef222ec2b482e1190e2b7c01482af07de103420580e10b8624342f5842b2312171c32e8afb1672214a486c3e7002a321c014807f13da1de424883a915be0abc205840d01c201c413d88bb0a324872429d25d0d7b4ebc839895e855f10cc15783ce802b124415f80148ad325e403f401589220a0403f8145023e046c1f3877907520a0c0388719121a10cc429865d0cd600542e0873d1cb22b3433e8712802b289403f849104e648b41418071121a0f9c3bc8433075209ec49f843b03f2106419e866b0cba27b4583918b07de22ec56f825b0bb612942b4845d098625e457d843307de4b8400a93af1da647d47718edf1d66260435e456987ce01fc3bc890d0866124421d8b0703f217645128071050219741418cc50ad2287259ccbbf291a5bec91f968c95f72f1459c4a2580fe12441408779050601c432e866b0b121cf450ec9791599243615e849180fe1de4038871921761c2c382870f2e7a021c248860787ce373c038865d0c0d1246038871921761c3c03f83e71b9e2674382870b2e7a021c0108c0906c2124448684d50cba3732486c3e71b9e520c1f3807f0ef2179421a48efa8ca34ec33a4491a1761c1438883e71b9e27b403885892dd612442e480e0916716242d3407f80e219a403883e7143a0ebc335807f04f6592c4868281288a1c3c141827311662bec51283ef127e197464b899b0b3a096c15f8ec111de2812512c8b300fe0af4506d66f086122ce03883e700fe09cc13d828305022874b2583af121a51142d3866b0ae21c3c12d88b3127e2c1c32e8cb7141a2c1c79f92e6916719ac2b8825b11661974506d39b27c230ba459c8b30cba2832459c3611165283616d8c790eb2545c21a83730f6d23be92e8741118241a4461888d141a23bc8ee8a2499d30af415997230861331615f84d49983483c7f14cb38e9a1b2c15e80b4957f182c5a790a50da5287603f8a1d07ce0ea456f8c870236047c55f8cb3081a32e69f285ce996701fc15983ce992f13b46de4abf8e3201fc1418a1d0e760ea41f38adf07aa0aa464382af07a60ac4429878f2e5129de30586850d160cec6594a1d943a29dc702966f2cae10c250ec07f050209cc1f38a77143a0514038828307522b7c55f849319ae00c43b9875104b61c6415f96f70c1e52ac38d8569192e117426a4c97992e4e6c8b38c50992f4e6c617d2cf20e64f425edcceb14692f165e48d48957f0f9c53b8a1d00fe0a040a287510e32335c2ad973d00fe0a0c038865d099a43248684a77857a01fa477d07320c6289a03fc3e7076a01fc03880871b4101fe03890bb157e0e3c03f82c30cba380203fc361157e48b403f90af23051e3eb7b8cd680ff0d9c1f383b51b8a0d841f3807f2f064b3421a820719890aee9f0874280ff0f9c4d7407180fe01c2145d16f0122013c1da407f8e161d4403f83e721760ebc15d8ddf2b3101c603f8071057e2afa038c0712a6601fc1f38ddf1a3101c6477807f00e20f9c38c922d220a) (q (ReplayFast.packedGroup 6 0x442c13d869f0b92140c17d86270d421044320848b29320bc2245cfd720a641447e08ff7202a142c04c928688b711a438787110d1a116c245848f2de1099e01e807d0f3e1fa4133919b047a3fe4430900889cb268c33389a3109e00542088191075a1c649018e7505161a5c47c874f014a009c2728e0d1816444c40849a3832200541d6828b004e268c331898c93470644427828b075a00544d189af0ee2165c4f2874b04b61c6c4dc93af09d6502447c49b9928a22164dc8f6d111622348c38885115e2724402942f119526e65648d02935f0054013898c85170eb43469217051623e413989d49347196c00a81911346009c1d6898da76613ac4c688f893470eb43468605051609cc4194945abd62456a5883f707fa2e92427c191075a0ed666b84eb2a0e23e21d6c28123290a2e3a683b5075a050438887050e1e0a2a016c031005a13d42a0957a90671a4c6de8c750d091b1648a82c712890ea6b1986911e3e4a3a145c7190d1a312a0c8c1910cd6213c14583a9002a104438c86c5004e302c72f8e748d8b0a2c1d487192d350ea600a828b10660a0c1d486c51343281412d8027229e169e4fe92e122ce157e22e90c8892728d451594bb14450ea64198281050609cc00a84110926157c2d383a9004e26847c143a98506169c14582bf0e320ea459c45a7987e05d21d4c3a90bd2268a2afc78d1816009c2dd95eb242e52c41578c11075e1504b29449390660a0c140825b002a104414581910b12169c249855f057e268eacb90228abf2eac60593a10abd20ce41992e1002a26fc0c88ce7076a104432e96f7004e28c417086cb13b228d44dc907b147120ce00a819119ce26bc04389ad076a01544e28411051620cc9e489a31f2d26b66eb90830586197415649a39816009c4b9c6930a0d20ce4d7808719ce0ed400a85891066124c7bf8dd721064b8a49ecef9134626b2145c28b0cd60642470d1cb18a10a2e0c88669051523164cd902287533e5c56f83a92969160eae88c510b0633ac9d28cee842324bca5c82111f81169e56f8973187e169c0ba428b802a0a2a41acbdb134e20d49d28a1a906b5744515428b8ef61c64145939a842f26fc2088231042d1e3e013939a8c0f181c9cd45d58c861754b8e80df0d791d162088f97086f10dc605464381b6032435e4217842e3eda303c8d513d22b3c8a289cc85172ce4013419183220a2c04082bf135d0a9e13c9024832300542088191003600a406280cf045a05143c74191802a1044303874503223a8413d893d0e221c141c88da1138a27944d88055054e408c99d85c928e21474a718baf2aa62eea153cc0b004e1a5428341918e8a181c0c883af0e0a0a9c31dc7710e950a9e0c883b5075e0a04a22870b0e8a181c38c8e75002a0a0c208863b1d8226fc153933b204518ee1c88175054f20d433641918e8a005420889b10322198c14183ad138a198438887050ca658cca7180270d965bac6058bc92676415a0c8c9b1002a1d1430387192dda0a9c49987710cb6199c4f2874b04b61c6c4d8849f2dda1044778825320465254a4982530ed62c6c46c88dd167220ac5e58795118a59640c842a7802a442c4d887451de22884aa692ff002a553420891bd054e375c38c866d210618ec32188e105025cf2510c745002a442c20886070bd61dd44198f7f137e29dc362933a8e8b1d14427c93d04f62714750870b2cf2368402a92cc8e8b181c2f28607109e0ed41d7827305020e4401a8745126605d47ff84eb25c11d1642783af07220ed413982810e1e1c1438582830c0e005438c859f221628842b081710e8a2a6c73a9515252528867ff86c48e8b53cc2b08171019202cc3a2484f944a198c5198607144a24cc9e480150822213c1298f9713d5213e512865b109d0b2650582c914412ce63a68c40944b00542088a250506271433086532c662bee3658ad3804e2b366058bc92049289651980152216167c20896c5144a009c6058f97140928963a6869301b2141c27f8dc517d63a424f2c7712dc1278e8298eeb095e4132470d10b058619b432280d8909f424406c4607802a08c430380c511da0a2caf1878f92e6026c04e8fff137e3be447046078f1e181c56948358e0a5df23c7c6070f1e20d41da83af057e0a04a2283910e0a0054208823113c61d2c15e82b313ca213c47785772e4a53642289650909f53cc0b880c90166213a4f2c2311be63dfa4f1c02713c920d641a8015004e278c33389e58b0210448118bb32d31278e00a8411004e08c438c88331efe26fc9cd88110cc6196c9ba86cb144a0a040a290d129561ccc2bb8fc120ae2b3c4f186a513c928964e28da10042538c7784833ad76005456f93c906221c141d49725019220ca3c7c78f076a0ebc140839104e60bdc66b484f882208c44df8ef9134d1e3e3c78835809e0afc6d0478fad76166c2d187330cc60054208860726ea20d4140814526be00c4239878f1b8a02cc85680cd1d36531406c8beb21a11e3e38c80150b46198c0a2859b0e6608c43c7973d0cb6434241ac5a326ea27146d080550cb62892419c0db11762eec35e478f88222044419884f106a07543c646078c0e1e3c49e4a779a823baa512c5011d22036250ec6670b45181e3038281055e0ebc0a2811f02362cea157d4452d260aba4e0c49d24e23a4406f825692bf24bca5c8bb6921b) (ReplayFast.packedGroup 6 0x4eba24cc01500c2093c14182a30cda24cc4a2841109320afc84381ce893301848488015049e25144af41cf93ca073c4594457802a0644208824f0ec20fac139806108ae1c643aa828305020e94510894504f5093e0c883eb0ec21af424c83b1071e0e44127911300a60b2678f8502849f064400a83eb00c2093c33182a3126612641d88711128a1c643b0875b0eaa1af4382870f071e1d2c2cb8a1f08220e440ba845d092e190c16490d51436222c83492e10b6e13e42f2893c943f4a3c03f84e909de125224cc24f00c21af400a8191082214f4365894509310b261648a1e9437493c7588a268a7b198c1f5853c93d311f42bd903293cb410c77284b1208d278ea649336935f26bc7ad82c28d7b0a8c1278061002a06441f5876127861af24e5c67b00691af6499894508221af24b0c687125227a416143318cfe0a7c4d7424f80c200542088331049e2bea1d4cddf0eb61d842f581a728a617042cf424f83220fac3aa87610e3225842ff824f07621c44382838f07220ea2127c9610bfe01840c88761049e390c4d1c5212de1093e0c883a712c217fc03082a307d61d543ad8761002a1c6427484ef049e377c2f581a70b3e156c604424f8bfe268cb5d829f0d0e093c16c82c3117634b484185eb0b1a513214fd30b2c8e0a7c12c49a38bfe5be44e5807e92c30184336453d8d025bb2198c061002a064420887610662009c3658bc91816412429e950b209d14f6253905486630184408866c80c3196c885801500c2009c32d853d05060a0419889a308e514f600a82a30cb601840138c0b0822194c19889610a7a5bb44d1c4eb2765258622596ed08e600740298641141208844b0817924d525862e090a08c83190445c859f2676278a320c5c12ce514f61d88711072255ec9d94331866238540c845278ec20fac9e1433183220fac198911313c90cc6151865b002a01840138c0b0822283c85e85c111710abe6ef85ea80c3196c00a819108220fac3b087191b361814329910b00c209cc14083a5066234d445c89450cf611cc13d41cf896e12a47734061802a0644151865b0c0a1d846cd83eb0eaa1c6429e83b10e221c141c78391251e0abc27484ef039e01840418a090442089c36380e10a4e4bea030c60500c224a4320868680c3251430285db0822018427c8053058622eca7d908302e2221677c89a280c3442c4a286051b3610449e180608a7b194c0c886050ec20fac33d96ed0c0a4f0c50d892913d214f224ac0db0bb10cc6302833122e61a2a151c01503220fac151825b050612544b0865b259e2514ba48ba10e5a2212153c6cb054d258624a80150f1d057e0af8d7d27c912560c882a3074a0a04141827307d61d5400a8719092a2584510cd7908e61c0433d4961a6ea25143b0845712bf104413d48efa496335a2c0c4ef2e4d125613983eb0c0a2884419445793821254305845685470a8c47780150b0123be00a80270bab196c9cd42a383220fac3b082a307621c6438287110e1e1d54510928e8a7b323c343406189d20184056853d141e0384293d4fb17750a8e00a82a30a4e16064a284110d961262293c581054606443b08c7b002a10441f58853027e050432488ef0a4e444c6e88ddf034e2794a33867b006a5bb4308866305824d044a28a3512bd149e0c882a3002a1d841f5858110a6050409f88ef18f6192416188bb29f605e403f89e9210a06cc01985272dd916061518191074e0fac3aa875b0ec2005438c85810cc61ccc98196b913625aec2ea860f17f65cf22eac76127865aecb7b85d48b0300543c7937503221d8463d83eb05461254511963308e211ac00a89450b0204fc01a8611082228ac51a8bf712c2276688989d8946b08e47eb89e322260b0479587eb202928ae0c882a30ec20fac511963308e200544a28581027e31ec23580350bfe069c512c9c92de228862778cd691df218451045818bfe104411885a30b025aec0a2807f2df20464a7d8211842223ba511c2a30cd928863b08967169e0cfc63c42a3802a196c1518411268216644a2902293cb1d8428342a3802a064432d8761074e10441f58755128a0a8c3c743039b8a0b0a151c7370e32194cb5c910b13ca279c0a083030546286e4f493c3058527a66e2850693cf160481149e58c0a1cdc32996b90b4615540d38a0e8d7b283c250849f01be033401986bc93b30b047e649d5812204047e6448b8c92122c04f8b4e8753194cb1996f9075201fc02989cba9f60b0a24ace911382115424a96f09393037c0668c7906f6093c16149c58cd2167a249c493139628e41fe89e6935f123c1d686bd067e0b0a4d1ced71f6e3e0c6ac8f20931b037c9b848e18bde18c4754861684df09bc654449983ea4092137c499163509a6134800504dd213e7ac8f6b1d7a3d447b4960d1edd204614196328d03182c33dd693192d1396b7880df00fd123e06580cd0da5122e36586490d0219ec0688abe88b7182c48643ad866a0dea178c8e12ba109ee15f8a0e83eb07d468593351a0d07d69a293468323064427281f50322139413d83ad05e20ed42cb89e485e306441d689af03220eb4272827b109e3a8438596792bba23e438c8e750d3e116c33680150322139413d8719109e3a843858e752cf20eb434f95dd11f2116c4a28f950e1e325c3468b410d8e263400a8ea10e1659e42f1822103ce))) (q (ReplayFast.packedGroup 6 0x85c2cc429f9d222704133c03308b5085e3248555141d04de030866900c2199c0308661026e06441f58761042e444c123c05309e1085e03082170cc2091c901801503220fac0af910b128a04dc208875b0ec2099c6eb954d26ee140c2258473003e0a0415683b105861c3c32a86e10c81099e90185db128a104492c859f0aba171c2e485c10caa4494373888500b202cc239926f089e19ea123c015048e018209bc0610cd20184333801503220fac0af8061026e442c4a2841104a7568c7488a0e848f104450e82a713cd085e0308669042e01843308a32842f018433480610cce26c40af80150822442ca71894520424074253901e82bf1964030414d80a6024209bd1132875018600a819108220fac1cc8061094a05340af817b011e094c10b866b0b2a091c0da81b11afa099c01386cb1792302c7768f6f1f5e00ec085807d0f3e44d409b81d926ee3cb2133c19100c2057c10b8595011e091c0d88d7d036a0884129814d07d61d8415182730502310c21b8163024a140c72784e90bb1091e0c8806102be085c108866b011e094c00a817b029a129420883eb0ec20e641d383ab00ba04fc0598247004e1b2c5e48c0b1dda3f64796826705d60bb4804832f202d091e1bd826f13925bc4127829f0586218488c4217832201840af808f04a600540a683eb0ec219ac3c78217075609cc1408437048e06d40d88d7d03ee058c178c1251971091e03084cd0299085e00a819107d6094c030815f011e19ac3c7814d0ec20a8c02e813f06f609bc51242118b2a306a0afc061002a1044335825315f6094c00a81910eb601840a6821705e219ac1f587610e32199419883ab04e60a041d2894502be10dc108875b092e123c7d6894508221d543b0945b0b82375cab091252182091c42792e12046063476b4437a1ce09bc272433180c2094c00a81910eb6053410b82f107d60a8cb5d84cd086d0bc604684cf092d085e030866b002a1e3c129801500c2104433282a7042e0cc4151825b08ae124c9f082f12045115e811858327350a8e0a6806109a20a8a198c21700c21994129814d099e0cc42ce4217adee173c030814d04a606441d596bb099a0174b7b8145023e04641f58761002a134432186bd0e02507a0a6c0610cd6094c0a686cb002a1044569414d83221d841f593c3032201843b0846d0756053410b859508ae39a210bc01503220184332846d0756085c0c88061029a11b43ad87610a0e310ca2d415f8b125b140af446d84a6053403081910eb6005423682a309a6023c046849688db06443b083eb278611b224bcfad094511b60c883a7029a01843b083eb092e11b45fd85072dee5134059449783220e9c0a6806107d61d6c00a846d0b125aec21bc9ad0bd5085e4a28211aaf2057e20884971341053600a841104a62bec0308015082205340af8217011e08c415382bf076210dc1c882b90582266c0ba8210886f018404783b10e0a132cb92421782be0644129814d002a018420887550e320a8c1d28945042e1cf44628e6904665084662421784a60534151828104e6057c030819107d61d8400a82171cd206c4b55908902c6192403f4217802a01843328253029a0a8c12d894502be10441189023086e3dfc41a8216886f53cc21b870d167510de0c883eb0ec2094c0a682a3074a09cc3aa871900fe036c0b8853f0ada1c4a0afc06103221d84129814d07d61d5421b859d011e0a8c1398281074a057c0d584579886141a0afc73d0b3a1c6422b870d0916057c66b445780fe1c4c06d9580886f01840c887610cca094c0a683eb27860cc600a80610b1e0a9c20882a304b60cc42ae84968663124c9f085a6854706441f58761002a22ca0a6c01500c2104415189450662053404788c4829b094c198873d03220eac1d383eb0eaa1d8400a8719086e5aec35e86430b9e1c340a693e486630644293801503220fac3b0825305460eac198801f02821af4321870d0e020c4422b4331854606441d583a704a61d841f580150c0e04fc1bd860d0661181eb5d81450d7a190c08c811f0e02115eb7b941e854706441d583a704a60054030876107d61d5438c82a30b3a1cf40478437827e05041bd80330c1a272438996f109de42621bdc48b0d790a8e2c796bb06f60514043864306220a8a1bdc11927860a8a153c437137d0a8e2c782310ae21d144df860684df183424542538cba0182127d4fb06f5018600a819108220a8c030824f04a609bc22b8499054d14f62cb8a32893314f4499866307d61d5438c849907620a04510449987d61d543b087190e221c14387838f143d09be00a8191049e0184151841107d61d6c3b0845709320eac1398281127a1d2c380895f0d9653d4137495f80fe032c059924b193d24f62cb82bf13d6094c20896c5092d1266127801504a6018420882a7049e06441f58457002a094c03084110eb612643a5870507622c6c4ec875b0e961c0438287610d7a0cc64e496f10662258224cc2a308ae24cc00a8191049e094c030841107d61d842cb8499222655b449e83b10e1e0e3c03f80db1bae37dc77c970d134924f68898b1b009e275224cc2a308ae165c127806103220fac3b08015093222ce1d8870f071e1af603f94fb135d1266b7b8c9e88af442c127c061002a06441f587550e32093c12d828305020e9422b84991af211cc38d84eb1372) (q (ReplayFast.packedGroup 6 0x37147bf94b91de2277229cc73f138908461c683d522a6084227ac75b056e1b9a279c0611b9e39541c6802d0d1e005438c9665027e09bc2728649092219ec150825909e64d4c70a866908e513ce3ad868f0e9a1b9c6e28669144250ea272c0a1018a2e72248c649139510deb32874d071a005438c96852cfa23b415086491fc51006a2685d91b5a5cd21d2c929127e53e427283ce84df09bc32485550e0656cc27a84f3006a0a8412c82d922ae0f3c6e881650caa0b0a137c43712ed07465ad80e0805b01841c680150e3200b439c82a9271a07441e882030e9a1814389826f2cea159c32686c9082909be00a81d10e9a0aa439c87190c0a53541c683d1271a080cb32943d11da0844a0b88e51ba61934a2686c684230e341e880151caa48042934197a74a54dc71e402d805a005403083a5032e08441c6871904de09cc20082b189d6183c92a426f802a01841d2819704221cec0168571071a1c6472a8dcf2d7626c43aa860f0e26495466b85c90aca209c62d8253a2ae39e20cbc0612cca00b436583a50ae20e3400a8719032e1cecb42967d02d2094c4768d251baa0a848ae8035016a374a0cbc19704de033c06985d884df005403083a5005a065c9d7925d0ae209bc12d82b128ee51e43e38857285e0fdc61e42b1acca513415880b308d25ccc66242b184e6599447c803507560584921426f802a018401681972cca1cfc1c68e551b9e124409f80350cda1d84a2680b31751065e0308015032e09bc01480a111da55ec1598c1484df00b40cb8061076a49741d2826f09d6505a137c25b0ae204fc0b0924303622784a3c87c705620f3c1f7942f10ad065e03083b5005a599400a873f074a15c41c68e551b9e04fc3ad849104de23b4a8689712cda065c2f5449185421244197c8bb065e4804b27825884df13ac01a4253871a04fc29c83b0805b1c6400a8061074a00b4108838d0e9a094c13982811982182c349827b04dd094e00a8061074a00b4108838d1caa26c413d8253028909ee00e816d1cf22a2c8ab42118e7e5bec48b948b152a52345df94a10d5209ea016c211005a0eac1454211805a09cc0309665074a15c487887610b0609bc907867b282d00b601680612cca1cfc00a8e551b9e04fc3b0826f0abe01fc1508cd7042219b22afc2a529f6124679a82c2805b0184b3283a50ae2157c1398491075604fc016809d013e028406880d3241e19f46cf8b4e805b599401694d2892309ccb3290f10ec2160c137920f04e6150424894168b07058429c81b10e020ac403f83cf06820ce4343455f80c20054b32838d0e3239546e7813f0ec209bc90785550e0613bcabd4211811e0844a3645558a860a8467682588a730584a8282b10361149e1ea84e59ba20b0a1d2c061071a00541d2873905524e340e883d1040618144768d251c7e1b1c88c43a7871a1c64b7b84ef076209cc419870d0e02393c6be83a6874b00541d28401987a4edc22b925f238e0fdc38e93fc874b0e9438f871d1a010e961d280150e82230c45085390e8213942aa43a5802a01841d287410802230c446838d2dee13bc1d8825b04e6185c2f688328803233442088c120d231a42938401250a30c2293cad5250a2a1a249c6a92815116eb588ba12b8a319ca50827c874b01841c680150e320e9439c82a912ea4e340e8943d04061d34302871311da349420a86c701be197456343a5802a1d1c4668841074a0a9e9db845724be0a9c8e343a5874a00543a388c120d223243ca849319ea31a423684eb0d260a2c277875b08b5124e00a83a50e8e124c2938c6f0aab342c0fa9687186d149e3a388c31142149c29cc80518d9149e3a384e5918241a4464879508db07d4a05846c892713ac00a8693051613bc3ad849318de342c61b84a387ee3aca249c45b18d650444c0445b918241a422d846d96062caca508b3288b723344208f7b04120b3490643a5874a4b3a1dac0152d0a59f41529156874b01843a388c32cca0e941da81f527a21d8423f4457948a16ec59244378e1a54321d3d4e7158a26421d2d2cf1742157c4c0439193a613fa1c7ca2906c641921bdc2c50e5256a441888df0ed50d8e16281b72da90cc69378df8854f0d2c8fe8c3c8547579436e429f8d524c8c13dd0c52815094e02e805512e5085e2db93b28323037c156415fadee4eca09bcc811d69018609b866900c104de0308661026e06441f5876102be444c0418089039f141cafa8b9c82bf018409b866702be073c39e801503220fac4a2910b08221d6c3b0821704a609ec373926f173a4dec22586d508e60cfc14093c684f7064403081370cce057c0e7873d002a104488583eb128a094c13d8761057a0d8c1bb83b1173a0e448c08a08842f0fac3aa87610e320a7c507827b042e0a041d28a2084f71d5438c83a72d71073e0c883eb00c204dc0e7875b0ec217242c68287240617ac11385c71b1e14e20e7c1cf0cce01820e7c0150f1e00540c883eb00c2073c3308945221604dc20887550ec21c6432c829f042e0a041d28a2104f5085e00a871907621c44382870f071e0e4433d8977251e00d427480830dc219541618861232e0ab20e7c0610cc200543c78191026e073c1f5911302820e9c3aa8719144223ba0e7c0610cc2057c00a819107d601844a28137028204fc1d384110eaa1d8438c910b0f1e0a7c51081cf2a1e) (ReplayFast.packedGroup 6 0x39543b08755050219ac15983d11a4a35e40af80b309290a0e0b5814100c259dc39a838d1c0e199c33187192a621dc4335908121221b2c14182870a7a0b643a782b705720d3c02a85cd0d9607d491b428382821cd4a98838d0cc61c648788e550eaa0acc2d383a882d70504335816b00c259dc34081410e6a199c349815f04de5994145813f0756259c134821084df1cd42cd82d921020acc170415f82821cd48788e550eb6420463d815f0b3505ae0309677002a050439a8667071a1c64a98877116720e9c0b583ab2d760b641d282a5056e4edc137806d2b9e42b492f91c708ae30f41a583f711f909be8ab83d282d70184b3b81412a62199c3358771074e1a4c38c8b390932543c39a8681002a0e3472a82b3282e0f541e8816b054e10520afc2b32a0a505a0a0c71900c259dc1c6829f0d2e05040af866104de09cc1408283076a01841c683af0e760f3615982d885071a5c3aa845884df018439d87191caa373c1088755054a122c24b834e82bf01840a0873b053e1d3421b82830aee0f320a0c4e502be0a7c01684f527360184b3b866909e6050413744f58cc20a7a272c15f053e0184b3b802d1caa1984140939b04df1a5c321415f853e0184b3b87190e9a13940af83ab1cea13d4429415f89ca0a7c00a8061071a00b438c815f027e050413793b282bf1394016815e89e7167c5198a1489cb1d3414f8061071a59dc00a87191caa198413982810cd2288427282b309e5139634b859f0b0616042e7449780ba2fea245c53900c10a7e0309677005a00546868cff18e22cc468494d7053d094e030873b0d261d341c687191caa094c139828119821c342458e49224a05acafb83d284f735e413d803524ca5ad213dc2a104f6096222cd72909ca116224ad2650a0911663b08fe3006a124422c844f09fd0ec601693b285070a0c38c88110bfe551c23584712e7a0ec434d870f288a11b6238862488b7007c05943a98e6a0acca7443318eb642048ab855d1cf1094e03091cf1caa0a0439d838d002a1c642af88e5054a05b4129432f88fa2382181ccd319fe11f465542e18eb6373a16cc061071a08441ea83ab15bd0a1e39a8663071a1c64b5d89b12132183c3898755050e373a153c0df09290a1e39a85ca84d30a84152807e849f03249ef402d805a59dc030413785720362016c02d0ca600b4141801500c223fc1c68e550ec204dc312950f0e020844152915707a604645fd8370826f00b41418665049e018447f838d1caa005438c805d08d604dc09f82a70cc211ac02e8269050e1c34a868370854f05a45458538850f017439f8269054e4d0414387031a561552153c26924ba1cfc02e8741119223043ca906908b60a1c381855512a211b44c2428780ba5434ad9803509f20ea4150832f058509a692e826928ea327c2dd8579155509a63a088c911821e54834925f08da4eda09bc02d0cc200b430e80150e7e00b414180611caa01741c68145023e093cb5d82e108d6199447f87550eb61d84308871907321c4ca11871b25be167c99d8741118223348348841054e56cc22d84f9075217142f595611e262c6c65a8c03026e4584acd826884f7141c02a80b309fe03349ad424f805a0a0c0308e5511fe1d543b0838d002a1c64aa388110bfe198402e846b04f61cec143813f09220a8412c824f03320ac68aa83ce849f0b6415089c905861b4c12792ab28990a1eb5d96f7106601fc274849484f70174389973d29561244150943d0a4e09642a28de52e1d073e01e963a805b00b432c802d00c20c0c0e7827b24061a5c1c68719050e19a424b8a3313625aec15887ec84f7073c016869706060184198866909ca0e3400a8497136228cc13d87db0a0d125e39d838d0e3243c424b875524ce5ad224bc71921e239543aa9729282d0cc638c8061071a0c0c0e7967d05420ac466b41cf805a1a5c18180610e7e00541988571092e496430382272cca19a405981ce892f19a49a04331805a1a5c181873f002a1904306859f0caa1dd419884968cab0c0c306925d0e82230c44686410e7e167c016869727a2335c9679375249e13ac22e849f27863bc2320c02d0d2e0c0c03096650c82190e3348643039e0cc61bb83308c8702cc07e83308c830184b328303071a49743a08c2f11864f4466b92cf04b622842f88e55027e0bdc15082110e061c04ad9946b04b11836334802c8c0f1cfca458a95177e245ca3d96fb2d1a0fdc35982c72259169e86896748a7300548ab968486070c0c03085390aef0acc2af45398a720c0c030873f005a19a438c8281071a1d34510859f0aee160e86486f08aef43242e74567a38a0f3a2afc28104e61d341c680150e321cec66083d507a2182c0b688ed282d14e60308303005a13d61408273002a0acc27983ab027e1a34248890d11da593a279c68f09ca12440b095052a060f3c3808d2503fe24fc6c78686886f0e3400a96852cfa05a421b82a5027e14fc9b1812a860700b403084f306060f3639d838d1b9e395438c821109ea5aec39d874d0a72028433f8fe318120154a1d430389e601846e7838d1caa00b434780150e320f343348a3327860c0ca1d43cd879a1c0427a867f0a731a3c3a685031c2a01543348d7889eb1a3c27a43cd93625bdc84c96bb0e9a20cc3898c8507920f3429c855f0cd228ca2afca15287619a411885772226)))) (q (q (ReplayFast.packedGroup 6 0x2ee221bc743119a21044609069118620ac40d81bf004e1a4c63284372762471a245c775037e009c34983770e9a021473a836b0dce1a843a188c31056206c36b866f082225142098e7b1c9652bc59b94be886f2fe45d3812f14e50e964668841118241a45c98b7527622d5a0e4d2030eea1a4c277867b2192140c02c80af060a0bfc37396d51ac607246c7437786ee10dc599437786ee0e940df8c672e92190c9df8a4a874b4f344d5436f8e3a1c8c1b792c486ef19a432c81bf004e151434986110b8213bc8648503173a1174698805906ee49a46fc860b24b21a8433e85710e8e230c460888d074a3b745c941bf802a122c0df827c8cab1a8423f448b8916195433f81bf2eaa3c2c23b467f837e2f9a33dc69f09de3c0437d86f90b6e4aac1008e451b1d19560df848b2b622cca245c1bf17250dbead88afc85971a5c27790c90cd234c20afc5c506f21ddc34b84ef0b82432416c86c10d86057c198859e837f005424581bf05960fa48e688c90d3e5784461882b10360dbc61b8b8f17c646fc0ed91e086df47340df82cb06de2322307d1cd118241a4ba4871d0ed6100cae2448b85960fa48e688c90d3e06fcaf088c3105622345388ab71eda096c3ea82c52b522a021b7c3e90d3e0dbc24541bf802a06fc9e881bf171a0b2c8e688c310362f8486e975523d116e64218d8c8597005420d85b9037e183c8e688c120d2230c415881b0e3a0b2c596865515ee100c8df8e9d03b655f232ad1cd118622347b685f111921e544508b0b15ca1a94a0a95a104be50dc36d42cba39a230c415888d279a2e342f88f6d05962bb45af460f837e16e400a91cd118241a438e86550cf6100c3078a4f1d3a2942321c5bd12de26aa307d1cd118620ac9e68b8d2cb229522dcc6970c1d0de62e292030d2e0de492b8b9d09ce0d9229dc0b108de492a105c6a12c5906fe00a820b0d264734461882b0cfe06fc52f95b1123e096ca1683e906ce0c3c4ac8a84837f19fc321820b239a23243ca88c31056206c20d868707d214ec52f92f504b64d44346923b058a2a148f08e3303b606fc2dc8a728d1b1e5c3e0468795f24f3452f467f89de19fcb84962c8cff190c10591cd118241a4b58934d1741190e00a86590eee082c32183e919ae3c0437c867c8c87082c4d595b10c8616f459346438416473446088c31056292c5268a3d147617bc9cf85b90a62292472781b7237e28fa105c74d0d26082c92986f90cfa25e48e688c30c86206cbaa97810aea475c97046438e9a1a4c10592530df219f4bc086411501082e321820b0c0a25e42a2867dae124aaa33dca3f279a295a320d1cd118620ac78e95a90d420b1488c420ba39a230c4bc882b10361904105867b21ba56c40ed91bf160519ee5c78b8b261a2d9a105c20b16ad15162a285748c8325e432a86110cf6247cad88ad10c824c3451f467b94c6295c9868a648cab28f49e68a548c871a4c30746418d262944307d70927150b6611182d88c1b435c98f8d4f255a1b04115918a8c0f20347b645cd8f3e01f22e5c8c3119a206c4158841025d169e16285a68b5b02141f645a78d4256f22c1c60528c116069ab83f72bd115de5ba95b11621157e16294b68aab17bc9e74545ab62115a29ed47d2d1a56c4b884011877200421bcc77706f1002e3a691c301ba104415494e50b5a002a29cd1d921a9149e3a6928e8227019c0894505802a323227ad1032b210c262ff830889e71a54b4a44e5808e343a194c44119c5003e252800e80230ca4008449983d2450224bc59f041912560f385d089174c7c35094f688b34e44a324437ab622e4a1e6ce2909010ed60458a9c8763033485f8ac6875f1c04a8283708757318c4668841118620ac40d8cd517062aac0978c2a8753154c2f543a78bae148437343a5966a2d0c8d68b20869f52a4b0983ce869b10c41e78229044617040b94331899a17aa05ac36701690bde5b88b6d25862d8a170c431040e176216cc22b1b1d0a9e0b381b2853f37dc9f2428ba36e5442143c4ef13464aaa141d3251b650a0618f841d102909ee0da81b103ee05e2139c4ef2556123c5ce426f9fa63c9c3f5901084a713342cc421599fa334423e8ca8842308ec3f541dd8eea56b20b5c7792b59057e2818e170bd505063df8de3059d04fe302939280c309346ed402d888a1e84903401580c20e3409f82a9005a1cdc1e8801511da04fc1c680150e6e0aa41e8938d02de470c1a68210805b04fc32d813f002a1c64030838d0e720aa49c683d10406470c1d8802d2cca541410888ed04e6150410a402d8762005409f80610e720e3415483d1271a080c8e183ef005a59dc38c967529d207f4036870d0bda181400e85b71a4a480426b80b3045a1964686815f028232520afc76d0d4a34220a0cb471a9a28c456d834b1e0d04fe09f8061076a05ac0af8141027e1ccc1e6416b8282057c030838d027e1ccc16c82a5002a0cc46e7415f80c20e34b3b8141027e199c331871904a643c472a87610eaa09cc1408458827f05ac030828302be09bc09f81410e6a19acb329677071a381c331871903ba0a8415982f71b9e1d843aa8c7b04f507760a087350cd6199c1c68663002a1c6410883d507a209cc1d5819b11da32cca6981dd21024994b28426f80c2057c14181410cd609ba0afc2830282018439a838d2cee198c00a871921e2) (q (ReplayFast.packedGroup 6 0x14e6203840d05523fcc770841b076e1efc3c3915b10261e7429c8fbd1a8a5b2229cce7f045e03ec808958d1e4d101e1548ff30e7211dc313841b076e408cb7f8687192207f41b394f90fee3ea420390048663196c33383310d961e5c29c454d8d82496a29cc3310e6a1c5432d86c9081a11dca7586670d961db40a390ef08361534ab982c1057e0ae431685390f1e3d5c7a78f371e9a3bdc2f28f4303aa23423c7d6050d0235222e2cf631ebe129c7b0454d8eda0cc439a87150cb61b2420686d5028e11dc2a6878f1ffe27ac2e2908701b1171674f82c30b8a4b823c7c78f0ed9153619887350e2a196c364840d0daa102c3b6814707820adcb4e878f08763ffc4f580d91af21eac056854c8f5735e402c94528f1f179487746c98e6a1db4877834f0d8b0adc2f284308663199c3b696a306611a064988f0b0d525ada273c06909cd1776362899e89cf09041918dca853f09fc332869d06ce4c7405884e72bde0a7c16186c306e211c2273cd5105420a9417187170e9a17fc5cd82892cb90ec660e85dc853f1cec3c741cb8e720aa4a8281cb0e9e4f9414f86fb20de30541d8840b1b86139cb5a453f8d924bea1cac3950a7d11c634d8083006a11ac15f862484eb3214a3384fe84b31c5c34d873b0ef217fca61846f04d21a0423887ab04ea0e4c3b582590ce60b0c1eb96630751200602b926888e31a0401a827508e258ca3f6c5ff25551fae04190e4853f1c4414f47d588d611c4a0d47c1adbe2c9a3d5c40d02de0f3a3d0c68f06ea1af43bc96971b1e1b9a198c735126611dc32d87150f421de4349833116711e8649986bd0cd61a0423783770bb11e5e69380b5252d1e3e1ca95088edb166c87746d5804a43440b946c78d1e03846c7937b04ad10ee3ac8761087509c61c98270820b1b1ca1f40ad810202b4082434d8ef2250cb4b80150b86038433982a52a2e0d34017801d01660a34a8985068b8b170c339446f8d260d7606684e917390cc61b08427056e593c03f415f8ef2005434995cd276613bc0af90c90b8a140c23785c3066202bc1ae4331a4d20cc20afc5c109de00540a386930e9a167c99d8dab24a6057c36a866c8ed71d341c982a1049a46ac53c432f84c20cba3a2c4d70f7518b639a87150c171c3438896748c0f0984303448f8c5a3ac21ecc60b07b10eb624783ac8b6b1a5c07085b5173909c61388b768acf05842b384d88e6f1a4c14346f1828a3952139cae92662230c4508b9316ce09cc5c682c72be650ac5c786a106f109ce39f815f11aa1a4c27786d507de09cca73870d03fa393a375d0ed11861c74130925120e647a2370c2a927191b5639c860508ee20ca361c3932d51160e3a685828d833c2c49893a52d6d14fe29f8d568627027c04d83128d7f02bc1b48f7886bb0fa4070835d2ad11af611195428d6f02c423791288d6b11bc26a46afa9d64c641e8468d85521634a5e85c9142e43fa343c2a90e7210c4b7f94a92c0119fe85a83508cfb0acc98c87d48cf71a9423f464d81c255fc0578f788c870594b9b464182ca06bc0fc83ce8bbb1054b3644ed86ce0fa434f89ed0ef216244a1843b1f5a102c2e384ec8a9b170c07044eda302385c281448b813e1baa23bc02f07260a84a74443789da5a821c7c05308e50dde277869323310dbe4a2901e869336c4ac242f789da00d2167d2051f39082e79390e91dc1075e263864c837f03dc0778ede8373462c926911882a71ddc1f4867a822700541bb81bf004e0dbc17281d704161c8c23b874311862334415884102a6044c35a83491875044e3918743118623044118477123e097c1328c0f18e620ac97e881b23ae0dfc391866f08061904ad491bf27e20ef42f682cf0372491c089880082a706fc3918743119a2104460882320d2230c415891f04b611dc1bf82e5004e1a4c337878d27e20bdc21b838f20ca28a49be889b010a17bc9cf85a902a510de9828a8c85ef1c8c3a188c120d22a7c53e85dd1531082e0eb820b239a2f9a105c20b05ee2e942e58be685ef06fc3c68eb314f5082e0df8bb883af0dbc17281bf06ee009c33792c50e86230c46088cd105641a44118841091610dc10586b720ca28a41f89539070e438c210841f00d2090419180f31b96075c5348a650d5e4d72105c4ef071e2dbc5b8948704160bda21bc02716f62d8c78c84370c8206dcb69448b837e4b143a188c120d22d4c5b0928516a10dbe0df8377004e0dbc3a188c31182233440d882b20d2210424595b12a02153423b8643084207849828a528c872c6457f8b130bbb1814320454d95fa28f4579812f15e1122e1bb81bf06de1d0c4668841118620ac013848b0c8610dc33e854d14520fc42ee467d837e1e3453293fd1475190e4158b75071e15365b78ae529ba2dc2245cb5316c22d7c5a894db15c5054e5418abd20ca28a4a9c8153059e042c3d543ab837a22f21bbc37719ae06fc1bb802709de537c9f08743118241a4461882b0756122a2a2d0c90a0614ce05884728917009c6399749071e30ea1d5c3ab260a5d221d5c1bf18cd0e9623e85790a990dde0df802706ee0eac9f081bf004e0ddc1d58669074910de5338b7a87571dd434986bf26850e9624581bf004e1a4c3ba837703921d0c1d288cd1082230443d906901ae10dc4a283ab0af214cc2a2841f068a1b9c35092b321e634022a2cc6b12da) (ReplayFast.packedGroup 6 0xad40b782230ef25a5c4a192170a4e10d415283d707261e3c2b5853f0922021c35a453f8ef2250c39d853e8f1f1de4b4b8943242e149c0b784350e7616242b0853f8a7e0ad43bc8943242e1e8449982590cd910d6274852282df1de44a192170f42149cb4b843508621d841b0826902de14640704269879e539cb7f8268856b05a4114858d056a06ca293c73b0ef2250cb4b878f0e221bf438785270ec2545c21a8361044625aa3c7c77912861cecb4b8e7907a205bc15280e1056e545c1ae476d8b2e12223a2c207224d1c8e1f78d268e070b1c7fe91e08b7f0fdc1c085ef26462c54b7e88d911be177c446881b1056491c097861523c2551408784430b5221cc2df46f1848a255a375d2bb1ee104be4208821106204ba364d4fd16e51b165d88078849b1c4c126812721cd1456317851525011b0603580990a22469235ec31d25911a1e08c89d7207119fe3788c9a8ac7158c45b465584920054146448f891e4d322afc6ef0abe482a31dc7750d2e1954373460b8ef238ea304c7450ce916d632982878bfe1a6c14345a1a65222522a6c72304b61ed229ec4af203d14e63e38d0c88ef142c4544439894e5b62203c03f00f2474c0768fb2874f128424f80cd2c490d66070852303f259b21a6c7350c750c8e7638fa7095e3e92178c06500d63b6a14ed34b1ead09ce18e8272853727d4516847d14210a2e76482831e11057e0f98c46827f00f4509408d811a19940468663027e1984329859f028e0bc4b5b8f0b26a224c209fc08d0cc6167c99d81472b9a3d92046c147053604fc0af808d05820fbc335828b053a19a41a6429d89a60bc2145c41b076e57347a78f571ec60c7407b828b05ca0d44409878725920afc7a6428b9eae3d3c8898ef7063a0edc15f8f4d04e75694964408d82be0a2c09f82c1010e1de44a1808d0166545c268850682bf04fc145829b04e610340af86730a12109c215837506ce102c1f785db0cd6129414e8323069b19741a643239d763d8c15e953f1e990a7628484a52b9a36947a78ebb1ec63d0c198829d2c6a281214ecda503fa0f2c0b98c3f1e6e56447a6809503d23d5401e83232c3d057e09f828b053609cc1f785db0cba0b0c12d86690a9a3aec7b1829d05e204fc32e866b05160a6c13983ef0cd20b0c12d854d0bb63aec2068f63053a36945028ec10796057c36a429d894a13342638f5f1ec200fca9d42738ef219ac20d83cf128607f414e8359074e573492d8f0b2c0a14f49e682730ae90e9e1db8f4f1eba3cdc21c8f5486b31de44a183cf29f200bcb09429d8ef2250c1e786bd0b410a6e145813f028e0ae4154866b05360fbc753829d1d822814178866906990bc67b289172df64d54b88429d85360aa433582f10bb619a41f7829d069b3c2c3408412853b3aec14e8f6285e3176cae68f632b9a3aec14ec4a50566131c7a6953d1ec10a6e362829d056e1de44a1853d05350a76152866b2b9a0adc3bc866b0d7a3d5c7a586691ec6148468486d91ecd0a6eb4b82a50d7a03843bc894308de0d342ba91c7275e1bac22b428b828e04fc145865d058204fc335859d13363d9414d829d0cd6266c1f7866b2b9a3c2c88386690d010a76737833108620f3c0fe81f719710a6e15c828b827e19ac252828b06ce0a6c0a3899b0b3a3b8420d8f6500760a742158fbd2e620e9c6bb877e853b3fcc1db83cf204607f47d48439100640147de94f903ee315214dc2b7051704fc33584a505160bc44cd859d028e3b84808840b08360a6c7b283cb007611dcaa8923d05390cc6381860a85e30a2c09f866b094a106c753899b0b3a051c14dcee1202203bc14d8ec1017a486c3d296570a42205cb108358851704fc335828b1336167481190111f1607cc0a3829b9f163b841db8ec11eca3c8c08491ae851710c40fe81f705e205ca09fc13f0ef20a2c20385ea851716d41548539027e0cc420d822b08560a6c93a91e31bbe024400e8ded0b3e4cec145429b8a721034205813f0456038421585b50e7211dc15486270662106c161860905ca101c14d938d125a3b0499d8ee120222fcc7f9429b83fa498c2e1933b1f523d9414d89bb037a389a304c801051a007402d8ded0b3e4cec8db829a8b6b04fc19885b50ef226d22dac13f0a721034205822b01c20cc433685b50a424c7a2dac42b081a102c11585b50cd914e609f8779080e17ac09f82230a721ce415496ff295205ca29cc13f04465a5c29c8091003a05cc15c83ce8a7304fc11183310a720dd433645398ef2250cb4b95170a720f3c2d0c2c302e600bc00e828c8a730a940708521271619b2203c3310b3d0e9e0f581e91f1607f47d4429b9fe6102c20d83b70856404418e829b0f0e204c14e927523c6544214ecff320220c7477082c301de0d44172917326023f1a09fc33127d2168420d83b7027e49d4793840708161034a678fbd01ce0e9c3138739055211dc7f9829d05ca0d9c808831d0cfd0a7620d83b705b6401414e87871026563477a43a7a99e19b43bb8375074d101e9f485a1080e19b41ba8a0c827f0cc49f485a1083604fc336877706ea404450683ef0816103429c83a788760e9a29cc5a127d23b8485784a11c2e40cc793903d007258ec0a387a51eca205cae68f0b2146104a09fce6f0e720aa423b8407081614e4802893f0c120b8c34a9675027e1c44316ce2b18ed))) (q (ReplayFast.packedGroup 6 0x19941848653010a519c331866100f606b42f28252835b08240d683e9010a31c4669897b19fe1cac6848c390d46514468641ad99fe02146558cd3034b11f4819407b8e2e1a74005827f2cbe1d8c3318653000a199403d9275034a17ac9cd41a5957233fc0429467034e32ac669847d1f7207847b0407b8e2e1a74005827f2cbe02943b186630ca633fc00284f905fe1994042946708d60a2400a807b2bf64c5c08c808519564af4191809519a611f4806900120623f3c7c3831b1b8e22ac76d407b84fe597c33287170d3a002c3b18653010a519c331801500f605ec2cf933b2b9a0744655407b8e2e1a74005827f2cbe02943b186630ca6001405784f90cca05bc042848b00f64e6c2f5859f058606ac10280e1054a560410b407ba8ce00546be807b2682094c0d6826880f735f42f581ab0b3d0016052800502de1c5c34e800b0ec6198403d865304fe0c3443082c307d2122cb2f846b0cc61c5c30881a50b6a009c365841118162f247ec90171e5a08447fc41a5810a17640ae82c507d2021406d81fb040e1b4c140844d03490a0636982c507d246ac5a581a5980a2a243c6900a80f7194c00287170d3a002c3b180850cc61cf2002c07b04fe0294186816f2cbe194c33287170d3a002c3b1808528ce198c33082e5000a167c35f81a5057206843a283ce834b05ec2ed801505860bc415193192aba57ec0d294ab2de2079c14583c9116a0a0404982831dc63b4c3c18ede85033c6c1408f20800b01ec13f80a5061a05bc38b869d0016597c3b183e9010a122c23582890cc6199400a800526761afc15a95fb023200bc15882c3066e291a158c2b905610ad624582a30572190489380e1079e0b54b3f42a38586190caae400584fe597c329866528ce1844002426f82fe0a0a03dc27f2cbe194c33287170d3a002c0528763010a519c33186112682094c002c26f1e4e3f4c8088005047645840748ff30f5a0ae43158ee1184a01ea0b7c7170d3a002c13f965f014a1d8c04286630cca184406f816f061a0a8c171823905960ad412942cb856a4d0413742b58b86514a151c4e90a0509a64f995cd03a31bac75f416f82de09fcb2f87170d3a002c052876305fe199418480dd019a037c32983e9091611ac14486630cc207444cc82b904d2103c0139647159909a606e80df2836526c23881612939074613f965f0ca60214a3386630cc20b0c1478c251952327465587210e8623244488ca727e632920b7c27f2cbe1c5c34e800b014a1d8c17f86650612194c042946707d2198c33082530b86148406e91250bb61994331859f0a12037c13f865305ca179420a817b02de0ae40d083cf15a505be094813f02de40940e8827882df07b40f88f98827f3b4c7688ed71d963b1c1ed8ec8825304a47698ed705023b22094cfb50252025c0b79031207e3f4409f900e82df357c178816f095e1e0c8064129a00e400c80084af04f10296052800b0d3a1c5c40583050a05029615b835b0cc61984329800b0d3a1c5c3b182f91282198432980a50a362b72052c69d0e2e002c13f965f0ec60be404286650ca63a44050835b06ce11ac14480a50e0a4f7401a873d025205848ab83ce82534cec24b40a58d3a1c5c005827f0ec60be41b386610ca6597c27c80a108d60a240528c830822080ca9340a5acbe13e40508289014a1f5456940a5810a0284b2f87170e264f741e885410252009c2268bc918162ae47b78faf03b23cb2005c69d0e121d3437f87070e161d54329866104fe1b2c134800b014a13e418b82c109b5002e38586ff016a470c208800b23bd0a7e74e88dd0f2a4c9ca1782a3136d09a638b86250ea61c4a133d25b0226573212cc6cb067e218463c4257834e326a0bac4a5074e519c24f803102ea32f2115c71f25364e220e8c53d204105be81f8ee3095e40d20b6c2c11dc618bc15b8ece828716942e741058bfe021c33086530e6e335a067c67303a102b62d19644810f00543a68087081a033c0a1808d015a171c33940ad802a1d340678143011a05b40568653053e0962056c16d002a033c3a68143011a24cc043840d081602b41f489ed01c20414276866c820b1cec30282a9020902b6043840b081a033c0a180150e9a02344b58015019e1d340a1808d028e1cec043840d0ef227b4115875f075217043b59125072a02b20b6c60d002a033c3a68143011a051c043840d0b8244941ca873b08161de436389ed04561d7c1d4876b015b02b42484143819e021c3bc8015003600a4aa3814302da095c901816e84af0fa45de416f810e102c34980d30142027c6cf825682db026c04e801506ea0d9c213914b180a240448288f511e6242413093cd247e241c32d8902819f021c20597550452033c050816d06ea05bc349825682df034c050809f1bb905b606980a1013e10ecae58256819f08a4baa8087081a102c3bc80cf02da10ec12b85eb0b1a14842ec8dad011205bc3308267059505be6cf86d322e6323a0b6c087081a19cc067975508161a4c2908256819f021c20682290ef217ac2c685190b5d021e3bc8943010e033c4c48ca10ec20dd40b6826902ca0d74339416d813e028434582b72c9d033e00a874d011a00ac01480a1019e05cca738832810f5a5c39d92170a4e05bc1118087079e59b41ab82a50a2e0382043c16f0446485cb4b80872a2e0d844b5408782da) (q (ReplayFast.packedGroup 6 0x3fc035850d094e3f9c78a8fb11fd6024c1298d1f046e3fd41908281a42a09a60f481eb1f463e040d096ca846f04047f3806b1fe2143407f8fb101f23c5404982530f522ff47f487b310e2210c07182371fde111490384df0b4a19bc97486d10bb61b5c84a423782023f9c07f8fb101f23c540498bfd1fd2386c70e844b04fa3f94134823684fb1a0c94495b70c7249ba134c0431a86033418d90a705a619bc7d185b31d05094e8b08237857e3f0a10bc4b709623fac109ceef1fd908460ea8fa302364b5a0e8d0e922c20b941748fc3257e3f920e5c19b00d906de0bd96e903121574b9f8f4e835b15747c0416f9f623b3cb74818906223d3a0a9c9fb0426269a09fc4ef0d26100c0b786a106f61a22095c2c70d4a0f7c41788310dd2237c74e41298e5a1a8c2f8840327964ee43b489b7111a236c46e8615111e1e547828f10816b196c3338d270d9602d205dc38107ee1c9435985f5231a20bc46c882b248e55142989666814b029409596b0814b0294350827d19ae1aa43528ba115c24f42052ccd70e9e029409492cf02264e6c05d8c672e9209f40d693d1252e1f04ae287290806581a05dc129259e06b49e885f104fa0294ba4935d11b2236c05d882b0f82072c1f580851356571409f837f0fa653fc0db8152839709f4052974926ba02ec3e0872902524b3c0d693d107fa4c9c162801513564384946825b068a1f3a0d6c0a504fa335cba4816f2b8902ee46c881b02524b3c0529749270e02ea0b7c72908061da446c882b2b520d8c8df4129814a5d2413e872919ae1d3c0b781ad27364a5c3e095c5080604a43b488d9105656a48df9659058a06dcb6a93d08253335c13e86a10fda4f443528128835b09f4052860e82df09f4052974919ae319c1fe86632736009c3f686a10825054e05297490e5e335c29886ed0a6a14dc72785b727a2135c33a88a3114e434c412884110620294ba4837f19ae16941f48c672b8a0fc49c28a2921ba4bf496a842104ca097c8b582de825705bc05281130cce4e6a052c27d19ae1d3c052812b1b5e4e6c0a987c1002a26ac9e6816f8cc24b3a0a9ccd70e9e02940958daf2736480c13e91cd02de23040a990692b8a4a14633416fa7a2335c095874f014a36bc9cd91cd118241a45658ba10cb204aeb58816f273604ac5d0935104f904ae00a89ab014a5ac40b7939b0ca64b3cad887c10d3e06b409593d10f3209f20d6c65319ae13ac00a89ab055205bc9cd80a5259e56c497a87c104b61a7c1b383171682122c161865d016202442398237287a559486481ca82571a7c095416f8cc64b3cb5880a519ae1d3c00a89ab0cb619ac9ba816f18ce4a5c53095c50f82552c9e8416f974209f439295c50b7e528478b8554814b029405dc0151355029605287c101762e843ad816f035a001433392cf13024e6a0d6c0a50f821d6c0d68005259d06b60b780bb174202943e08085027e1cacae28381076e17bc334937508fa118422f866727361d0c9d094731826230c12f832b00d20a5441592470fe64bf4914416f81762e8405287c1010a04fc39595c507021d6c00292cf0bde4a7c132825f02de1294335939b0e862604461882b248e4bf429a8537219601a40358c1282df4dd405d8ba1014a1f04042813f08fa1d6cb588005259e5bd413e413f93de2aaa052c399256a0292094c6612d61029605d8ba118ce0fa405287c12b8a09f409f939b279a473496788c3020a19844508128827f02ec63383e9014a57141c087c11742198c24392ce82535ac4b5393d0817704a463383e9014a09f405d87c1279a1752094c1290f8257143b080850836196c9cd86590cba5ac49a0812b27a25dd413e412b99ae13bc6ff86a104fa0e5c2094129802a196c4d5939b2b6202ee32992ce814b0f9c4d5407b93d62a840998b7c805b55346eb91f70a4604aa002c00b0d3a1c5c858827f005a198c3298cff000a18742ff87010e1e17b4332866100161a7417287170c222f2436587632a1602146868d1100f61da446d888f060618c203dc3ef18160f441db931900f500b634e802d010a002c38b8762805b194c33280050c02127c30e86030bfe1c04387866304fe1984005869d05ca1c5c308802d0b32167c40597552a1e009c1db86af0d9601ec13c81370e021c3c1e883af07aa02c41018c8280f740b48038fd5206a08f4025843f04d61f9c3f7915b109a1efc2328ff5057248da016c6530cca00142ff86630cc200b436594990a724102016c6530cca0014300849f0c3a17fc3308279005a0b04778402d800a17fc30187010e1e09fc016830d263a1abc013402d84fe122c32980050bfe199433082790c02127c30e87010e1e1c3405883711de249d415c9505004e0fa44a18ea312fe354470f8ddf212604aa002c6630cca09fc330865300161a7438b82892cbe11ac052848b0ec602141f4816f000a0c2417f807b004e506ca4d8035005a07d4365925d0e86230483490410f8e51dc99c8ad8805b041c3b183e9004e02bc27c82ff010a519c24582530b3e05840d680bb0572069c82c83cf0ace35bc2d281f51faa40d481d8f67200e08f4023806b013200b205dc16102f6176c245801505ca0b0c0d582a52e064c5ca55864d0792079c094813f01763f6c82e803d206240fc509900e835b06a41109739058501ee13f965f000a1c5c34e800b0ec6) (ReplayFast.packedGroup 6 0x460c7f3831f01f63c5407f8ecf0072024c14480e30aba057c7c041b79fd2151c000828901c608240f681b71d9e04040298fe708620c7c1458ff30ab215747f68f81001a095e0be8f4f002a047412b428b836e3b3c0808fe7083a0c7c0f680fb1e2a024c2a3800105123fc406480c50bc20a2c0bd818b030a3d3c7c0856b06223fb4a0d806b087a0f32145c09314ba254c4a383b511c506de0f680fb1e2a024c2a382891fe2038c0328039036e3fcc2f0818f000e589c3ce87a322e2217c3f183f91bea464c7d18d7d1f0103ee7f880f901fa03ec7678fe71f6210740f681b70ff23fca0dbc55905f23fb2003c5e1031e488cb1340019fe20a2c78a82b11fd6000428582f080030a2c78a81b71fe6001c76780fb1f623fc42f0828901c600046ad9626800300042a382b11fd60a2c78a80fb1f62001c7678ff1018a386c70e8003007600f47a78fc305a63fb46998f810ada159434342d38002151c1458f1501f63ec40038ecf036e3fcc14480e30ad63e040f5864a80030ac47f581b71fe6001c767828b1e2a03ec7d8818f1fe2178407e8fe700ca0a2407180c9018a386c70e82d31fda14341828ff506421b646dd8c532bf2219c7c08001007600f45fe885f1b123d3c7e18fe903d204641e58fa313ae40e42d889da860b0a2c78a81b71fe6001c76780fb1f62063c14492391fe20a2c78a81b71fe6001c76780fb1f62063c2f080fd1fce038c3d187e3060a58c47f44305819a0324b2b85eb0ef23132169c2b11fd6033415ac4490986126a158c1b71fe6001c767828b1e2a03ec7d8818f1fe2178407e8fe7051209f420387a30f4e1f8c4388dbb08ee3fd47f78451056a02fc5b5841b083a3fa4a3492d90c7e3732145c0071d9e06dc7f98ff101920ac47f5828b02f62b5c0c68d7f1e9e3fb42b5806c85170ac47f580c5019a032c1458fb123063f9c0038ecf036e3fcc1448ff12b0643a43ce87a705ca0bb4174884310e23f0c7f288d71c623fd433786832c363fba158c0c5019a032c1458fb123063f9c0038ecf05120ac487482e505da0ba47e18fe500be0b4a16ac50b1fdd0ac606280cd01960a2c7d89183000e3b3c0db8ff31fe2032470d8e1d02f62b5c0c68f4f00da04642b6856b0aca275c81c82df1fd90a2e0038ecf007206dc7f982891fe21784b13879f0f4e347c43882891fe2038c06492d3015214a47a7850b051508461088f4e800f06dc7f982891fe2038c06480f901fe3c547d885e105623fac00381df03aa3d3c7d1821113b63fbc2d2850b0b7246a2003c0f91e2a3fc41588feb000e3fb40db8ff301fe3ec42f081011fce0a2407193090f5e1ecc3f188710a52557c05f8ff51a520614265963f0ad63e02158c0071fda033470d8e1d089213142b1849a800f3fc428680ff1f6203e478a81b71fe60a240648d9710d621a48cf8d991a3e4b4c7a78253000e12042a385491f020664036425381f23c5407f8fb125a63d3c07180c901520ac40ea85a513b63e8a0dbc2d51fda06dc78a830506363fac7f881011fce0a241918ff52abe21a468f8252864701ac7f8850d066e3fa414480e306464ba4a2685db0a8e14a483e9622866f03fc7d881011fce024c5fe87a904a50c8e14485a5066e3e8c2d98fef178e151c191433781fe3ec424c810702163d3c02795d886370c140808fe7036e3c547f882d51fda0a2418d8fc322c21ecc438955f046f08dc7fa431b860a06dc78a82d51fda386c70e831b064703fc7d88ff10a1a0a2407180c9283a51342ed85a50a5221a48ac8d991a3e0ac490392d300063fbc7a785b30422069cb9f8fa311e2071218dc4cf00a6156c2a987130c3e35e2182c1b71e2a0b547f68ecf1fe2143414480e3060a3e72184c5472c450c1601c879f0f4e347c43880a90b7a14a216fcfe71f86073c902916082df3c547678ff10a1a0a24071816f10d614a42ef8ff08563038c06492d30152481c15841b7851203e407d8ecf1f6206dc91c8ff105aa3fb4286828901c61e743d3887105be14aa17cc5470aba34cc7c042dfa2a20b5407c80fb036e09f47f58fb101fa3f9c7678ff11fda143403582890dae1b647fa84cd05be3fa46ba86271be20bc627c8fee85bf0fbc20e8bfd0862252213ec0fb1f6203f47f380f91d9e3fc47f6850d00d60a2407180cd019600fc6fe80790c4e1e743d3862b108621c413e86d70db23fd46ba86cf1fd219bc0f696152c363f943418fee84fb3fc48a896230a8e03ec7d880fd1fce1434035828901c6386c70e91bb0a5e3fbc2ed90eb1f4602540f48bfd139e31fc7f48ff504fa3f920dbcfb1036e3b3a16ac0cd1c3638742ac84c7188a421a167c289059e22720b7c03900ea08241448ff10192031470d8e1d233e18acac1962702f65ba40c4816f1fe63d3c08c806d0a8e1cec2ab962312ba3fac21e805d207219fa169c6230ca9073e76781cf1f850b2e3158f9c856b0a247f880e30a510a267f882891fe612e476781011fce12b47f684b31fd63bbc7fa83210a1e129407f8fb10bc203e478a80930db2038c6f48f8100ce07ac3c842b19e9e0a2e1088fee85130a24252962905163fd2151c1df1b6e54ba145cff10a1e0a2425280e3019a032470795b90ab23fac7f7849b096a026401880211d9e439408080f924fa3ec47f38f151f02094c190806703d646ca144cff101c625947f6810101f2))))) (q (q (q (ReplayFast.packedGroup 6 0x151c2ed859a81533c540bd80010122024e26984cb1fe635fc7f6405b8a1e2c5c7fa4043828e3d3a012c0431f0205ec0be8f4f004a3b3c0278001030a016c7f9408b800226647f581fd0a8e49fc26982bf05823fb493a8fc31fce3c541768de680870094767817b0002010c7a7818b1fe6488400e805b89a60242021c0251d9e05ec08c80152add00960c48f4f02f6001e00a8146800700540a4400180020a247f880e30006001c7d8815f00863fac0128ecf00b6101c01f879d0f3e1e8c3b28d1f0fc6024c7d1808b26121dfc10d8f150bb603f41278fe70b4a10740e28fe902220332045c003289a022c78a80071f62024c7d181d31e9e0154000811d00863fac012805b04fa0a2476784070f3a210c7f880c50b4a46a47f78451288a57fa049c0431fd60a24003802500b63b3c203879d108600047f880c9024e41b498382368117010c7f58289000e009402d8ecf080e1e744218fb100023fc406481d502de3e8c7f7812720da16948d44025800e3ec400080c901f23c5405480431fd63fc407c8f150002000c0038fb102be4c243d48765004a3454715944d1f0224dc7d140259fe203e478a80431fd64c243d787e302023f9c0008003000e3ec40af870f0e0a0a2407180c91c3638747f48431036a10740458a93043200941a78f8102a229b2021c0071f62024c76780f91e2a010c7f980cb099e04040018001051206d468a8f8101f602244d241b59fce3ec47f484311b45032e00080c90151010e0498ecf01f23c5400080071f62032402180a983aa095a021c0cb01263b3c0008003000e3ec40af8ff11a521f9443880a9008611246cb8fec81533fc406580071f620004001815f1a521f7c68f80931d9e03e478a80e30151057e0f681eb1fd2033668a8f80808703e478a80010e0a1c440628e1b1c3a010c0208fc31e9e04741b640cb800e3ec400180010e1e1c140648e1b1c3a05ec0c280251f01024e0038fb100063fc406680cb1f02024c7f9815f056a3fb20b7c1df0421057e2a48d328127001c7d880cb1f0207ac03a805b00ca00047f880e31c1e3fb4286816f01fa3f9c049862b18fe3f9412a815f013202547f78fa3024e527a0afc00100ea001c7d88e0f1fda05bc07e8fe700ca032c7c081eb1fe21434071805b012618ac63f8fe500061c440af8fe9139e3fd4316928882bf01d40038fb11c1e3fb40b780fd1fce3fc4286805b00ca2ff43ce815e819701d402d8065000e3ec4001800105123fc407180c91a2a048cb0981791fd20e4c0658f4f036a00ec70780791fda1e74286816f01fa527c7f382139fde02645fe40cb8002000c064812302f20e34afd405b800e000c000870f0e0a032470d8e1d02f60094b7440078006000438787050192386c70e80ff1d9e001c7f5805b02f6009456b85e5099a166a02dc0c5019a032c8c18fe70192385c78a80ff1d9e0a24ac1879f1a3e000406590e922c20b941748fc31fca092c16d4007818a033406591831fce032470b8f1501fe3b3c00087050e220a247f880e31c3638740038fa3042636fc87481d905ca0bb47a78fc3023a016c81c8505087a184495742138192032c0668e171e2a03fc76780c523063f9c00180010e1e1c1470d8e1d02f600947c0817f1e9e0b3c176892d1f85001e06480cb019a385c78a8ff1018a460c7f380ff1d9e000c1448007113a43a43d482131086179412790eb046f169414c421385163fca003c0010e0a1c440658e1b05ca0ba411b400380023fc42a380071fd6084c1268ecf23a61e743d3915122e2210c43896231fda15642b58ff31f02000c44f8fe91f462cfc0938f4f04a63ec4b4f85a50b660a668d48fee84a7178423b93071fdd093610980071fd6151c0008ff101c6032407c80ff049a3c547d88fed0ab215ac7f98f810bc207ac1518f4f04a61eb48be889f04af37dc7d142539fe24c240ea92911f45084e10980ff1f6209347f685590ad63fcc0c28f80849b001c7f580f91e2a01147f885472c4621446cc8d1f04a5084e2a380071fd63fc476782131fda00fc1c142138ab215ac56b40079fe2001c287850d04263fd211bc4f51fc9057e7678093851248e2003c54700023fc404980071fe615642ae8fed1f0203ec11b8ecf24e642a40af423781f63fb414480e3020203fc7f38fb103d60034190823681f7000407d80ff04ae3ec207dc17b00023b3c0bf8f4f023a0f72003c093000215c407d8ecf000e063c56b818d1f620f0c3ff8f4e81f715c400087050e22031402980fb0ade1124a0d910c81f703fc7d880f91e2a04047f380530a8e0004382871105123fc40628e1b1c3a0f0c091856b28e23fb404581991e9e077c02092a51fde112c78f836d04aa305c1868a42800f024c0008ecf01f6001c7c083c3024637cc112c05d036f00540a5400781f63ec4144800321521e8c91c400381f63ec40f5854705123fc407195a705320edc00184110836001a07dc54700020a2406680c90196385c78a95830f3a45c407d8f8102bf227c7158fa281f700041e181230fae0894a3440938a8e000438787050e220a247f880cd0196031470d8e1d1fd203ec78a81b71f6203fc8c18ecf1fce0c7c0af8ff3012607c40f98fa31f0215ac7f6828b2b061e748a8955b1fde093416f428b831a37bc7a740939d9e00e4049828901c6311a0afcfe9018a033406581b71f62) (q (ReplayFast.packedGroup 6 0x3e8c0e9821a8203079c06e85db00063d3c01284c91172126c01090e502023ec202dc0510bca016a080c8eb01f347e478a405b80a23fac2ed8ff1004a147402d8f8101f23b3c049805d1fdd03e626481a11b01024e8e9840908ed016e28e8ff11f6203d40018f4f1fd60124000806703d644dc0ef81d31e2a47b4070831900ba3fbc02d84b523f23b3a02ec4c72b71016e04c850b242501467f58ff11fe612cc2ed802500a2132c45c80b680ab3fac7f88ff30966176c01280519d9e474c02887a710e211dc3278fee800f132c5504003800203e402e8feb01263fb40018f8102323fc46e88ecf00b6088c78a850b013601548ba95ff1fde42340a2856b08a209dc4f140039fe2001c767800302363e8c0498fed00ba3fac0128e1b1c3a088c8e9850f0f3a3fd48b886470a8e227a003c003000e023c0498fed014a017428e811d00620074014802f1c36538c24d8d350b8242f405b400380ba3fac07c8ff3000612dc0804003829e4a447d18003023e04060808ece823f3ec402e8feb01f23fcc05285db004a01d401f81b30f461f8c6fa87db1e29000e05280011c3a179c7f880031d9e016c08f8f148007013c0d18002823f45d4b3c95fe8203013c0db403f807e589a049c0931e2a04040b98f80820300040498f1522ea1a7c07c8ff300ba3fac01285491fe213fc0808fa302364c1a049cff101f23fcc02e8feb095202942ed850d01d6088c2948ecf10d637448cf927b1f0101767f8805d1fda03e47f980250a1a12b408f886b10ce18ac0498fef09f23c54ac18ecf1ba2001c0d18f811f6215240f5816e823f01747f680f91fe612b428680a50bb6052408f8ece829301747f680f91fe6001c0d18d971f61047e0788528812703e47f984ad014a176c012919f0c56556c2a3854901263e0476792632b063ec40a48f1480b7009407c8ff30972560c3d388710f461f8c3cf8d1f01ca02942ed85290a1e142c7fa8fef260e02840e88fa31fce37d402d8fb080bb0894224805d014a176c0ab8f151fe2084401284a5098a3b3c078811e82af112426181191f02046c7d181ef020e03e47f980a50bb60094062815722fa42a43f087a31bea3ec46ef8ecf2b06044625c8ff081f3386c70e811101f208bc10c8feb00ba0894168811d0d364be4ae485fd1f9508667f8822f0222086476782230a1656e47f740f9814a00048ba81111c3a03e43dd85e32b7259e42ca814681f3044426080f90449044605282191d9e176c7f68ff112ca14340788529022221aa117c0a50b2a001a111c0a50bb60094b1591d28433069c0034211a9c6194c16841cf89f20b54294417382320054aff416fa2a245c4240801302ad052607a8025023f13e4ba98fee807303d40128039119d04467678025184104066a5962281fb173c2d280251d9e474c3ce884323523fbc28c94a72992175a07dc4450d82561426f83190d5a19bc79e8ff481f3047c08e84491c36387428e88b6819748cc4f840c58a8e3552028c02523a61e9c43887a31102161c23b854700a1024e2a4809303323e0205bd1f90a01024e2a4973f1f01014645c8fee808700540468176804b3fc40498fed0a1a01440128fb102f6000470d8e1d0196176c021822d019a03147678965016e03e40bd8001004a3ec40658043045a031405b80bd0ef2106c70e8e1b00a203340498fed05ca174c18583071fce561c0e7404380a200947d8817b03f207dc1e780fb24ea19ac332801504ce010a07dc0251f6207dc7c0805102f638747678ad702fe17a47a791bd2cf2051a062c0cb0bb6024c7f6850d00a200947d8817b0002386c70e8223019a3b3c4b280f1018a03e68de92691e9e007402c817f0a523fac7c0886b087e05cc8cf85470901031670e8e1b000205ec0128fb100a2032c11180cd1d9e03c43bc841b01263fb4286806b0616174c7e18301060e0312066cb872225032e0128fb102f600042bf40c59fce447c7f240a989a649d2049c05102f6024c2659274812701440128fb102f6000476780931e9e02a406287b715ad031602a8db500e242e2054c051004a3ec40498f4f00aa423476784c715ad024e76780251f6205ec0bf818d1f023fcc0fb8561098e14746c04051800205ec0288feb01263e044cc8ecf02fe001c7a7409380a23fac04980c5019a3b3c0658965004a3ec478a817b015103360bd8001133102a60fb81730052016c00080a8819700947d880c524c63d3c0288feb1bd213042628ff3031a3b3a062c0511fd603147a7817b00022664767818d0aba3fca064c1f7015103160288feb02f6005485b409380a23fac0bd8001133201447f58015004a3ec476782c300be024c7f98ad7031a42e47a7409380a23fac161862300be3b3c04980151e2a00947d8817b00021334b5f8f4f02fe3e040fb82d11fda1434054c0391916176c117409382f600044cc8965155e0b0a028cf1501d605ec0008051094a129c25a8fed1d9e0afc04882c11f8600847f382ed22c2468c3d88ff5102e0c84b0c40519e2a11740288093152e3b3c02280251f62016cb208c8b0f3e347c2de9308812701447678fe71e2a0b2c3d6886310d622748b0955f05ca0ba47e18ff51fca092495f833b05ba3fbc337961a80a33c54054802100a23f0c075817b01260b047f391610f5a1ecc8cf88712abe3fd48d18fed0a1a35fcb1185291fe6) (ReplayFast.packedGroup 6 0x1cac3d3887100d615c404c80011c36387410280a903d2057c0f68fa31fd2048484d8dad07963fd44eb8629006a08e43be810d021e1bcc2a740a98136001c7f78511088a4544241806b0132000442f831901c214847fa86ad0a55028e02e8055007200347f680031e9e01d41348ff1015602a40e98fa30402001c7f785cf0bae1694290920701460d22054c1491e2a3fc407a803900ba09a402a80071fde00347f6851100d6082404c80a91f46080405f85211fea02f419081c6817f026c07a80071fde1114288806b013200042e880e10b4a0c6427140a9800226640d08ff100063d3c7c0810900ea001c7f7851100d602a40518d6f1fd206d421793ef1fc902a6ac2885122b2050c0e240a3800e3fbc03580991fea05b462b8fe680bb001c7f7800d1fda144422280551fd602a402e88690f3e028c241806b041202640128ff1080e03d48dd8ecf05021b5c31383190d5a3a4c7fa40a99fd6001c7f7800d1fda14440018f4f004a176c7f880f5012614a476788691a3e4b4c07c40a380aa001c7f7800d1fda11142888851233e21ac02e85db0bf63fc202ecd99000e3fbc0a184dc80af36640a191a880ab00347f680071fde000c02b8f4e807300347f680071fde000c7a784a5099a015401c80578a8e1574aad80571f0101562668feb000e3fbc01285db1fe2024c2698ece80733fac25280071fde00347f684450a2200947f880f509a63b3c8e98dfd0f3a1e9c315862722a2210c43891a909be10e42d286d70d463fd4290849501f50036263855900a2424432d85590b31001e0038f1500aa055a003c00d1fda0174003400d80aa3ec47f880031e9e00940068fa3012a07a40e980390a320284000831901c2081c7f4832d064a0c7c7fa8fe70d060bec22d82dc8073143403580f50bbe348a006c5190002028410080e1063216cc7f880391fd6129c28680551f6203d401295591f0207ac8af800c80af42aca9740559fe201540038519234d015601c8feb000e009402b879d23a63b3c0d4805480af151c01c8feb000e4544b1185591fd9015602a8f150152001a02ac0391fd6001c0018f4f00aa151c05181a900ae3fb47f8801301d6588c28684a703b2467c7d1886b183228ba051c0550146001c76780e50ab23b3c2a380391fd6001c0018f4f004a3fb491a86c50f3a45448b88d91017e53b40d6405780aa1564003405580063d3c0a28e89000d00e600380031e9e13e478a80390026077c0ec8fb11d123e8a003c0031e9e05747d1810b01923c547f980250002386c70e84f909f63fc47f58057000e3b3c8e980f10f3e1f0c42381d32aae3ec47f681fb0ba606c42b5805501f9001e0648f1509f23fac7f88ff30142000c7a78e1d000e3fb4aab884510924544435927b2c46365c7c085471f6208140ce80432139001e0648f1500ae3fcc27c8feb1fe212cc27d815d1f4611440038feb1fe63fc4259809500063d3c0008e1b1c3a074c7d881fb0ba606747c0806703de132c16091a31fce315c7fa405780063d3c0648f1509f23fac7f8815d1f46042c00080b300063d3c7f9804909660094010804d00ae3b3c7e191d30f3e211c89a955708ce04ec7f6826113662c6c0d8865d193105762d9815c82df21244358d9682af3ec40a4c0031e9e077c00941459f460764009411f9fe60094000819d0122014caf68fea8193000c7a781e5002502f61608fe6814f06ec03c4013828a0afc0a28fc300063d3c08f810b1f4602740848f8100263fc40758041004a000416089991fce06840ce82ed09c23fcc7d887b10bc2029cad78817017a3fa41aa8dad0191051676780031e9e3fc40758041004a34f208fcff101d6000c7a78041004a3592064c6d91fe9004e7f880031e9e01040128feb1b7e4c2476787ad233e1f1400984b31fe6032409c40139fe23fac012800300263d3a064c0031e9e04240858f811f46068493f81fd06123fb2009d3090f5a1f14075912b002655d201cc4cd2b723fc401c81451d9d00e608f803901923ec201cc0031e9e077c01c40c98a8e3fb408f80eb004a000c7a7804100f21e9c43881491f02067c7f6850d000203220a4c02524e642a428680a100063d3c0008d33167e3ec47f491811b5a0ccc7fa919d1fcd051627c8f1501d6047c2258fed0a1a151c0018f4f0002014c04881451fe605240ce8fb125a647cc6cb41498a8e3fb40508003004a00047c08eb9035e14648c08319001a46840f98fa31fd206e4960414580063d3c012886503423ec47c092d303d605bc3d4411f8a8e3fb40018f4f000212b44b28ff309f221944cc8f151f6206849698f810f5a45f4a97411d81e60d0a08dc0031e9e0094ad7841d1e2a087427c82130fb902ae7f882c11fce03dc15f8fc300a601447f6850d0bb602ac08d811d0c4e194c239843d0a5241f4241411d8bb614347e18fe7023a1b5c6ba8fe92dde3f9c07b8fc30a1a01ac7f2823d05ce14a404b831f10d221bc4338d95102e217c8ff83f506a1047607b80010a5e21bc43688170fc6583c02d80191fc9046e7f38ff11fea1b6465487752a3d02ae7f38ff10a423fd436c8321195202ac3ba8f1509fa1b9a028c0510892130c6aa41019ab601e202dc0031e9e009410281fb04023e047d88fa303a65b1a028c5db1fe2000c7a780251fd6014402d81e702023b3c8e980f10f461f8c2f282011f62))) (q (ReplayFast.packedGroup 6 0x2d5a012c087171900862ed80a480271c7c4a68632801f00cc010828c801b03bc853803d169900263b791c0800f0fdc20940038986519a000c001001e000c2618fea8007000425280031e9e00a4767803b004a17340018f4f00523b3c0038fef0882000401d84a51d1d000600480011fd600a4767800f000600942b58559036200347f940099fe2001c7f780011fd600a4767802523a6024c3cf85db00ad00060078449018a004c0148ecf1fe203c4003800f1dde3fd422480031e9e00ec0048fb1004a00040168ff3097201e43d388712abe3f9c0fd856b0a3a538c0d88d2d2c5a032a016ce0f001d004e0098ff1001e00a47679467193a12e47f9865b0b31004e007805100123ec400380031e9e17040168f150a06004c31081d925e64a647d1402d9fe2001c7f7800f1dde3fd4289805905a2176c0148ecf00123ec470e92690072021425c92a10bd23fca014c00f0052131422480091f6200040298091033a3e0406280031e9e04240038fef1fe2142c04c80251dde0afc1608ff51f863f9c19080f70db2361c8a181f31fca3fa428e924c8053001c05b400f8052003c7f680091f62001c7f780031e9e00947f8802d21263b3c4b2803b01e2029a016cff1005200247d8800f03ee3fb40038fef00063d3c0008e1b1c3a176c016819d019a3c5400980eb1bb207642528fa30116047a016cff1000e3fbc7f685111d9e259401c40299fe23fb40148ff3001e00247d8802d21263b3c25880071fde00940018f4f007603c403c879d1086151c0a19206805b3fb40148ff30a8e00247d8800f03ee001c7f785111c3638742ed8ff1095a00e4767819d02ee0cc4016403980063d3c012803b01e20402016c0031fe600247d881f7000e3d3c0128001045a05dc0fe90ef2c963e8c2db95cd134e52240de89168053151c0048fb1001e07dc00180011c3a570c0cf8029024a048c021802c801f3fb40048fb100023e0400780390a923fcc0d487b680733fb40038fef00721f2c6cc9207007e16ac7d1403f800e3fbc0048fb103f6366490385a5224900e60038fef1fda3e042228511001e000c7a7810900d602640128159113e2cfc1db8fa31fd20afc7e180470072137c4318785047a387c7f24039800202746d680071c3e48ca007cf811fda001c7f780031e9e0094767803b00722594007955a80733b3c7c08fed0a8e15247f9896500123ec42f281fb00063d3c01d80071fde3fb42228511004a3fc407880790f3a1e9c8a8884310e2561490384df0a561a8c2d294191fe9003e42a885921521e9c03194ec801b12dc4f54009800e3fbc004850b1fe100260068ff30412003c7fa8009042e3b3c7f8814900723c52004c00f1fea01547f481ed001a3fcc0038fef0132000c7a7800100123b3c01d80ed2c4e028c3d183250fc6006402d85e11fe1002602a8fe901560024026831f0179002600682090006019c004806b1f023fb40a48f15007e02fc7f5404d801e3fd429080551fd207b40068ff3000e3fbc04c80031e9e00048f3881702923c5404d804d0152074c0598fa305ca080407083350f9a3f9a054c1ed000e3fbc04c885f0fba00946948ff0801f003c0a48f1481470194051400f801a3fcc104800f02223b3c01c8ff0801f01547f4832d03da00347f980071fde02640018f4f001e3b3c032803b01da028e88d9626801f003c7f580551fd20cb40068ff30412000c01f8fed00d63fc40038fef013203d42f080a3192500fe2628de91991003e02a8fe9065a07b40068ff3000e3fbc04c80031e9e009401f8ecf0152019c004806b1f023fb47878f15001e02fe0038fef0882000c7a78049004a118c422884b108613dc26e81390b4a074c8918fa28153001c7f78099001a3fcc02a8fe903da0cb401f8ecf00063d3c05484a91fda003c78a80e7090a4852007c4a51fd200347f98209000649d416081af1fce10c42b58d6d083a196c00740a9800e3fbc04c800d1fe601547f481ed065a00fc76780a9015703cc05e40a9800e3fbc04c81ed065a11040018f4f009246944248462807f019425b80ed223600fa02ac00d1fe6001c7f780031e9e00947f8814901ea178478a80551d9e00ec04984b92c4e3fac3d380a390e2073a02ac1491e2a00347f98ff10bc203d410480031e9e00e402a8fed01463fac0b79556814713441608209001a052478a8ff101ea3fcc2f0803900aa3fb4000809b1b5a3fd40038fef1fce1b648b68ca9233e199caad854724b24d0202ac001013636b47fa8207000e3fbc28e80a301c2449c18c83331fca3f9c6dd86d910de0ca44418feb0d7611242628d8480733fcc00184a5096612b493a8feb1fda37a40d7400d800e3fbc04c80031e9e00940068fed00d61444222803900aa3fc40a4896501ea129c78a82691fd649d416082bf03423f9c7e18f81008e04240548fe91ade3fd419086d922ee108c8a6872f08fa152c1c4823f15463f22054c0f5000e3fbc04c811b0a4a0172051c007000235bc1039127246501764528bfd101d015601280031e9e028c767803b01da01e43d388710f3a1d948b880071fde00347f6851100d602647f881491e2a01547c0810903d6055442f80a90402081c7d18fe907fe070a02ac05d02923c5402c809b1fe200e402a8c9d001a3fb40038fef0a22111401280031e9e028c767803b01da01e43ce91510906) (q (ReplayFast.packedGroup 6 0x1dcc8e0966b025204ec03c866b016602ac09c804f16f902ae09d86a90ee61d2c38d91c1193a02ac3b340b38cd605ec027813b02521dccb3591c121de198c5ca80b3194504e60bd80b382a211f42bd81751f224f247b84079802a2e3c027c7732382013c3338cd100f2199c027813b0ee61d2c38d966b0cd6198c6548cf5014a5d540a18b2f03ea0cba03cc04f0cce1dcc335866302764704877807917c652546548a030af604e203cc39902525b22027c13b0252013c22e80b300f21684758407982a604ec0a4934d11b2206c05980790ee647043318a0b23ae2b020a9c13b02924d3446d888f10fa02cc354804f0dae1dcc3a5871b2cd64704335866328ce328c31b847d051e4a0c37685512aee35d481a40b38cd60524027845d0276123c3b991c12cd6013ca338079027643bc0598663138e27a45f4407982a60b0403c87732382013c335866325e6054c160815521de58741cc84292bf606ba0aacca10149054e3b991c121de013c331866b25e609ec1cc95fa829319ac05287730252054c0a482af1ec905260a98773238259ac0279467029204a487781551eca4f24819829b1f1605446128c9c82ab1dcc8e090ef0452278a0a9c04f07321dcc8e090ef0cc6054c11489e325e60b04029814b194258740d741538ee64704a4a41498cc61dcc8e090ef17de013c22e813b180217bc30a889310ba19ac5ea814917fe15cc25d4149827643bc60085ef009e11743b98615111621dc3a5871b23822fbc3358bd508fa18d41478023180e1b5c449885d029204ec3b991c121de2fbc23e8075028612f42bd89cc829343bc600814904b60984161836715f90526877813b180217bc09483a11769013e877804f17ce198c0278773238243bc5eb90ef009e19ac5ee8bcb02761aa402787730e961c6c87780fb065e0fbc4a18af6809f19acb3587732382013c0a481531de245e48bf8ee3096e40b20a9c66306fe328c3b9813b0e961bfc243929716350526027813b07321aa465681290ee659ac8e08ef1093e1ee49a44145893e12840198190809f1dcc36b966b02760e6409482c105720afc00082930292013c0a281f4829304a4b358773238243bcb1f81491bbe3d7c7b28f61095232742a48f33033a553a0a4c431160e32da0a2c37f02520e7c09d86a9103e216c656813b0ee61b5c15c80010c5e1aa435082c100ea47040a29495028602920a2ca75097d013e20d8f6720263f546ef804f1d463efc88993171e523eac0ea88c6827759ac09d866719f904ee331813a82871dcc8e090ef0452278c3a587012cd61ef439b846f05820b8209dc6d702761dcc3a587010dfe59ac5598cf1186616ec66d873719f6181c94b8b2a82770054b358b8a825304a4095c489014904a609487730e961c140968e512cd65ada094c6670ee64704095866b02523354331813999a2327466580fb080630aa095c7730e961c140968e510cce19ac331812b16fa1dcc3a587051ca211f45c98b8f2dea2e22095c0a5025a1dcc3a586630cd6199c3828e510e3659ac3de84890d0201ec92d832f2c0904a6094877321de29c409989c323e20292094d0ef0ee61d2c382812d1ca22d5a092c66316b9048e00a8b82824300545c74051814a014409097850afa1c842bc92e1193e4ef48b2845d002a15d4ad880c908ad0486028978500a215e464f8665275d014609080a50f8e1cfc99d857109120144759412182421c84052857102465bec4ca8d072eb231cc3a188c311921e540928cf922ca117432e8d070be2228409487750d2e50ec31d8fad27d60e441af91128253341c68581f50c12232a092c8a10cc24dbc3288d0b09ae49146804123824604949ea812919e2512432b8cf482531984328944919f9049667986610ca2340c9a88cfa824704840528571239a2304834812328f6122463692851869048e8e688c120d223243ca88c3114222340528721094a16942b891651eda4ea422e804b024604943528458824b197467e4123a4061dd434b86570c763eb49f5847f18660d141b2928b2e2d04863328ccb19aa1c748e688c31142333c8b2944908ba3344ad1865709ae4e04666411f82a6277a08ecf6d1719046e00a8b8a8223087c153410f848a20ec4579446821b0dac31d40b5816a4db2080c9eb0cb6281c4ff80fd81564d3207dc0ab264503e63318ca281df5b6c2d4812881d7199c65440e988064fe2073c1ed023902d63a680b481cb18141ec404d8e3e0132066c1ef2b2502de4b480b68197148420040c98b2a114a063c3f70abd031665180bf8cc602f66568cab0ca619848e688c120d2327c7328279293102de07a87d08167328c5ea86610cc6194c6548bd326a22f3a055c5ef0d52236446d88dd111a223c3ca8eb12506129c36d40a98e5a1aa41fe9454814f1d0c46188c9100e1e54051d061018e502a04cc4030255024e049826106960bd404c81e50745026640d883b03c63dea049c26110121fc4869883f1f8a0e8a024c2610be20e0416391db21be186440f881900921fc444b918705e60bbc33b86791a5e03a40ec832d0a2607c48da409185520002045c36707d201e64bf80a480cf00544de40638226016e04380a480af2ae441c89a680ab01ecb5b847d13ed0146a3b87c707ee2b62026c7250e56345a021c19b216d00fe3ba80a480731a9414f402d80a603fc04840298266) (ReplayFast.packedGroup 6 0x3aa01cc0bd007232a43a987611b5d00e600a8099016e00e40388b73017a1a4c34f8b8d15ce296c35280d5041e01ba05bc07117010266038809900e22d5401c807116e62e0469c834b0d3e2b9a04cc693171901c604c80bd01d61a7c0388b21007231841a5810f048a1bc441d88af1ef6107c36f832d0a1e02da038c69f007201c4587869318be48c41c08c0c80e31d4c05e876100e236bc65440718d3e01c458d40d7a94204bc46f40718de2024c3528693154d00e634f8039017a01c43b080d714c22e3206bc76101ae02f432d80390d36328c5308bd1163e4e8c65d403983661b5c33780bd0072196c13c40398072026634d8ca2807300e406b807101322d54077954b15e903be06b80bd01de196c5e740998d3e0262077c0bd01ae013c3b0875901f2349c1b38ea3247e07e48868b070832096c926833d061a0b0c3f59274813300e41c385f100e21d843ac81f103ca1cb407c8099247e4f2c04b8ae704ca03ba0f8c65b017907961c38cbf01322c7201cc0390365078e33380bc807300e407cc0d700e202fc6518b8117aa0dfc918869f164100e605e80f901ae078c038841b017a196c5e78b7f0e520dfc91880390e462c720f1c6a508361d843ac872503c60fbc21983450dba22b4834876683c71c9401c410d81ee1ae206bc69f017a1cd4038875303be035c485808d2a4a029206bc10d017a196c0ef8cb10cc6328c06b81b325b601c43b0875903c648fc1308b8d16ca4f2c45095c083c702f43318ca30cb601c406b8cbb1846552c5bf41df8276013a0d9c0eb0179043605e80f900e2035c5c08cc31852552c59040d7817a1d8453040bd802a2df465580d7014a02f46518cad022656c405c88c31636329c34f867b021a32a206bc0a51956035c0438cab03c6035c00a8ca90366077c5548a5b151e29fc9a89357000e169c55241df802a2df465680e70172172c60f41b39956077c06b80b9119a328c00a81b303ca4eb45738b21025e2c3a0f2d3db1485078e0ef8ca31956044c0ef8cab03c6029458d81c9193d078e05c88c3002a328c1228b7c83bf19842ff86530e6e327a0ecc6a12a3d0756142846c83a700540e8c4570aea56c49d741538bf217dc43f8152839f16ec55941c78c5e00020e2c113275d06f605c82ba81fb076c41440e7802a039c07e8c6881cf2dd40e28c7125ea099460781bd01ce31ac15481c518e202e4461881b15220e14415888d23c2076c32e8e3318ba00040e686e2838b039c32d8c6a80af039c635865b01fa31a45888c712b62015a07ec3bf01cf039c07e8c7081cf31cc073935118dd03f607e866318d103f663980e718de4d4463880fd0cd631720e1c7250d5217bc443889120c61af431940fd81ce03f463741bd838a31a40de8c6b038631740738c6f18e6245407d41c59352198c63841bd8cb631c432981bc838719943358c71037b044c63441b788fa304a073c0a50cb231ac3338c71002a2dd4073911d0702303a073c66718e2198463481130cc231a400a8b7504be0994073866918ba1964635866718e21c7c34c85ef12960edc0db88c31192206c44893590d422a446078c73082608ac3188385080a11e40c840e78cc2039c3338c7081cf00542bb8c68818707b418f80e70fc6030a0ddc4570aea091432993ae837356c467a41b599ba1a9466f40b98e8e473405c87c70e861c8438f865d1a2502e63a1871f239a34048e681b50e8e15c48e6873f27ee4fd40b4906f017106de3a1871f0e4247340db86591a2506de8e680a5036b17048e341b3960200546138ca318524f345b241ad9702100c5b2419182ba1b92030c6f90e2e425a02ec06100b905de030851482eb0184865417380c20f120b8c06117f905be03084e482db018414b415f80c21e2200bc061002d0576030878081870184061415780c2217a0aac0612349054e030878a82a301843c2414980c222fa0a1c0371cdd04ee2c580a4827309848fd412b802a2e12094c0150ae900de01b8da4812f1ca4987404980c20122005c3e90016182a030c09700c247344c9409791860054415893b25fa248204ac6530e6d01be0529531137901864c98061129e24ec0378095012e0f8c41888df294225f432d898a815b0724052406f9306199c4c54061814a262c027859300e2165c49088e711f604cc49d8e4d25f9015e00a8b74805f051c13380aa801f0dd400780a5010e3adc34787770dce0b64218910d1b59003e0bd86670cd204a40078147005e02b4030806f0ae24cec02b8ec10b8235f46708f37037a30e2037c17b00de02b2030c17b015a0184037c5e51ec901860bd8585290a307c9aa8cac805f04a432c86690cc2199c1ba817b2b9a5adc03d91eb24b61c7c2c28741118622347b6825b058618ec98c867d0b465344b02400f8252196433083750eee05ec8f78e411d4610c403784db02f63ffc101802f078e0f0c1e582c30daa003c2b28060805f080c0b8802f003a3a9c4aa41298cd219841ba817b025210ec93a824724ea50ea094c66902f649d407f89992875049604f80a101a2034c91340b381420bda055cda51b4e1d8a014c9c3005229c203cc62322c5013e3338015009e43bc055812500f2013c87780ab16c204ec3b991c116b219ac5aa847d2de902ae02780ab025626f2055c04f027604a4b358773238243bc33580ab172e04e45c040aba1de)))) (q (q (ReplayFast.packedGroup 6 0x12b4009400d805e19a4006402f80fa00bc01c803b096212e474a407d805e00e401d800d00561d5c3ae86e71dde359a01dc02f0072003401587570eba1b9c6bd84ad096635cc7778d70805f35ac015871700fa00ec03f8e571d1a57542248de91b3a5bb49d58dc91b5600bc709407f801a00ac3ab875d0ab258fc373403b80fa00e425a800d00561d5c3ae86e72c523a92017c2ed04dd004e3348038801b004c6b58097007201fc00686f50dfa197401d8e6b0db239c46ba83d1005d00ee0158e5300721d7c3ab817b243600ec2198e6b0db235d4738403b81ce1e748ad8d4306960d1c01d8e6b00021b6473880a52b2a08846ba80191cba38d412087bf07e247fa01dc34b0f4a205c7358deb0db21f340628e7080271c5438c8b8f005635ac7298097007201fc00687170586096c32e8001063a004c0bd921b0f3a1e948ad881706aa0b9401d8d3f19fe02fc2f78239027244e201dc91f052a06f487a824280271c645c787170ebe1d5c3ae8013015600ec96881b92ea1025e6b58e6b094a01fc00684b5095e025c7108e252baa2abc7778d8b1bf638bc190913c812f12bc25a80971cc22abc731409780fe12e425a84a50e2e1c543368099012e38247078e128133189c25784b9096a00ac72984a50e2a35843f9915b1a3e1e743e4817b01323a1474685590b3d02660bd87170e2a1c64b5f9161013236a474c817f0b3e15746e0409982f61c6438b96bf0eba575497c8ef71b3a15840bf8d8280ff00ac72340138e32051a006ce6b056600ac6b58e5301321c5c38a866d094a004c4308e471c0638d4050800d1ce219bc19f8f3c80271c5c38a866d094a0a3c01582a51c8e380c3fa87a710e201fc00982e71c6a02942ed8dbb1ce25bbc284852880271fd43d388710f3e1fa43ce9151007a00ac72380c1007a00ac72386f90eba1b6473896472dde4c2c28f8e671cc637c4009822b0bf209aa03fc7170e2a19b42528e030fea1e9c438803d0056391c15082a50df21d7405b8c7900fe030436c8e710a425bba03fc6f90eba0b9403f40c59aea3972060d29d018214aa05fc7170eba1c6474f93010a0d02de38a80c4813335ac3228098814300f438c86d9171e0c8438b929d04c233d204cc65d00f9025e7058e1080fb026401c406d8b2a0292015c0b700da00ac04b875d11724be4aea84fe80db398c0158039095e39aa015c75f0eba01b401582bd062900ae036809f0eba1be4050868b0136006c01583450e2e1c5438c828d1c6a364c70186690cba17741758913121e24ac488406d80da01f40528757059901f603e86f50dfa0adc05f8e5d07a2251205fc333294901f60368229043e1bd4215817b094a025c37e86fb1cba02346b582b7057a0f440008e03047600f403e879d22b6580c6dc909b197102360ce84cb09a6068c6dc8e631cde15240a1406d812e1bdc38c806d017e023401740bf82060334116406d816e0adc38c81470ebe1d5c38a875d00da28144de80bf01560d1438b86f90dea1d5c38c925b1e164f34b02836b12624f5c350868103ae17aa05fc715012e16744cd8e6e80db01d438c81471ffe025c1028deb0ebe1d5c3ae8d6b017e062403680aa819b1bd437e81f903ee0f4c01740b7858235aa04bc0b7012e05a406685470e3203aa066c55d012f025c05b86f50dfa0f5204bc0b70552025a05fc0cd1b7102de15b80970cba00e4160802f02f602dc735402f8e2e1d7c3ab87150eba1c6401740bd8f725bb205bc2bd0c4e35ac0008e0301e212bc3e48e630f3a18fc8ad92791ce1025e05e80cf056e02dc05f8097014903163658bc91ce102fe37c86f50dfa1c543ae833329f60cd41e88c0b17923a0204bc7150e2e02f415e80cf012e19b42c485c9018a02fa05bc7150e2e02f415e80cf012e0adc3368757016e0294a2d81fb018a420a05bc6f90dea1bf43ae8333016d033e38a8717017a0b0415e866d0a8e1c640678e031ad600f406a80eb828e050a06ac4cd098e0352067c7150e2e02f41b9836706c20b0415b82bd0cda1bf43ae943d0b1e04444ce972f019d03567318e6b07063982066cd6b030637aa062c36906b625aa05fc757210617aa05ec2c10eba35ac3348e6b007212e425a84af1cde39847318f732baa140a05bd4fb07a2009a05ac58d0149026673584af1cc5025e3af875d062a0d4a03dc7270806436a01cc1f100723292037c015011900e6656809700f601bc01c80bd002a2b9c33380bf1952328c05a8b730d9201c204bc09700f600545b24097817e328c0f185ef08061c9465486a900e64e94755809711b201a414896db091e110c08b804b02e901ee05e866700f6307c201837f00de1c9465486a900e6025c46c88db103620ac4508825270a478469792d507760ef402381db021608f414981ef193e1694066965b0fb217d49228151088e5b6a03dc1b300de2c6c01c80bd0e2a029403d8ba314de2f3406b874f24a62eda03dcc9f017a54c435486d70732189c275814700f602fc7b383770d9501c62f786a9231a2c54a1296fd11b6237407981c30bbe223c3fd928310e2354a037c07103c632a403780bd018a121c130837d07022e8c39a819680e300545be406f80de02fc65185ef002a1c9405e81e319521aa49d1891d16e606b45b281df231a4e941c38097193a2364131825d248e045c29a888d02ea3ac2037c0bd0152) (q (ReplayFast.packedGroup 6 0x230483488c3111a1844063809704c203343a780cf025213bc864845d0c2a17b400f4129802a0fb408980b9118241a404b80c704c203343a780cf02522c0c59985cb01cd04a65208a53147e293c52886a5000d03360108b050b7629049428a52812f00541f681130172230c4468611012e493c30a8b8d0bda1d34066812903a213bc00fd6550e6e20cc39c801f04aa19740624097818e00541f681130172230c450861108ba184c0948b8d0aea1d3c0678096825343240e840c7802a044c05c88c120d2230c415881b111a3db430b861b0dde11741ce8b8d0d26432401085bb14ae29640638a68824f00545c940e1848a048204ac6c301a9006e41e8127014a08a43468015044e088405c88c3103605a439d83b106ae147409483d3297a0df4152963701c25464246801b025a0e7c04a41298b820fbc75991c6824f0294114811300fd045e34f80be822302e40054081a4ea02042788506821f3bc426a803880bf017c979869f059103ee2cb859324b6040449840f98cbe17aa078d25b00525adc9d19604801b0034b964079801a01e2077c00d0b0503ae00681dc81d300340b540d9801a5a7206ac00d1fc5033e0068e74819b0034b4d40c5801a35e2060c00d295502fe0069252816f003421640ab93762a02050c26127290126024870281332cf45a293511691025605c88c120d2506c48d8919250a249a046d1e517c5009e13f800b80fa005404680270132002c04a87471186230483485b500425e042dd91c7187a06ec0398ab2812b01f401385ff011a025401c80a50b0a15c48e391cd118241a4bc0930501ce1224970400b80fa005404680270bfe58cc235869b08da551c0508021014a002c4a280ab17262aec5f383ab187502ae8e688c120d202aa05acb9315764d9461d40ab80420294bc085bb238e002c9828a908143003439b95db25560b5c31e80350a82150c0938e4e8133023403e8027156e194c2ff873700e9009e03e808d0ca607d40de88c120d2009c05280510b825e0405091c6804f00e400a808d00fa194c04c802719f62f84683930d1869009e01c8015011a01f43298099037a230c4508027014a002c3cd8d0116665a9c61d40a181d230f204cc1bd119222440fa93e10d962e3c6818cfd156e342c5f18c490bea2eb4b578a030c6233441478475016a3c3204bcb8f17262ba45b382c72b410236330807c80ff00645ee407d838a044c03e80a50b82278203ec07d022633e483b8c3080fb044c5ee40758b760082038c0d9007100eea9880a480270fdc0099356806f199401c402180424ecc8e3803b006e0294a98807100ea2fd4539812b0cb62fc406b8ba680eb471c01d93050076471c1fe80a5006e165c09588d911b6237c40d88251082437472d8421025a053c10481ae80e3199c01093b280c3003450c8e74806f00dc97040218252008401d80b9238e2ab42e58c3c804300849db80610cc2471cbc0925f07fa5c043298cda806f01d40388037238e00e466c86610ca2337c9a88cda80eb00542ba8aad00e2044c8e380b9119a00ec0978c2c80e3338401b866b007100de00a8575006e4ecc556967b0b0a54746164037814a24cc01b8071157a15ec252865b210e0694561407182f600540a3812b026600dc0528071198e15ec7b240718ee2470201bc0370076083c556403b80424eda01bc02102f60054052858b028e04ac01d84a51e86553401b8ebb10ca43944cb85c4806f129403a917b2c864ada015c0fb00e10086052802100fe00ac03e93b30172230483493d9238d008601b802100fa074c9d9407f8056021c66e402180fa4ecc8e38eb307de353c010800d0d2a1d3492980a4804301f49d991c71d660fbc010808d00fe346a046c02b00fa4ecc8e38eb307de008405c88c120d24f6468e807f8ef2250a03ec0a5025200aca988667238e27e432d80870d9600540a3803b036a3d9a01dc133155900ae01d802b276501ee00580a4807701848e3871d00761b5cbc092f7105a236c61e95a901d20b143509555036900ee01593b3007601860898cd88077198466f40378cc2497a015c02b009e02942c597848057013c0528597238e04a45568bd913f20dfc8eb8819104601ec6164019876e044c6349333076e044c67c40138e3a104c9aa94a30f261ac402382e711a5003600680371ba2003400c808f005615c400986f50e2a1bec265865d057239c4731856f007500de0068019011e00ac0098715006e151c265865d057239c4731803b838e2efa01bc037005500667358039005612b42598e6300323982015ce6f00c2004c006802b0eae1d7426986e70026003437a871500750186006875d0992383cadc84fe80770ae403040138026029200cc00d0e2e575a009c019007200ac7238e6b01ee004c00687170e2a19b415c82bf0c4e18fc0008e031cc60c744ad823b0a1a12b42538d93029239bc730927510ca06846f581eb1b7100660158e470d4200343af87570e2a1d7426584d30bd63eb407f808d003238d401d82bf1c060c3c1738b308077003473786f50df65264b7d96cf06ae37440a14013801a004c269803b2c52398a01dc02b001a004c26980391c8e39ac07b86d70bb61c5c3ae806b0a1a129c730886500a611cc6f5844b0a5a140c4338d6f02e23972009ce6b1cde00ec0098e628077003477784cb1cc200be25980388027) (ReplayFast.packedGroup 6 0x23243ca8737004202140e786a92982502c591408599fa5304668406da1da23243ca88c3100e01444918c3700ce028c581403780ce014438e800b04b6479404680a715ed0076033866100da007401b40758cca019a00ec0670d2217fc0ea95470e9a1c742c28579003a02e4464879500ea096c32996330faa01f406a8b23199a124c668407d80ce194c05c88c90f2a0144a7882c526ae30cc5818493186d01d605c88c31036019c34885ff03aa551c3a6805123b60e741be8075012a274203ac0671646029c668401d80ce2f8c005801d15ed01b602883b70a9a002e332800a80cf005c033807f0172019c00a801e80cf005c67c8b2900a230c405280670172021c9aa88c319e620acadf81db1561019e00b80a51862019c028801719f2005492d935480cf5d6403e4063811e1654bab4051802a005c0288b8880b74c64af74051802a194c33080510bfe1cdc2ba4051802a2e34093866128922e3a013c665004d00fe07980c2804b4e148ed8ba4803f005c67c80e717122ac42e58c30803b096c053401b817e029200bc017004a044c05c88c31142007c00e92f5111a493c22e801b007209940e6881b0d3e0b94540893918760e1433d832725d630da00bc025022602e446185f1003e007497a888d003600e412f8265039a01443a785a51056206c46688c1076e0e0405285db022e039c09e803f00c6016c00b815f0322170492e88372a82172c43a81b71a01018e8f083850216551455d403f807e263a02dc3b703220242012c0510e9e007c02d80a5022e009468384a301cd016e0128c3480a3044c05c88c3003e0084012869f0b762ad48e393d50cf62acc32c8ab6804b00741d98063003a0e6400d81130172230c415881b003e1844033802101ce30f48f0812d004a3e542b486a1058a001c05a40258226014400f869f004a04943a6801b0172233442086110e7e01b427480750a0e11cc041866d05520b0cabf805b02ca06aa03ac271016202cca0d81610dc219b2036c69f0a0614cc27f40678d3e13ac277854480a3018c00d861100a213ac1bb4051803a0e6408980b91186206c0738c3d23c2128c785403f825e23da012c0630e9a006c01c801d0732044c00f869f0c220dac32c848b007e029406781c926b200942d6917901620bfc2b480cb08e604da01fc063003a0e6400f836b0e9a006c39f80a50eea033c0e480250b5a167c07c40258d3e0c5c3ad82aa8037019c00f869f0cd201b400d81250a7613bc01285412b65006e036811300ce00fc0478611003a0e6400f801b02f612941728051014a1adc2ca80c902964c5c10584f9296501b608980b911860074033812d1036478461e4067807e01d4089803f00ce026c00f80af00da02c434f8271010a10dc01a4085811e05840d581b10b2a4c4c119908906b2136203ad759014901b6033803f094a007408980b91186023ca8c805100da117423484f91d16029413285db0b2a3b8481e8dc7191501b601f81132a32007c06480a480cf019c01f81130c22006c047803f02f6129400f82e500a201b41054067807e044c00f869f04e2023c05286b70b2a140cb4080b280b708241a280b7084a039a01fc03f0cd2044c05c88c3103600741cf86ef23c2007c446861508ba1eec61d81130172230c00f869f187a13bc61a867b186d00fe00f869f0cd2029463d86b7003a0e6408980b9118241a446189311e164d4433d871d2d6e47ac3a6843701de045c298819325ea0e6c13888790a82160461e402585ae5a4200ec015022602e4461801d171a007c34f8025171e19ec5c94025802a00745c681130172230c00f836b0c76029200ec01f003a02b400e801f0e9a009404280cf0149009600e803f004a0054089801d0cb2007c1b580b9118221ec83486690072016c5cf8b970bde0764a39405b8042016c9428b6d074a2da202dcb79074a318a00ec015003a027404f88f52daa01d200ec015171e0094089801f04e202e4460906900b6019c00e85750a8203bc5b38b9326a24a145bc406780b61a7c01a80b12e1e15d202dc4eb0ae9009600a811300b6044c00f8015017223240128b8f07d21a7c3cc8b92804b0fa434f8367062600543bb9397001e103403396dd27161a846c794f71719007e00f8113012e009405280871659009600a8097003e044c05c88c3014a09140124097814a025c00f8375022602e431d88c2812f038459780e1023a02645a48097161102660708113017223243ca80990db61a94599409981c204a45998097821a044c05c88c31036476c13280e123c20474415888d11820edc38e80972892048404c4129823a007c08980e10172230c450888d08362c345848f6d2d665794a0a4121855200040a08e331a5e042c0b6411d80c6007a086c01f022600540708aef26a22bac154800115ca043402dc05b1719043608980b911921e5446188a1076e106c9ff96b3021a5052070c01f022602e446188a11056223405282450242038400a8087171a047492786a50d4e1a8c131825d124a2e7c154800116e249e4ada82c70fe611046cc815d09ba0e2c0e083e481c3044c05c80e11185048608980b911860914090801f002a044c05c88c90f2a1b7436d80f71186091405288a1111a106c0438b8d023a5704ace40cd87ea10840f483e0818f0d1c1f940978be63164aa0401f814a00541f681130172))) (q (q (ReplayFast.packedGroup 6 0x49d415c82c11fa23c940008273201d004e00280ff02f6004c499866b2a9e54a47c48f630302179481e4013800e05ec0fd8234801f0014009800f001619ac002801517262f9c2a3866319f2196c680801727462ccc003869f04ea10441b7400b800e001400780e70026005433186670cd6196c02b800b17c62f7c06b8ba48017001c002800f0026005433186670cd6196c02b80e714d6001c002800b0cce198c073800f00260054335865b00ae07840ed944f186d002e0038005001e004c00a86630cce19ac32d805701ce0184b8990dd0016078407e406187fa005c96186a901523aac46c88db21c201a440d888f21ba0e1494181350bde054a02bc00701ce2d5c5c78b8b1712005c96185ef2de5004e0028007002a003c07380a52a62004c5c989bd0e4e083c0038005002a2e4c073865b0cce046c5c786a928a22d9a009c007000a00540529531028e003c2a380e700b6196c333866b0026085467e8cf512623d84050800311721eec5974013800a004c08089fc8027001c10781331e86375caa686d309423d8c14e82c100ad003e0038005014a16ec0098cd501ce019c5eb800f19a200545c1865b1856035c666400f800e00140528cd50b76003c07380610b2e27dc40e812280cf001c0028cd501ce0054a988b8313ee04ccb8c8c2a80c719ac002405b8cc60012003c0a5000a1db400340579d76008c7b0404f8cb6001201bc66700090096770902b004a40ca014cf89207a061c0c28edf1bbe3eea003c663009e162c335865b002a001c0a380291ebe3d8c015801f1ec20e9c75d4029802a051c003865b0cd6013c2c594671ec23d8c0118ebb05820534432843b0101001e00a8007045200dc3338015000e08a401b805700523c2c02d84030155016e00a8007045200dc32d96b700b624c478586810e4a1da446c88db111a223c90c866324b617bc758802b2505001e00a80050cb6013c2c5876d2d6e3c2c02b80290156018c20189bd000e59c403988db104a5c1c5c14063800a1db402b87791d46005432d866301e1015e00a876d11d2013c2c5865b0cce021c037868100ad016e00a812d0cd6018c01b40578d9639ca028cf25201e0bb47e8404d9f1205f47dd403988f200e2024c47b007100ae2538038804f12b401c4025895600e2011c4af007100862588038803f12d401c401d896e00e200dc4a90071006625c8038802f11f401c40138b820082007c74f0041002eb6b801a800f00540074005814a014400e874f0026045c00f8017000a001c07380190016006c09f83f7004600ac02d402380a20064005801d0026029400d874f022e039c011838115c2576c35082c52959006600d801d003e005c35280a500a21d3c00981170046039c1fb8019025e237c3b487270b82009200fc0a500a21d3c0098117004600740e480e70016196400d80bb00b5004e0118015014a0144002800700ce13ac2e18013002e1a5c07583ed0cd20de41ba865906ee5394650800b006e01b2009c0130016019c00280070046007402880a50032006c09f801f010e024c073401380ce00140038023003a17c435280130092006a011c0150045001633080170ca60294028869b0c221b5c02d807502f61994013828700161b2c2fa80570b8209d402686311132223c45088b1195e491436e82c509ae0d1428184ff0c463f7c03d8ef322265d94002407b807a546c173823d2c71015e02880a50b82015a013c6a10fda009a03ac6650dae02940288015028e00dc03a861d0e6e009c36585c10b3e4cec7bb407585fa009c0ca406d84c250a49c14007800e33da033c0071661016e0038cfe80af001c1814051800e4eca01bc0072b99009e0038bc8804b001c6694023800e2e4200fc00717c900760038d0c8037001c61c4019800e2ae200bc0071a11004e003898680173414003c00b0026005c34e866504fe009c003810500b63542003c0170cca00e400c85850cc2194c02880e7000e3abc61b8c3b26a230ca003c019002e1984329801300a2005478586810266001c54040198016005c00287510cc2194c34e801300a2006c97085b5140e27fc50080e70176274200bc01d002e005400c8bdd003e02e200ec0a500160fa400b93af0d3e03a2009c00b003a01ec009800b003a09fc08888c91122230c41580050eb619843298039002a1cfc3bd80251a02008c2ff8b9b0b6a008427982c50169008e6858d070046471c2e08cd4804b039c005801d000a1d6c13f86610ca61a7438e802508261e4c35081f5068a390c5cd84f9062d0096005801d0cc21cfc002877b01ce0fdc009800b003a09fc08888c9112219843298039187a170461985b518562eb461a401d802e33e400e8bc31d650076045800a8027002c04580170cca19a403f801719ea31a467c8bc301722304834801719f21c740288e9d002630c2005c0a500ce1984028801d131e2ccc6858c3b0702002c05c88c311922334403881b105622843ca884123c2194c68096a71a0e021c02b80cd1ef6031ca0586df0d421aac07a955502ae0b143d492d31c6d002e00e805100ce002c2a68be6803b019c38e8051003a039c01b80870016096c8848024806f019c32980670cc200da00ec0670cc200740338653006f07d4a4c401d8e9a019caa38661003a01b412d80372c661f5434885ff03aa01f406a865300ea00e487688c110f6) (ReplayFast.packedGroup 6 0x1a415f801703460674041800500b600bc01380a5007e088425090271f0e3d847e792f30212011c11d8029071e3c7c21e902f02a2142c4318de109b90016002801680330064770801f004640ac63e9032803300bc00c80271db231f476d4017802e00fc0524029806612740154017802e00a40188fac8053013c03184a1009a00ac02282ad00b600540148e17020603fc161810f00be562a01ed01f004e408a016c031007a421a015c051005a010c0154053809a0292015c053209a414c015904680a7014c825801b2089014e01780272085014602d95e68077003c5594007800e43f2002c03b000901361a680048097001caa64049ae0a0012022c0071bad010e0038944808355c4002403f9266001201ed1c1000900e6003909c806b164c00240318ee20012016c007082100a6003822c802f001c1184013801e2ada008c00f156100360078a70801300143358005001200ec0064009802e0afc00280130022005c00680090b2239b400a87490cb6198c250807100f2571c9d54013857a005a008c0070a12403c008898d20410046016802900020c740348009001a004c018815702aa1e740088f890342066c0cf8edf1ec635147dd4031801200340f981ed1f12067c7dd402d801200340df80f303523eea014c2b3002f00143338005005240dc7e880170476003400485910cb6421c818802d0342069c0d482c11f123d8c7dd900f03d6011c08480f3063a3222016c005000e003400485910cb6421c0148fd1002e08ec14785971dbe0b0c01e802d1f76040ca2c402d9dbe40dc81884450a22004c07680770f3a456c421893509be40fc337852115b900a6002800d0012164445c90311fa2005c11d828f009e00a480782c3034206a47c48fbb03d603cc0bb903f0d964e3c45a866f20423dd48014029800a001c00680090b2222e4818801305823b7c03884f91e4a0a0c6d982e50f3a0eb48ad8935207d005e00082b9000a3f4400480131dbe01943a482b70cb6198c80781bf2a361e743cf88431a3e005c818807125e6579c8b08f250136016427c84fd006a40dc21e844f0a22137c014825910c219c2014c66f054a0b8c79e8670802f001400680090b2239b48bc88b9028a036481f9037054a09441e083211c323e240f990208013001432d903d002e002476f801d2052147463e4009800e005c15c8001057e3f4401683b70012128424f80dd131a00c40bc8e868013001400b8e91001a4c0c00487590112020c0148039207e07d434281250c92058c072402d800a005c00686670112020c0148039207e00fca33802d03e900fe0028029007240fc19592c90fee42a401f80dd01a608ec0348e91206e0034331930305a21d648148441009607d40c892ed020e192201fc00d00261284b1b854702ce079c0ad8f888073147c369402d801a3a440168f95093d00b60029651260500a60028e91001a034406d80df0942127498184550eb24bb436581f5207d005e81e800d2062008400d8edf20520b04807801705720afc27c80011fa240dc01480390d7a00b48108341067240fc80186710c5e582201cc005206240f40108edf001a198c15c82bf1fa2006c81484f9206e00a406d8445000208ec97982c1201e014c7368015076e00e47dd803f02f21ccc06295c708e500fe07980011f123a1c0f5834102ee40fa01cc001047601ac0ce81a31f123a1c7b181090682011c0ae903f0fe624d2014c007207a008476f800d00720edc014819d22023a1a014c00700720edc288903d00423b7c00d82c1201e000418e800d00263eec07980291f123a1c2a491a1082e07fc7d34029800e03cc288823b063a01ac00981990d9a3d8c810804702e200a40f6805d007e32243f38d61126a2224098826c8073001c81e80211dbe0b048078001063a003435e87f70f0e42a4016902100723eec07986c103ce105201cc013033a068c7c48f630a920562016c445063a00a40798fbb033a068c7c4816f1ec500a689787870a221b040b981ed1f1206747dd4017800a40f40108edf0cce0b048fa8f25201e0afc7e880510572000418e823b12b656949648935009240fc365866f1d260cec1a090032042139c1fd87fc801b001c00b8fbb0026047c0028017001a55c200bc007000a003481e82312a9a1dc4499874b0e621284818802100363b7c0169028801b02940068f630026005400b80050cc603ea00bc005014a24cc0068f630026005432c8055212240c2006c005002a39b40148749002e198c32d8e910a0213fc349800d281d005e00a8e6d206201ac014902900e249d46ef80172a520afc1608f2505723eec7c480e31fa201448078045000207ac18e895b00920452014cc9b2d7e00143a4861d0181004e0208fbb00c6010c0098a370052179401c4043800a010c49980a4808701047dd80131dbe498c7b1818d207a01047dd806302f617942cd404180c600540098edf02f6063c0c49715207a3d8c02180710ac2072c06e9361093500e6003801500263b7c0bd8231028e3eec0c48f62802700540098039009a3d8c0bd81468073001402b813b000a19ac002801502f6005c7b181fd1f4e042c93a956d1e4a0edc33380411e1624c432d82b9057e0e9cb5b80011fa240c401c816d2df9015e00a80131f7605ec81e818503163e247b18017823255ba009c00500260edc0bd866b23c6)) (q (ReplayFast.packedGroup 3 0x104052400180a60294002804b000a2c1c00a80030362000415c8007125e0032003c063005e0022001c03f000a0374031805b009e06740bc802d25e6001c0124001802a001458381b1057200040018f85203a0ee40064003807e00145838063009e000c00480430079005600a805b00c602f46ef804f005a043a003c221007e00e402492f3000e3b6c00e9026800f006c0108ed8800b005c0bd8063009e002400c80ff033a068c16082bf0572000400290111fa63e2c7b280f70476007c2508547007e3d4c0039022803f3e2c004804f006e08348198cb72dde1434811892f21664012002c04f00c6002400c82b90002) (ReplayFast.packedGroup 1 0x1b80a500b6013c01f8001006a000c00580110076004c4b196f48007003c55d40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43068 : (runProg 6 (evenMask 217) (s43068,get4 s43068 0) p43068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s43068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R (R Z7645 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u111 (R u71 Z746 71) 111),(R (R Z4864 u42 42) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1565,(R Z5498 u127 127),Z1565,Z1565⟩,⟨(R u121 Z2541 121),Z6360,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z179 84),Z3729,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z904 84),(R (R (R (R Z4969 u42 42) u78 78) u93 93) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨Z2758,Z6598,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R Z4100 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R Z5223 u93 93),Z1112,Z1112⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R Z5782 u42 42) u106 106) u127 127),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2955 121),Z6923,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,(R (R Z4578 u42 42) u106 106),Z550,Z550⟩,⟨(R u57 Z1242 57),(R Z5362 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2260,Z6028,Z2260,Z2260⟩,⟨Z3319,(R (R Z7217 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3570,(R (R (R Z7736 u28 28) u92 92) u104 104),(R u65 Z23 65)⟩,⟨Z791,Z4891,Z791,Z791⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5524 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),Z6418,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1816,(R (R Z5665 u42 42) u106 106),Z1816,Z1816⟩,⟨Z2825,Z6660,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4275 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z5257 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5826,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z3021 57),(R (R Z6992 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z581,(R Z4734 u78 78),Z581,Z581⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5416 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2293,Z6116,Z2293,Z2293⟩,⟨Z3353,Z7303,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R Z7765 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z4924 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5562 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),(R Z6476 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5023 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1846,Z5702,Z1846,Z1846⟩,⟨Z2854,(R (R Z6754 u28 28) u92 92),Z2854,Z2854⟩⟩,⟨⟨Z480,(R Z4408 u93 93),Z480,Z480⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5861 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7071,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z618,Z4800,Z618,Z618⟩,⟨Z1378,Z5437,Z1378,Z1378⟩,⟨(R u111 Z2428 111),Z6206,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3412,Z7457,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨Z882,(R Z4945 u78 78),Z882,Z882⟩,⟨Z1728,(R Z5597 u127 127),Z1728,Z1728⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6538 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3976 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1074 u93 93),(R (R Z5056 u78 78) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1895 u38 38),(R (R Z5766 u42 42) u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 Z2911 116),(R (R Z6844 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z522,Z4500,Z522,Z522⟩,⟨(R u84 Z1213 84),(R Z5326 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u126 Z3208 126),(R (R Z7130 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z665 46),Z4832,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5469 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2472,Z6272,Z2472,Z2472⟩,⟨Z3471,(R Z7557 u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7659,(R u1 Z9 1)⟩,⟨Z758,Z4869,Z758,Z758⟩,⟨Z1579,(R Z5507 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3763,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z909,(R (R Z4976 u78 78) u93 93),Z909,Z909⟩,⟨Z1791,(R Z5642 u127 127),Z1791,Z1791⟩,⟨Z2769,(R Z6610 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1119,(R Z5231 u93 93),Z1119,Z1119⟩,⟨Z1977,(R (R Z5786 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R (R Z6936 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z557,(R (R Z4582 u42 42) u106 106),Z557,Z557⟩,⟨(R u57 Z1250 57),(R (R Z5376 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2273,Z6048,Z2273,Z2273⟩,⟨Z3323,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R (R Z7743 u28 28) u92 92) u104 104),(R u65 Z28 65)⟩,⟨Z803,Z4895,Z803,Z803⟩,⟨Z1635,(R (R Z5531 u93 93) u127 127),Z1635,Z1635⟩,⟨Z2625,Z6428,Z2625,Z2625⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z952 84),(R (R Z5001 u78 78) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1820,(R (R Z5669 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2830,(R Z6688 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z431 65),(R Z4313 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R (R Z5271 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),Z5832,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3031 57),(R (R Z7000 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z590,(R Z4745 u78 78),Z590,Z590⟩,⟨Z1322,(R Z5424 u93 93),Z1322,Z1322⟩,⟨(R u46 Z2302 46),Z6142,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3372,(R (R Z7358 u28 28) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7775,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R Z4929 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R (R Z6496 u28 28) u92 92),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z3862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,(R Z5038 u78 78),Z1038,Z1038⟩,⟨Z1853,(R (R Z5754 u42 42) u106 106),Z1853,Z1853⟩,⟨Z2864,(R (R Z6783 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨(R Z490 u106 106),Z4423,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1196,(R Z5309 u127 127),Z1196,Z1196⟩,⟨Z2198,Z5866,Z2198,Z2198⟩,⟨(R u116 Z3105 116),Z7075,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z638,Z4809,Z638,Z638⟩,⟨Z1385,(R Z5442 u127 127),Z1385,Z1385⟩,⟨(R u111 Z2434 111),Z6218,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3422,Z7513,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z886 u20 20),(R (R Z4951 u78 78) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1739 102),(R (R Z5611 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6548 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4012 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5198 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u102 Z1900 102),(R (R Z5770 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2939 57),(R Z6851 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z529,(R Z4511 u127 127),Z529,Z529⟩,⟨(R u84 Z1220 84),(R Z5331 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u111 Z2232 111),Z5988,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7138,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4837 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),Z5475,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,Z6304,Z2499,Z2499⟩,⟨Z3489,(R (R Z7588 u28 28) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R (R Z7693 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z771,(R Z4875 u127 127),Z771,Z771⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5513 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,(R Z6382 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z189,Z3780,Z189,Z189⟩,⟨Z932,(R (R (R Z4981 u42 42) u78 78) u106 106),Z932,Z932⟩,⟨Z1796,(R Z5646 u127 127),Z1796,Z1796⟩,⟨(R u126 Z2803 126),Z6628,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1125,(R (R Z5237 u42 42) u106 106),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z5809,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6950,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1271 121),(R (R Z5380 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2278,Z6060,Z2278,Z2278⟩,⟨Z3328,Z7274,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R Z807 u78 78),Z4899,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1653 u92 92),(R (R (R Z5545 u42 42) u93 93) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2634 u52 52),Z6448,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3828,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z999 84),(R (R (R Z5015 u42 42) u78 78) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1827,Z5675,Z1827,Z1827⟩,⟨Z2834,Z6716,Z2834,Z2834⟩⟩,⟨⟨Z446,(R (R Z4331 u42 42) u106 106),Z446,Z446⟩,⟨(R u71 Z1161 71),(R (R Z5275 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5837 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7027 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4750 u78 78) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1338 u92 92),(R Z5428 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u111 Z2334 111),Z6180,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3378,(R (R Z7413 u28 28) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z7783,(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z4934 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),Z6512,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1047,(R Z5042 u78 78),Z1047,Z1047⟩,⟨(R u116 Z1860 116),(R (R Z5758 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2875 u127 127),(R (R Z6819 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z503,(R (R Z4432 u42 42) u106 106),Z503,Z503⟩,⟨(R Z1203 u20 20),(R Z5313 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2215 u47 47),(R Z5872 u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 Z3195 126),Z7098,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1389 u92 92),Z5450,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2449 111),Z6240,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3428,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),(R (R (R Z4956 u42 42) u78 78) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1757 102),(R (R Z5615 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2735,(R (R Z6566 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5208 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1909,(R (R Z5774 u42 42) u106 106),Z1909,Z1909⟩,⟨(R u57 Z2947 57),Z6865,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,(R (R Z4556 u42 42) u106 106),Z540,Z540⟩,⟨Z1224,(R (R Z5339 u93 93) u127 127),Z1224,Z1224⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z7154,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4845,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5483,Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6320,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z7714,(R u65 Z19 65)⟩,⟨Z779,Z4886,Z779,Z779⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5518 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6408,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z941 u20 20),(R Z4986 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1808,(R Z5651 u127 127),Z1808,Z1808⟩,⟨(R u126 Z2813 126),Z6638,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4260 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5246 u127 127),Z1129,Z1129⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5818,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6978,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z574,Z4666,Z574,Z574⟩,⟨Z1288,Z5390,Z1288,Z1288⟩,⟨(R Z2289 u106 106),Z6076,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3339,(R (R Z7297 u28 28) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R Z7755 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z811,(R Z4903 u127 127),Z811,Z811⟩,⟨(R Z1657 u92 92),(R (R (R Z5549 u42 42) u93 93) u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u116 Z2640 116),Z6460,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,Z5694,Z1836,Z1836⟩,⟨Z2839,Z6733,Z2839,Z2839⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4381 u42 42) u93 93) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2105 u42 42),(R Z5851 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z3059 121),Z7059,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z602,Z4782,Z602,Z602⟩,⟨Z1358,(R (R Z5433 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6194 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,(R (R Z7446 u28 28) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,Z7799,(R u65 Z68 65)⟩,⟨Z859,(R Z4939 u78 78),Z859,Z859⟩,⟨(R u65 Z1704 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6520,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3882,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R Z5048 u78 78),Z1062,Z1062⟩,⟨Z1885,(R (R Z5762 u42 42) u106 106),Z1885,Z1885⟩,⟨Z2888,(R (R Z6840 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z517,Z4490,Z517,Z517⟩,⟨(R Z1207 u20 20),Z5318,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u111 Z2220 111),Z5968,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3201 126),Z7119,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,(R Z4824 u93 93),Z657,Z657⟩,⟨Z1393,(R (R Z5465 u42 42) u106 106),Z1393,Z1393⟩,⟨(R (R u111 Z2453 111) u127 127),(R (R Z6254 u28 28) u92 92),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3445,Z7538,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z163,Z3706,Z163,Z163⟩,⟨Z899,(R Z4964 u78 78),Z899,Z899⟩,⟨Z1768,Z5622,Z1768,Z1768⟩,⟨(R (R Z2744 u54 54) u61 61),Z6580,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4082 u42 42) u78 78) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1104,Z5215,Z1104,Z1104⟩,⟨(R u102 Z1957 102),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2951 121),Z6892,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z545,(R (R Z4566 u42 42) u106 106),Z545,Z545⟩,⟨Z1228,Z5347,Z1228,Z1228⟩,⟨Z2250,Z6008,Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z7175,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4860 u42 42) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,(R Z5487 u127 127),Z1558,Z1558⟩,⟨(R u57 Z2522 57),Z6348,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,Z7604,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R (R (R Z7647 u28 28) u92 92) u104 104),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z4865 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,Z5500,Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R (R Z6362 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u84 Z181 84),Z3742,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z905 84),(R (R Z4971 u78 78) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z5634,Z1788,Z1788⟩,⟨Z2761,Z6600,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R Z4104 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1114,Z1114⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5783 u42 42) u106 106),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z2956 121),Z6924,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R (R Z4579 u42 42) u106 106),Z551,Z551⟩,⟨(R u57 Z1244 57),(R (R Z5373 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,Z6034,Z2261,Z2261⟩,⟨Z3320,(R (R Z7248 u28 28) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7737 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z794,Z4892,Z794,Z794⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5527 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2602 116),Z6420,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨(R u84 Z947 84),(R Z4995 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1817,(R (R Z5666 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4276 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R (R Z5268 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,Z5828,Z2036,Z2036⟩,⟨(R u57 Z3022 57),(R (R Z6994 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z583,(R Z4736 u78 78),Z583,Z583⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5419 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u106 106),Z6120,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3355,(R (R Z7322 u28 28) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7769,(R u1 Z41 1)⟩,⟨(R u1 Z825 1),(R Z4925 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),(R Z5563 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2647 116),Z6480,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5031 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u116 Z1847 116),(R Z5704 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2855,Z6760,Z2855,Z2855⟩⟩,⟨⟨(R Z487 u78 78),(R Z4412 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1177,(R Z5306 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z5863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7072 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4803 u42 42) u106 106),Z620,Z620⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨(R u111 Z2429 111),Z6208,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3413,(R (R Z7491 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z883,(R Z4947 u78 78),Z883,Z883⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5608 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6542 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,⟨(R Z1075 u93 93),Z5193,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1897,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1897,Z1897⟩,⟨(R u116 Z2917 116),(R (R Z6847 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z523,Z4502,Z523,Z523⟩,⟨(R u84 Z1215 84),(R Z5327 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u111 Z2226 111),Z5980,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u46 Z667 46),Z4834,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5470 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2486 111),(R Z6276 u104 104),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3472,(R Z7560 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R (R Z7688 u28 28) u92 92),(R u1 Z10 1)⟩,⟨Z764,Z4870,Z764,Z764⟩,⟨Z1584,(R Z5508 u127 127),Z1584,Z1584⟩,⟨(R u121 Z2550 121),Z6374,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z185,Z3775,Z185,Z185⟩,⟨Z910,(R (R Z4977 u78 78) u93 93),Z910,Z910⟩,⟨Z1792,Z5643,Z1792,Z1792⟩,⟨Z2770,(R Z6612 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z392 1),Z4208,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,(R Z5232 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6937,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z559,(R (R Z4583 u42 42) u106 106),Z559,Z559⟩,⟨(R u57 Z1254 57),(R (R Z5377 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2274,Z6050,Z2274,Z2274⟩,⟨Z3325,(R (R Z7253 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7744 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z804,Z4896,Z804,Z804⟩,⟨Z1640,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1640,Z1640⟩,⟨Z2626,(R Z6432 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z270 u38 38),Z3824,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z961,(R (R (R Z5012 u42 42) u78 78) u106 106),Z961,Z961⟩,⟨Z1822,(R (R Z5670 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2831,Z6700,Z2831,Z2831⟩⟩,⟨⟨Z436,(R Z4314 u93 93),Z436,Z436⟩,⟨(R u7 Z1148 7),(R (R Z5272 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u38 38),Z5833,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3032 57),Z7005,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4746 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1331,(R Z5425 u93 93),Z1331,Z1331⟩,⟨(R u46 Z2304 46),Z6154,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3373,(R (R Z7361 u28 28) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z7777 u104 104),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z4930 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5577 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6498,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,(R Z5039 u78 78),Z1041,Z1041⟩,⟨(R u116 Z1854 116),(R (R Z5755 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2872 u127 127),(R (R Z6796 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4429 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨Z2204,(R Z5868 u127 127),Z2204,Z2204⟩,⟨(R Z3120 u92 92),Z7078,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4811,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1386,(R (R Z5444 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u111 Z2438 111),Z6220,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z4952 u78 78) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1744 102),(R (R Z5612 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4022,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z5203,Z1082,Z1082⟩,⟨(R u102 Z1902 102),(R (R Z5771 u42 42) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2941 57),Z6852,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z531,(R (R Z4553 u42 42) u106 106),Z531,Z531⟩,⟨(R u84 Z1221 84),(R Z5332 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u111 Z2233 111),(R (R Z5990 u28 28) u92 92),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7140 u104 104),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4839 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z5476,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z6310 u28 28) u92 92),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3491,(R (R Z7589 u28 28) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R (R Z7696 u28 28) u92 92),(R u1 Z16 1)⟩,⟨Z774,(R Z4882 u127 127),Z774,Z774⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5515 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2570,Z6386,Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z4982 u78 78),Z935,Z935⟩,⟨Z1799,Z5647,Z1799,Z1799⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6632,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4244,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1126,Z5242,Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z5810 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6955,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4587 u42 42) u106 106) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1276 121),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R (R Z6062 u28 28) u92 92),Z2285,Z2285⟩,⟨Z3333,(R Z7283 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,(R (R Z7750 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R Z808 u78 78),(R Z4900 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1654 u92 92),(R (R (R Z5546 u42 42) u93 93) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2635 u52 52),Z6452,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z294 u78 78),Z3829,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5016 u42 42) u78 78) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1829,Z5683,Z1829,Z1829⟩,⟨Z2836,(R (R Z6721 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨Z452,(R (R Z4332 u42 42) u106 106),Z452,Z452⟩,⟨(R u71 Z1163 71),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R (R Z7043 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4774 u42 42) u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1339,(R Z5429 u93 93),Z1339,Z1339⟩,⟨(R u111 Z2336 111),Z6184,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3380,(R Z7418 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7787 u104 104),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R (R Z4936 u78 78) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R Z5581 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6514 u104 104),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1049,(R Z5044 u78 78),Z1049,Z1049⟩,⟨(R u116 Z1864 116),(R (R Z5759 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2876 u127 127),(R (R Z6829 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z512,Z4441,Z512,Z512⟩,⟨(R Z1204 u20 20),Z5314,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u111 Z2216 111),Z5954,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u126 Z3197 126),Z7103,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z653,(R Z4817 u93 93),Z653,Z653⟩,⟨(R Z1390 u92 92),Z5452,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R u111 Z2450 111) u127 127),Z6244,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3437,(R (R Z7527 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3697,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),(R Z4958 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u106 106),(R (R (R Z5616 u42 42) u106 106) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2738,(R (R Z6568 u28 28) u92 92),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),(R Z4056 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5209,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1911,(R (R Z5775 u42 42) u106 106),Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6868,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z541,(R (R Z4560 u42 42) u106 106),Z541,Z541⟩,⟨(R u84 Z1225 84),Z5340,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨(R u126 Z3303 126),Z7159,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4847,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,Z5484,Z1555,Z1555⟩,⟨(R u57 Z2515 57),Z6324,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R (R Z7593 u28 28) u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7723 u104 104),(R u65 Z20 65)⟩,⟨Z780,(R Z4888 u127 127),Z780,Z780⟩,⟨Z1606,(R Z5519 u93 93),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6410 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R Z4987 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1813,(R Z5652 u127 127),Z1813,Z1813⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6640,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4264,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R (R Z5248 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5819,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R (R Z6982 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z576,(R Z4670 u127 127),Z576,Z576⟩,⟨Z1296,Z5395,Z1296,Z1296⟩,⟨(R Z2290 u106 106),(R Z6084 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3341,Z7298,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R (R Z7758 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z4921 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u92 92),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u116 Z2642 116),Z6464,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3837,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1839 u52 52),Z5698,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2848,(R (R Z6738 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4383 u42 42) u93 93) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u71 Z1171 71),(R Z5302 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z5855,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7060,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z606,(R Z4785 u93 93),Z606,Z606⟩,⟨(R Z1363 u28 28),Z5434,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6196 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3386,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7808 u104 104),(R u65 Z69 65)⟩,⟨Z864,(R Z4940 u78 78),Z864,Z864⟩,⟨Z1706,(R (R Z5586 u93 93) u127 127),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6532,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u93 93),(R Z5052 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1888,(R (R Z5763 u42 42) u106 106),Z1888,Z1888⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6841 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4492,Z518,Z518⟩,⟨(R u84 Z1209 84),Z5319,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u111 Z2221 111),Z5972,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u126 Z3203 126),Z7124,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4825 u93 93) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1461,(R (R Z5466 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2454,(R (R Z6256 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3446,(R Z7547 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),(R (R Z4965 u78 78) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,Z5627,Z1771,Z1771⟩,⟨Z2746,(R Z6582 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4083 u42 42) u78 78) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z5218,Z1105,Z1105⟩,⟨(R u102 Z1960 102),(R (R Z5779 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z546,(R (R Z4570 u42 42) u106 106),Z546,Z546⟩,⟨Z1232,(R Z5351 u127 127),Z1232,Z1232⟩,⟨Z2251,(R Z6010 u104 104),Z2251,Z2251⟩,⟨(R Z3315 u127 127),Z7181,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4861 u42 42) u106 106),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1559,Z5490,Z1559,Z1559⟩,⟨(R u57 Z2524 57),Z6350,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3506,(R (R Z7633 u28 28) u92 92),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R (R Z7648 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R (R Z4866 u42 42) u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1568,(R Z5502 u127 127),Z1568,Z1568⟩,⟨(R u121 Z2544 121),(R (R Z6364 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z182,Z3749,Z182,Z182⟩,⟨(R u84 Z906 84),(R (R Z4972 u78 78) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1789,(R Z5637 u127 127),Z1789,Z1789⟩,⟨Z2766,Z6602,Z2766,Z2766⟩⟩,⟨⟨(R Z386 u104 104),(R Z4112 u78 78),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1116,(R Z5227 u93 93),Z1116,Z1116⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5784 u42 42) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,(R (R Z4580 u42 42) u106 106),Z553,Z553⟩,⟨(R u57 Z1245 57),(R (R Z5374 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2262,Z6040,Z2262,Z2262⟩,⟨Z3321,(R (R Z7249 u28 28) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7740 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z801,(R Z4893 u127 127),Z801,Z801⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5529 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩⟩,⟨⟨Z259,Z3806,Z259,Z259⟩,⟨(R u84 Z948 84),(R Z4997 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,(R (R Z5667 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2827,(R Z6674 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),(R Z4309 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R (R Z5269 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z5829,Z2047,Z2047⟩,⟨(R u57 Z3029 57),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z585,(R Z4739 u78 78),Z585,Z585⟩,⟨Z1319,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1319,Z1319⟩,⟨Z2295,(R (R Z6130 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3357,(R (R Z7355 u28 28) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7771 u104 104),(R u1 Z42 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1672 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),Z6492,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,(R Z5036 u78 78),Z1023,Z1023⟩,⟨Z1848,(R Z5706 u127 127),Z1848,Z1848⟩,⟨Z2858,Z6764,Z2858,Z2858⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4416 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1182,Z5307,Z1182,Z1182⟩,⟨(R Z2131 u106 106),Z5864,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7073,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4804,Z621,Z621⟩,⟨Z1381,Z5439,Z1381,Z1381⟩,⟨(R u111 Z2431 111),Z6212,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3415,(R (R Z7502 u28 28) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,(R Z4949 u78 78),Z884,Z884⟩,⟨(R Z1735 u38 38),(R (R Z5609 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6544 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4010 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5194 u93 93),Z1076,Z1076⟩,⟨(R u102 Z1898 102),(R (R Z5768 u42 42) u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u116 Z2922 116),Z6848,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z525,(R Z4509 u127 127),Z525,Z525⟩,⟨Z1217,(R Z5328 u93 93),Z1217,Z1217⟩,⟨(R u111 Z2228 111),Z5984,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3229,(R (R Z7133 u28 28) u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u46 Z670 46),Z4835,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5471 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2487 111),Z6292,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3475,(R (R Z7568 u28 28) u92 92),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,(R (R Z7690 u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z768,Z4872,Z768,Z768⟩,⟨Z1585,(R Z5509 u93 93),Z1585,Z1585⟩,⟨(R u121 Z2551 121),Z6376,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3776,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z915,(R (R (R Z4978 u78 78) u93 93) u127 127),Z915,Z915⟩,⟨Z1793,Z5644,Z1793,Z1793⟩,⟨Z2771,Z6614,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4216 u42 42) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1123,(R (R Z5234 u93 93) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1984 7),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,(R (R Z4584 u42 42) u106 106),Z561,Z561⟩,⟨(R u121 Z1265 121),(R (R Z5378 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2275,Z6052,Z2275,Z2275⟩,⟨Z3326,(R (R Z7256 u28 28) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R (R Z7747 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z805 u78 78),(R Z4897 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1646,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1646,Z1646⟩,⟨Z2631,Z6436,Z2631,Z2631⟩⟩,⟨⟨(R u102 Z286 102),Z3826,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z969,(R (R (R Z5013 u42 42) u78 78) u106 106),Z969,Z969⟩,⟨Z1823,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1823,Z1823⟩,⟨Z2832,Z6713,Z2832,Z2832⟩⟩,⟨⟨Z440,(R Z4316 u93 93),Z440,Z440⟩,⟨(R u7 Z1149 7),(R (R Z5273 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u38 38),(R Z5834 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3033 57),Z7008,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z594,(R Z4747 u78 78),Z594,Z594⟩,⟨(R Z1336 u92 92),(R Z5426 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2313,Z6172,Z2313,Z2313⟩,⟨Z3375,Z7366,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7778,(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z4932 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z5578 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,(R Z5040 u78 78),Z1044,Z1044⟩,⟨(R u116 Z1858 116),(R (R Z5756 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2873 u127 127),Z6802,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4430 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1198,(R Z5311 u127 127),Z1198,Z1198⟩,⟨(R Z2210 u47 47),Z5869,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7085 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4812 u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1387,Z5446,Z1387,Z1387⟩,⟨(R u111 Z2440 111),Z6232,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3425,(R (R Z7522 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z888 u20 20),(R Z4953 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1750 102),(R (R Z5613 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2713 116),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4028,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z5205,Z1088,Z1088⟩,⟨(R u102 Z1903 102),(R (R Z5772 u42 42) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2945 57),Z6855,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,(R (R Z4554 u42 42) u106 106),Z535,Z535⟩,⟨Z1222,(R Z5335 u93 93),Z1222,Z1222⟩,⟨(R u111 Z2234 111),(R (R Z5992 u28 28) u92 92),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7141,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4840,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5479,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2507,(R (R Z6312 u28 28) u92 92),Z2507,Z2507⟩,⟨Z3495,(R (R Z7590 u28 28) u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,Z7701,(R u1 Z17 1)⟩,⟨Z775,Z4883,Z775,Z775⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5516 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6400,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),(R Z4984 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1802,Z5648,Z1802,Z1802⟩,⟨(R u126 Z2807 126),(R Z6634 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4248,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1127,Z5243,Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z5815 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6961 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4588 u42 42) u106 106) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1277 121),Z5384,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2286,(R (R Z6064 u28 28) u92 92),Z2286,Z2286⟩,⟨Z3335,Z7294,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,(R (R Z7753 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z809,Z4901,Z809,Z809⟩,⟨(R Z1655 u92 92),(R (R (R Z5547 u42 42) u93 93) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2637 u52 52),(R (R Z6454 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3830,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5017 u42 42) u78 78) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1831,Z5685,Z1831,Z1831⟩,⟨Z2837,Z6727,Z2837,Z2837⟩⟩,⟨⟨Z457,Z4342,Z457,Z457⟩,⟨(R u71 Z1165 71),(R Z5284 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z5844,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z7049,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4775,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1340 u92 92),(R (R Z5430 u93 93) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3382,(R Z7439 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7790 u104 104),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z4937 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5582 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2697 116),(R Z6516 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1050,(R (R Z5046 u78 78) u127 127),Z1050,Z1050⟩,⟨(R Z1866 u104 104),(R (R (R Z5760 u42 42) u106 106) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2877 u127 127),Z6835,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z514,Z4442,Z514,Z514⟩,⟨(R Z1205 u20 20),Z5315,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2217,Z5956,Z2217,Z2217⟩,⟨(R u126 Z3199 126),(R (R Z7108 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z654,(R Z4820 u93 93),Z654,Z654⟩,⟨(R Z1391 u92 92),(R Z5453 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R u111 Z2451 111) u127 127),Z6248,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3441,(R (R Z7530 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3699,Z141,Z141⟩,⟨(R u84 Z894 84),(R Z4959 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z6572,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4060 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5210,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1914,(R (R Z5776 u42 42) u106 106),Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z6874 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z543,(R (R Z4562 u42 42) u106 106),Z543,Z543⟩,⟨(R u84 Z1226 84),(R (R Z5342 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨(R u126 Z3304 126),(R Z7163 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4848 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,Z5485,Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R (R Z7596 u28 28) u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R Z7733 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z783,Z4889,Z783,Z783⟩,⟨Z1614,(R (R Z5520 u93 93) u127 127),Z1614,Z1614⟩,⟨(R u116 Z2589 116),(R (R Z6412 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R Z4988 u78 78),Z943,Z943⟩,⟨Z1814,(R (R Z5663 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z6652,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4265,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),Z5253,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5820,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3019 57),Z6983,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z577,Z4712,Z577,Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5396 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2291 u106 106),Z6086,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3351,Z7299,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R (R Z7759 u28 28) u92 92) u104 104),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z4922 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5559 u93 93),Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z6468,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3840,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5021 u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1842 u52 52),Z5699,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2850,Z6739,Z2850,Z2850⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4384 u42 42) u93 93) u106 106),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u71 Z1172 71),Z5303,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z5859 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),Z7061,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z609,(R (R Z4789 u42 42) u106 106),Z609,Z609⟩,⟨(R Z1364 u28 28),Z5435,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6200,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3388,(R (R Z7449 u28 28) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,Z7822,(R u65 Z70 65)⟩,⟨Z871,(R (R (R Z4942 u42 42) u78 78) u106 106),Z871,Z871⟩,⟨Z1712,(R (R Z5588 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6534 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3884,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,(R (R Z5053 u78 78) u127 127),Z1072,Z1072⟩,⟨(R Z1893 u38 38),(R (R Z5764 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6842 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4494,Z519,Z519⟩,⟨Z1210,Z5321,Z1210,Z1210⟩,⟨(R u111 Z2222 111),Z5974,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 Z3204 126),(R (R Z7128 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u46 Z661 46),Z4826,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1464,(R (R Z5467 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u46 Z2467 46),Z6260,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3469,Z7548,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3719,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z4966 u78 78) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,Z5629,Z1773,Z1773⟩,⟨Z2751,(R Z6584 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4084 u42 42) u78 78) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R Z5221 u127 127),Z1108,Z1108⟩,⟨(R u102 Z1969 102),(R (R Z5780 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2953 121),(R (R Z6907 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,(R (R Z4571 u42 42) u106 106),Z547,Z547⟩,⟨Z1235,(R (R Z5353 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2252,(R Z6012 u104 104),Z2252,Z2252⟩,⟨Z3317,Z7189,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4862 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,Z5491,Z1560,Z1560⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z7634,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R (R Z7651 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1574,(R Z5505 u127 127),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6368,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z183 84),Z3756,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z908,(R (R Z4973 u78 78) u93 93),Z908,Z908⟩,⟨Z1790,Z5640,Z1790,Z1790⟩,⟨Z2767,Z6604,Z2767,Z2767⟩⟩,⟨⟨Z387,(R Z4116 u78 78),Z387,Z387⟩,⟨Z1118,(R Z5228 u93 93),Z1118,Z1118⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z5785 u42 42) u106 106) u127 127),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z2958 121),Z6935,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,(R (R Z4581 u42 42) u106 106),Z555,Z555⟩,⟨(R u57 Z1248 57),(R (R Z5375 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u42 42),Z6044,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3322,(R (R Z7250 u28 28) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R (R Z7741 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z802,Z4894,Z802,Z802⟩,⟨Z1634,(R Z5530 u93 93),Z1634,Z1634⟩,⟨Z2613,Z6424,Z2613,Z2613⟩⟩,⟨⟨Z268,Z3809,Z268,Z268⟩,⟨(R u84 Z950 84),(R Z4998 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,(R (R Z5668 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2828,(R Z6676 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z430 65),(R Z4312 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R (R Z5270 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5831 u127 127),Z2048,Z2048⟩,⟨(R u57 Z3030 57),(R (R Z6997 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z587,(R (R (R Z4741 u42 42) u78 78) u106 106),Z587,Z587⟩,⟨Z1320,(R Z5423 u93 93),Z1320,Z1320⟩,⟨(R u46 Z2300 46),(R (R Z6132 u28 28) u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3359,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7772,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z4928 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),(R Z5573 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,(R (R Z6494 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,(R Z5037 u78 78),Z1032,Z1032⟩,⟨(R u116 Z1852 116),(R (R Z5753 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2863,(R (R Z6769 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4421,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1191,Z5308,Z1191,Z1191⟩,⟨Z2189,(R Z5865 u127 127),Z2189,Z2189⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7074,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4807,Z625,Z625⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨(R u111 Z2432 111),(R Z6216 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3417,Z7508,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z885 u20 20),(R Z4950 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5610 u42 42) u106 106),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6546 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4011 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5196,Z1077,Z1077⟩,⟨(R u102 Z1899 102),(R (R Z5769 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2928 u104 104),Z6849,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z526,(R Z4510 u127 127),Z526,Z526⟩,⟨(R u84 Z1219 84),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7136 u28 28) u92 92),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4836,Z705,Z705⟩,⟨(R u126 Z1539 126),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2490 111),Z6300,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3488,(R (R Z7578 u28 28) u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R (R (R Z7692 u28 28) u92 92) u104 104),(R u1 Z14 1)⟩,⟨Z770,Z4873,Z770,Z770⟩,⟨(R Z1600 u93 93),(R (R (R Z5511 u42 42) u93 93) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2556,Z6380,Z2556,Z2556⟩⟩,⟨⟨(R u84 Z187 84),Z3778,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z917,(R Z4979 u78 78),Z917,Z917⟩,⟨Z1794,Z5645,Z1794,Z1794⟩,⟨(R u126 Z2800 126),Z6616,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4236,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1124,Z5235,Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R Z5806 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6939,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,(R (R (R Z4585 u42 42) u106 106) u127 127),Z564,Z564⟩,⟨(R u121 Z1270 121),(R (R Z5379 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2277,Z6056,Z2277,Z2277⟩,⟨Z3327,Z7268,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R (R Z7748 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R Z806 u78 78),Z4898,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1652,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1652,Z1652⟩,⟨Z2632,Z6446,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z289 102),Z3827,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z997 84),(R (R (R Z5014 u42 42) u78 78) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,Z5673,Z1825,Z1825⟩,⟨Z2833,Z6715,Z2833,Z2833⟩⟩,⟨⟨Z443,Z4322,Z443,Z443⟩,⟨(R u71 Z1158 71),(R (R Z5274 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,(R Z5836 u127 127),Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z7018,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4748 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1337 u92 92),(R Z5427 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u111 Z2332 111),Z6176,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3376,Z7369,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z7781,(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4933 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5579 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),Z6508,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3866,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R (R Z5041 u78 78) u127 127),Z1046,Z1046⟩,⟨Z1859,(R (R Z5757 u42 42) u106 106),Z1859,Z1859⟩,⟨Z2874,(R (R Z6808 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z493,(R (R Z4431 u42 42) u106 106),Z493,Z493⟩,⟨Z1202,(R Z5312 u127 127),Z1202,Z1202⟩,⟨(R Z2212 u47 47),(R Z5871 u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7097 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4813 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1388 u92 92),Z5449,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R u111 Z2448 111) u127 127),Z6236,(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3427,(R (R Z7524 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z890 u20 20),(R Z4954 u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1751 102),(R (R Z5614 u42 42) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2719,(R (R Z6554 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),Z4036,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1905 102),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2946 57),Z6859,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,(R (R Z4555 u42 42) u106 106),Z538,Z538⟩,⟨Z1223,(R Z5337 u93 93),Z1223,Z1223⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,⟨(R u126 Z3301 126),Z7144,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4842,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5480 u127 127),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3496,(R (R Z7591 u28 28) u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7704,(R u1 Z18 1)⟩,⟨Z777,Z4885,Z777,Z777⟩,⟨(R Z1604 u127 127),(R Z5517 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6404,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R Z4985 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1805,(R Z5649 u127 127),Z1805,Z1805⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6636 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4252 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1128,Z5244,Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R Z5816 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6972 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z573,Z4636,Z573,Z573⟩,⟨(R Z1282 u93 93),(R Z5389 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2287,Z6068,Z2287,Z2287⟩,⟨Z3337,Z7296,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R (R Z7754 u28 28) u92 92) u104 104),Z35⟩,⟨(R Z810 u78 78),(R Z4902 u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1656,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1656,Z1656⟩,⟨(R Z2638 u52 52),(R (R Z6456 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5018 u42 42) u78 78) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1833,(R Z5686 u127 127),Z1833,Z1833⟩,⟨Z2838,Z6732,Z2838,Z2838⟩⟩,⟨⟨Z461,(R Z4366 u127 127),Z461,Z461⟩,⟨(R u71 Z1167 71),Z5288,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),(R Z5846 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R (R Z7058 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,Z4778,Z599,Z599⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R Z2346 u110 110),Z6192,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,(R (R Z7444 u28 28) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z7793,(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R (R Z4938 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R (R Z5583 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2698 116),Z6518,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,(R Z5047 u78 78),Z1056,Z1056⟩,⟨Z1871,(R (R Z5761 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2878,(R (R Z6839 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z515,(R (R Z4474 u42 42) u106 106),Z515,Z515⟩,⟨Z1206,(R (R Z5317 u42 42) u106 106),Z1206,Z1206⟩,⟨Z2219,Z5964,Z2219,Z2219⟩,⟨(R u126 Z3200 126),(R (R Z7118 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4822 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1392 u92 92),(R (R Z5464 u42 42) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R u111 Z2452 111) u127 127),Z6252,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3443,Z7535,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3703,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z895,(R Z4961 u78 78),Z895,Z895⟩,⟨Z1767,Z5621,Z1767,Z1767⟩,⟨(R (R Z2741 u54 54) u61 61),Z6576,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4081 u42 42) u78 78) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,(R (R Z5212 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1923,(R (R Z5777 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u121 Z2950 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z544,(R (R Z4564 u42 42) u106 106),Z544,Z544⟩,⟨(R u84 Z1227 84),Z5344,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2249,Z6006,Z2249,Z2249⟩,⟨(R u126 Z3305 126),Z7169,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4859 u42 42) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1557,Z5486,Z1557,Z1557⟩,⟨(R u57 Z2521 57),(R Z6332 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,Z7601,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R (R Z7734 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z790,Z4890,Z790,Z790⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5522 u42 42) u93 93) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6416,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z4990 u78 78) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1815,(R (R Z5664 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6656 u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4274 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5254,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5824,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6988,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z579,Z4716,Z579,Z579⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5411 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2292 u106 106),Z6100,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R (R (R Z7762 u28 28) u92 92) u104 104),(R u1 Z39 1)⟩,⟨(R u1 Z821 1),(R (R Z4923 u78 78) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1663 1),(R Z5561 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z6472,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5022 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1843 u52 52),(R Z5701 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2852,Z6744,Z2852,Z2852⟩⟩,⟨⟨Z469,(R Z4392 u93 93),Z469,Z469⟩,⟨(R u71 Z1174 71),Z5304,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z5860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7064,Z3071,Z3071⟩⟩,⟨⟨Z615,(R Z4799 u93 93),Z615,Z615⟩,⟨(R Z1365 u28 28),Z5436,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6204,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3390,(R (R Z7452 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R Z7823 u104 104),(R u65 Z71 65)⟩,⟨Z873,(R Z4944 u78 78),Z873,Z873⟩,⟨Z1715,Z5594,Z1715,Z1715⟩,⟨(R u116 Z2704 116),(R (R Z6536 u28 28) u92 92),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u93 93),(R (R Z5055 u78 78) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1894 u38 38),(R (R Z5765 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z520,Z4498,Z520,Z520⟩,⟨Z1212,Z5324,Z1212,Z1212⟩,⟨Z2223,Z5976,Z2223,Z2223⟩,⟨(R u126 Z3206 126),(R (R Z7129 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,(R (R Z4828 u42 42) u106 106),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5468 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z6268,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3470,Z7551,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3722,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z903 84),(R (R Z4967 u78 78) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1782,(R Z5631 u127 127),Z1782,Z1782⟩,⟨Z2757,Z6588,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),(R Z4096 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1110,(R Z5222 u93 93),Z1110,Z1110⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5781 u42 42) u106 106),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2954 121),(R (R Z6922 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z548,(R (R Z4576 u42 42) u106 106),Z548,Z548⟩,⟨(R u57 Z1239 57),Z5358,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z6016,Z2259,Z2259⟩,⟨Z3318,(R (R Z7192 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4863 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1564,(R Z5493 u127 127),Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z6356,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43068 ok43068)
