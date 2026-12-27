import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s36196 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 7969930296323065118788) (lf 155653)) (node (lf 87046201075363972785569808) (lf 6862999529118679597084) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 954875284410613892) (lf 8855473106447699329120) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 7305649324896429572116) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 963869285364187188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 9150503889449974857772) (lf 12550758563) (lf 12550758563)) (node (lf 13758931085) (lf 8559982879317617229832) (lf 13758931085) (lf 13758931085)) (node (lf 132507192074449) (lf 8781505945485701529622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 112156226453515) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 7896044233139708969014) (lf 12148170899) (lf 12148170899)) (node (lf 14564368581) (lf 5682263784414951669772) (lf 14564368581) (lf 14564368581)) (node (lf 3178765) (lf 1044931877552914464) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 9150359763266782461976) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454618) (lf 9150503900445091135552) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117015867454570708) (lf 8191120057635816423436) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260743) (lf 7674737338654227218470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 864774695634010123) (lf 8781650087062056714310) (lf 1335435)) (node (lf 12148056227) (lf 7084387479601361141788) (lf 12148056227) (lf 12148056227)) (node (lf 7047012421) (lf 122053643190304) (lf 7047012421) (lf 7047012421)) (node (lf 1108016365720617126) (lf 7305793440084505690132) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253963) (lf 864791188308672523) (lf 253963) (lf 253963)) (node (lf 95119165653132) (lf 819754094268170292) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040730831) (lf 8191093033839028895752) (lf 16040730831) (lf 16040730831)) (node (lf 13651122103079349665842) (lf 8560262110191096102934) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117110136283283) (lf 1008923973335646294) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 918834385582129206) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748119) (lf 6493929530858903093260) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 1071965570347876384) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 7896026202248525037592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 8486511185782886891584) (lf 4228341815) (lf 4228341815)) (node (lf 1745053) (lf 7674728317161321299980) (lf 1745053) (lf 1745053)) (node (lf 3473749) (lf 7674701312056231444522) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 1116976278524854283) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 9150593952646429409308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094281) (lf 8559919828922833928200) (lf 7047094281) (lf 7047094281)) (node (lf 136355549880550) (lf 855766396733489174) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695879) (lf 1080963975456096310) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 8486367063997741006900) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 7674638242969750470664) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 8191120065332397817882) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1080987064931844192) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 1008906378532306998) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 7231817308207136849932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 7010555471708161441828) (lf 3211559) (lf 3211559))) (node (node (lf 10478020865789331144716) (lf 8265006119719660945432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 860289795624386718) (lf 1117004865827717196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123160269275294) (lf 8191327223218675843084) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375457) (lf 7969885249331675054128) (lf 3375457) (lf 3375457)))) (node (node (node (lf 684626317392527492) (lf 954857684640038923) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 401417) (lf 819749696221659180) (lf 401417) (lf 401417)) (node (lf 44535388921869) (lf 6124994647185017716744) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 8560036930209727168534) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 963875879145439243) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 8265105214304626065460) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 8560172030501967134728) (lf 14430150867) (lf 14430150867)) (node (lf 136905708339416) (lf 8191291202118238208026) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7896026205551489900678) (lf 7084252369413516525592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 532505) (lf 9150449853951027707962) (lf 532505) (lf 532505)) (node (lf 5973385241) (lf 972854491231813644) (lf 5973385241) (lf 5973385241)) (node (lf 3178809) (lf 7010555472807673069606) (lf 3178809) (lf 3178809))) (node (node (lf 6375596055) (lf 8265105198911463276568) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8855473099850629562452) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062288) (lf 6493947549655459119124) (lf 123709958062288) (lf 123709958062288)) (node (lf 3252619) (lf 7674737351848366751806) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 8191327254005001420868) (lf 548875)) (node (lf 87650737709102135901454371) (lf 8264952078723155656732) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821735768159698950) (lf 747672312786239496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 8560036929110215540756) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 98962086723595) (lf 112711552868493) (lf 112711552868493)) (node (lf 90671650296583557193433100) (lf 8855392013067104190508) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465223) (lf 882780298318970888) (lf 5436465223) (lf 5436465223)) (node (lf 132507124957392) (lf 7969876227838769135638) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 29139004465171) (lf 1117004866834595916) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 8855274924974350483510) (lf 12550824099) (lf 12550824099)) (node (lf 972894631594852500) (lf 6272559594774731063308) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293453) (lf 936853181466918944) (lf 3293453) (lf 3293453))) (node (node (lf 84122707067016) (lf 7527082313574408159256) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094124085) (lf 8486457142587358347328) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 7305703363693911605260) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3457353) (lf 8781541983078813581350) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 963853892201398296) (lf 8191327260602071187536) (lf 1597603)) (node (lf 12148056197) (lf 864776896402423836) (lf 12148056197) (lf 12148056197)) (node (lf 5436399625) (lf 936845487368699952) (lf 5436399625) (lf 5436399625)) (node (lf 7584161895) (lf 7674737328758622568468) (lf 7584161895) (lf 7584161895))) (node (node (lf 647215) (lf 954863185621057590) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 9150404814656219037748) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7231871349203642138632) (lf 14966972615) (lf 14966972615)) (node (lf 16510501042) (lf 765696601867157530) (lf 16510501042) (lf 16510501042))) (node (node (lf 99516071190661) (lf 1080981567373705302) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 9150503894947532996662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 7453160222693544607756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293467) (lf 1044949469739221024) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 8855256894083166552088) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691405495) (lf 9150620994035402981440) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034775) (lf 7453376395475658784780) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408215) (lf 8781541985277836836906) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 837755296490422283) (lf 13221798021) (lf 13221798021)) (node (lf 7046750245) (lf 6862999537914772619308) (lf 7046750245) (lf 7046750245)) (node (lf 12101532535098593280008) (lf 666607513789169672) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1654954) (lf 972859988789952534) (lf 1654954) (lf 1654954))) (node (node (lf 7600842271574581133446) (lf 864793387331960843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 918833286070501428) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 8781442887394336833544) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130775) (lf 7969786158045244817434) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 1117015860944044043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623157) (lf 8486511180285328752694) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882133) (lf 7969687071156861091852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 7969786163542802956324) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 7822338305145354944536) (lf 10537361549) (lf 10537361549)) (node (lf 4362592289) (lf 8855473095452583051340) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 8781695091172493295628) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 8560199074089963962416) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 1116987274648551468) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 7305586267904576503816) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856946281) (lf 7231916392896497319958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248239752) (lf 1008911876090232839) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1080969475564880044) (lf 1008905279020679220) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 8560181037701221892104) (lf 14430134419) (lf 14430134419)) (node (lf 7449862207) (lf 792724797103849504) (lf 7449862207) (lf 7449862207))) (node (node (lf 1677910037) (lf 702645110793535512) (lf 1677910037) (lf 1677910037)) (node (lf 11511308769138041061400) (lf 954865381624414266) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 66526963769369) (lf 8560027917512914272268) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391803) (lf 7969786164642314584102) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 1116976278525394968) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1080981565830021206) (lf 14161600707) (lf 14161600707)) (node (lf 15637979301) (lf 7674539170375017906196) (lf 15637979301) (lf 15637979301)) (node (lf 3449251) (lf 8191291221909447508030) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 702645106632753163) (lf 7969930297422576746566) (lf 1138821)) (node (lf 11476983971) (lf 7084369465202851627036) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 855760902866583564) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 7231916391796985692180) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 1080962874132037643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307602444) (lf 9150548925446248644652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 999873890375434248) (lf 6375989323) (lf 6375989323)) (node (lf 132506722107568) (lf 8191246163922941165590) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 29139004465157) (lf 116554273030155) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557072917) (lf 7896071254737473241142) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 7305577262904345001996) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 891820483057057824) (lf 3260687) (lf 3260687))) (node (node (lf 118757524684936) (lf 8264952076524132401176) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362575917) (lf 8265105220901695832128) (lf 4362575917) (lf 4362575917)) (node (lf 1558297154224275482) (lf 8560081960708442816524) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375437) (lf 8560226090190170095654) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 1008889885857349639) (lf 8781650092559614853200) (lf 1409392645)) (node (lf 6912663591) (lf 9150503880653881835548) (lf 6912663591) (lf 6912663591)) (node (lf 5973352517) (lf 630578716770140168) (lf 5973352517) (lf 5973352517)) (node (lf 8121098345) (lf 7969930269934786052116) (lf 8121098345) (lf 8121098345))) (node (node (lf 1302673) (lf 100061598367755) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8264979113515059462196) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 8191102041038283653128) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 909811792090497050) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 1117010363385823243) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8486457137089800208438) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 8559964867118130970636) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440925) (lf 1071975465952673824) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 7822257240352062128152) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 9150539935839179931724) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909938719) (lf 8781541968785162420236) (lf 52232909938719) (lf 52232909938719)) (node (lf 3359067) (lf 7674701315354766327856) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 954848888546885643) (lf 581639) (lf 581639)) (node (lf 319497) (lf 810742496966901804) (lf 319497) (lf 319497)) (node (lf 12175256455500754599946) (lf 7305577260705321746440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315497005) (lf 6125057705276382412822) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 1035930175722176523) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 9150503893848021368884) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898653840) (lf 7969849198544423469064) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16577650871) (lf 7453340374375221149722) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985504407) (lf 1117019159478976523) (lf 100615985504407) (lf 100615985504407)) (node (lf 450585) (lf 9150620988537844842550) (lf 450585) (lf 450585)) (node (lf 53332287348761) (lf 747674506507845644) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457325) (lf 8191210142822503530532) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 8486421091800106762264) (lf 2214846491) (lf 2214846491)) (node (lf 12953567408) (lf 8265105231896812109908) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315920) (lf 7231799298206673846292) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244399) (lf 8781587024572645507120) (lf 3244399) (lf 3244399)))) (node (node (node (lf 614411) (lf 819754097556504628) (lf 614411) (lf 614411)) (node (lf 10994520702001000833034) (lf 7822284272944942678060) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12249124497688531337228) (lf 8559964864919107715080) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856716849) (lf 8560081966206000955414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 1080969471201902599) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863632) (lf 8486511179185817124916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544308436063486623812) (lf 7969930263337716285448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 210014103650366) (lf 1071947978161569824) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1677910025) (lf 6641602569237720039448) (lf 1677910025) (lf 1677910025)) (node (lf 11584834534455804051482) (lf 8486511182484352008250) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441764505) (lf 7453232280287582666764) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162431) (lf 7305766428382346068006) (lf 3162431) (lf 3162431))) (node (node (lf 53328528793629) (lf 9150666008041444212760) (lf 53328528793629) (lf 53328528793629)) (node (lf 5704884293) (lf 9150593984532266614870) (lf 5704884293) (lf 5704884293)) (node (lf 1605796) (lf 747678904554356756) (lf 1605796) (lf 1605796)) (node (lf 3219847) (lf 8781623061066245931070) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 819738704125280280) (lf 8191327255104513048646) (lf 1204359)) (node (lf 1351717) (lf 8264961085922410414108) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 1044912087216488460) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108016365787996358) (lf 8191147083631627206676) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 139275) (lf 1116991672963498036) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 7084369478396991160372) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 7305649318299359805448) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8191291199919214952470) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 1117009264881107028) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148162708) (lf 8855301946572114755638) (lf 12148162708) (lf 12148162708)) (node (lf 103367511432038939215052822) (lf 8191020978444014092300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227925) (lf 1071964470836232224) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 6863008534118911098904) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094009373) (lf 1008911876090445888) (lf 4094009373) (lf 4094009373)) (node (lf 1843413) (lf 7674701295563557027852) (lf 1843413) (lf 1843413)) (node (lf 3342673) (lf 8781623047872106397734) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 1035911484024225803) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 8486466129995403804700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973254153) (lf 7231754255613330292744) (lf 5973254153) (lf 5973254153)) (node (lf 16175145191) (lf 8560262109091584475156) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433739) (lf 1035927976698888203) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 7822284277342989189172) (lf 7449600047) (lf 7449600047)) (node (lf 7584096337) (lf 7969759126551875895304) (lf 7584096337) (lf 7584096337)) (node (lf 8121147447) (lf 7969741122048971030554) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 136348502523994) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 8265105215404137693238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 6125012663782550487052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211553) (lf 7674593222366639472676) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 7527136356769936703512) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 8855401037858544992332) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025162911) (lf 7969930265536739541004) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490139) (lf 7305793455477668479024) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 1116978477548142603) (lf 1630343) (lf 1630343)) (node (lf 3288637449) (lf 9150395803058917769260) (lf 3288637449) (lf 3288637449)) (node (lf 13893198019) (lf 8559955857719852957704) (lf 13893198019) (lf 13893198019)) (node (lf 13503521126143398363182) (lf 7231871356900223533078) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5436088337) (lf 918839882200645643) (lf 5436088337) (lf 5436088337)) (node (lf 7583834161) (lf 8486457135990288580660) (lf 7583834161) (lf 7583834161)) (node (lf 5704933395) (lf 7453367386077380771848) (lf 5704933395) (lf 5704933395)) (node (lf 136905775456473) (lf 7674737332057157451802) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782210711) (lf 6346382606463792283672) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120705077) (lf 7896071256936496496698) (lf 8120705077) (lf 8120705077)) (node (lf 6510288981) (lf 882782497342226444) (lf 6510288981) (lf 6510288981)) (node (lf 3375413) (lf 7969930278730879074340) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 954846689926742040) (lf 2080595991) (lf 2080595991)) (node (lf 1581232) (lf 1117009263874228308) (lf 1581232) (lf 1581232)) (node (lf 15101321433) (lf 8781325800401094754324) (lf 15101321433) (lf 15101321433)) (node (lf 3457393) (lf 8560289146082511536176) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1663115) (lf 864790093830291508) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 8486367059599694495788) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980293) (lf 6125012661583527231496) (lf 13758980293) (lf 13758980293)) (node (lf 13577312605488510992432) (lf 7674701301061115166742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9150620987438333214772) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 8191327221019652587528) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 891809487940616224) (lf 3350935) (lf 3350935))) (node (node (lf 5972893717) (lf 7895981166252251250712) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 7896125303430559924288) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930389) (lf 8781397853597086302220) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8781505954281794551846) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 7084324429206577840156) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295802051) (lf 1080987063388209242) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616103) (lf 936830091722489876) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441021) (lf 8191246189211708604484) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8191291225207982391364) (lf 548869)) (node (lf 2617548835) (lf 7084360458003596869660) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 9150621011627589025888) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 8560027921910960783380) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 81000834017446539126980612) (lf 963869282075574283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 7896161321232462676012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 738665108095631368) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192074417) (lf 7305793441184017317910) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 1008918473160097803) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 837769592289312822) (lf 12550856883) (lf 12550856883)) (node (lf 14564368533) (lf 666609712812425228) (lf 14564368533) (lf 14564368533)) (node (lf 3195149) (lf 1071953475719790624) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 6715425574329711493144) (lf 119307280507029) (lf 119307280507029)) (node (lf 104466155389082) (lf 7896161332227578953792) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008925627905638552) (lf 8781415867995595816972) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3342663) (lf 7969885243834116915238) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 918817891967762443) (lf 8191291228506517274698) (lf 1597579)) (node (lf 99517413499013) (lf 8264979100320919928860) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294601) (lf 127551201411104) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 864791193341919286) (lf 385035) (lf 385035)) (node (lf 96768634421388) (lf 8264961099116549947444) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198023) (lf 8560027915313891016712) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 8781623039076013375510) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 1008923970718318603) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 8265060179407863906358) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881991) (lf 7010438364923710062604) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 1044946171204288544) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 819738701105381400) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 8855446067257749012544) (lf 4228341807) (lf 4228341807)) (node (lf 1679517) (lf 7969876222341210996748) (lf 1679517) (lf 1679517)) (node (lf 3490133) (lf 7674728333653995716650) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 810733703893778460) (lf 13221601413) (lf 13221601413)) (node (lf 3288653861) (lf 9150620974244193681436) (lf 3288653861) (lf 3288653861)) (node (lf 7047159817) (lf 8781280757807751200776) (lf 7047159817) (lf 7047159817)) (node (lf 16040681643) (lf 882787994900365334) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8855301945472603127860) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 7969786148149640167432) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 8781415875692177211418) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 1080987063388209163) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1035927976699183158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 7305604284502109274124) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 7231916400593078714404) (lf 3227943) (lf 3227943))) (node (node (lf 10478020867438799912972) (lf 8486367048604578218008) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581121) (lf 8486511192379956658252) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 8560262104693537964044) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408225) (lf 8560181059691454447664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79174032212100) (lf 963864884028997643) (lf 79174032212100) (lf 79174032212100)) (node (lf 860209) (lf 8264961094718503436332) (lf 860209) (lf 860209)) (node (lf 42336231399437) (lf 6493929528659879837704) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8781397859094644441110) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 105559156588551) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 8486466143189543338036) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 7674737322161552801800) (lf 14295916739) (lf 14295916739)) (node (lf 16712007896) (lf 8191327230915257237530) (lf 16712007896) (lf 16712007896))) (node (node (lf 7896026205551422750854) (lf 7526974227183351070744) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 991297) (lf 8265060181606887161914) (lf 991297) (lf 991297)) (node (lf 66526426865689) (lf 999876089398689804) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227961) (lf 7231916401692590342182) (lf 3227961) (lf 3227961))) (node (node (lf 10671579287) (lf 8486466127796380549144) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 7010456383720266088468) (lf 6913024067) (lf 6913024067)) (node (lf 3375481) (lf 7969885257028256448574) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 8560262135479863541828) (lf 286739)) (node (lf 11208532131) (lf 8486313007608072929308) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 1044909888193232904) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 7010528441314304147476) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 1008905281637974068) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 9150539918246993887276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376005711) (lf 891787497707929608) (lf 6376005711) (lf 6376005711)) (node (lf 132507124957360) (lf 8781532967083465801750) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 29139004497941) (lf 1117004865827602443) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 6493920523659648335884) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 972881979022753824) (lf 3162383) (lf 3162383))) (node (node (lf 972861642219094152) (lf 7822230218754297856024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 8855392024062220468288) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454554264) (lf 7674638245168773726220) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162443) (lf 7969903258232626429990) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 963853888912556043) (lf 8560262142076933308496) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 8486367050803601473564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047159879) (lf 972891876573773904) (lf 7047159879) (lf 7047159879)) (node (lf 8121032807) (lf 7969885233938512265236) (lf 8121032807) (lf 8121032807))) (node (node (lf 81605370723245044590002182) (lf 963870384875814966) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 7084387492795500675124) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 7305658325498614562824) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 855768595756744730) (lf 991349) (lf 991349))) (node (node (lf 117108257235077) (lf 1080981565829988363) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 7896161326730020814902) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 7674521151578461880332) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326235) (lf 1071971067906097184) (lf 3326235) (lf 3326235))) (node (node (lf 837756402579759242) (lf 9150404799263056248856) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405487) (lf 9150666030031676768320) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338139) (lf 7674737324360576057356) (lf 6510338139) (lf 6510338139)) (node (lf 3424599) (lf 8781587021274110623786) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 864776894657298443) (lf 73735) (lf 73735)) (node (lf 401447) (lf 7084360466799689891884) (lf 401447) (lf 401447)) (node (lf 1663051) (lf 6124985639985762959368) (lf 1663051) (lf 1663051)) (node (lf 15973564586) (lf 999881586956828694) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187857) (lf 918836583665713163) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8265060178308352278580) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 7231979435594699227144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130743) (lf 8191147086930162090010) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1080990363466727526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532535) (lf 8855446061760190873654) (lf 532535) (lf 532535)) (node (lf 48934106603545) (lf 8191048000041778364428) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309867) (lf 8191147092427720228900) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 7896125281440327368728) (lf 10537312397) (lf 10537312397)) (node (lf 35738356162593) (lf 9150621000632472748108) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 675621310113693716) (lf 53332690018337) (lf 53332690018337)) (node (lf 3228003) (lf 7969930285327948841008) (lf 3228003) (lf 3228003)))) (node (node (node (lf 106507) (lf 1116987273641295883) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 7084387488397454164012) (lf 32438747504683) (lf 32438747504683)) (node (lf 12248998395249496195084) (lf 7674521149379438624776) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856946257) (lf 7305703369191469744150) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 1008911876090232843) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 1035926877187555380) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 963886882651390098) (lf 8781541966586139164680) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 210014640652382) (lf 855775192826560544) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143619768329) (lf 8486204919017992585240) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 9150539925943575281722) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 6272640659568023879692) (lf 8120901657) (lf 8120901657)) (node (lf 3473723) (lf 8191147093527231856678) (lf 3473723) (lf 3473723))) (node (node (lf 14966579351) (lf 8855446045267516456984) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1117010363385856086) (lf 14161633475) (lf 14161633475)) (node (lf 1900740) (lf 7969687075554907602964) (lf 1900740) (lf 1900740)) (node (lf 3473785) (lf 8781587032269226901566) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 774702701744422923) (lf 8191291226307494019142) (lf 1204357)) (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 891789699885613068) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941351) (lf 7305703368091958116372) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 1116991671687872519) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1116987273641672748) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1044909887320227848) (lf 7449731147) (lf 7449731147)) (node (lf 974965) (lf 8781541974282720559126) (lf 974965) (lf 974965))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 864791190053584950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 7453151215494289850380) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 936856480001851424) (lf 3293455) (lf 3293455))) (node (node (lf 118757524668552) (lf 8486313005409049673752) (lf 118757524668552) (lf 118757524668552)) (node (lf 4362575901) (lf 8486466149786613104704) (lf 4362575901) (lf 4362575901)) (node (lf 1558297154224209946) (lf 8781442889593360089100) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391821) (lf 8781587019075087368230) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 8560289168072744091736) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094341) (lf 6051162634893771505672) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 8191291198819703324692) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433745) (lf 1008906381149601846) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 8855274923874838855732) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 8560036922513145774088) (lf 6510223437) (lf 6510223437)) (node (lf 991351) (lf 936833390257373210) (lf 991351) (lf 991351))) (node (node (lf 117110136283269) (lf 123151745499147) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 8855392018564662329398) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 8781325796003048243212) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490077) (lf 6494001601647080685604) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 8486340027006813945880) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 963882476483821644) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087631) (lf 7674755338759085572108) (lf 6376087631) (lf 6376087631)) (node (lf 3391835) (lf 7969849220534656024624) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 963856087935844363) (lf 1122439) (lf 1122439)) (node (lf 860199) (lf 8264952087519248678956) (lf 860199) (lf 860199)) (node (lf 113813212455107) (lf 7674512142180183867400) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7010501420816051503126) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 1080966172666970123) (lf 2214731785) (lf 2214731785)) (node (lf 3288702993) (lf 7896161325630509187124) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 8191210127429340741640) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 7674701303260138422298) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118208171548823) (lf 1117024657037197319) (lf 118208171548823) (lf 118208171548823)) (node (lf 991287) (lf 9150666024534118629430) (lf 991287) (lf 991287)) (node (lf 8120901719) (lf 765688905285763084) (lf 8120901719) (lf 8120901719)) (node (lf 3506477) (lf 8560145024297365651492) (lf 3506477) (lf 3506477))) (node (node (lf 2214846487) (lf 8855355973274968883224) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 8486466160781729382484) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 7305586274501646270484) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3285391) (lf 8191327243009885143088) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155211) (lf 837768495797583924) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 7896071249239915102252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 8781325793804024987656) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695761) (lf 8781442895090918227990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 1080969472745799744) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 8191291192222633558024) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195139) (lf 855777391849848864) (lf 3195139) (lf 3195139))) (node (node (lf 5972893719) (lf 6715389545532692463640) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455803985946) (lf 9150593969139103825978) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930391) (lf 7969741114352389636108) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244351) (lf 7969849215037097885734) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732825) (lf 6641602571436743295004) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947781) (lf 9150621006130030886998) (lf 5167947781) (lf 5167947781)) (node (lf 15570862244) (lf 855765297221861396) (lf 15570862244) (lf 15570862244)) (node (lf 3375485) (lf 8781650082664010203198) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335431) (lf 819738698689216523) (lf 8560262136579375169606) (lf 1335431)) (node (lf 3557138469) (lf 8486322014807327686684) (lf 3557138469) (lf 3557138469)) (node (lf 8486466157489704943750) (lf 1071933684980760588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365787996326) (lf 8560081965106489327636) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 253969) (lf 837769590141796363) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 7527091336166825705524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 7453223270889304653832) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8560226081394077073430) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 1117009263874179083) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517749035156) (lf 9150449851752004452406) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038389123694614) (lf 8559955859918876213260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162391) (lf 936857579513495584) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 7084369463003828371480) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1035933474257322048) (lf 1564735) (lf 1564735)) (node (lf 1843405) (lf 7969849200743446724620) (lf 1843405) (lf 1843405)) (node (lf 3375445) (lf 8560289140584953397286) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 1080947482513244184) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 9150548916650155622428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7046995977) (lf 7305541231908302716936) (lf 7046995977) (lf 7046995977)) (node (lf 16712016103) (lf 8781623037976501747732) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 1080963973643681799) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 7896071253637961613364) (lf 11879702699) (lf 11879702699)) (node (lf 6510223377) (lf 7010555456314998652936) (lf 6510223377) (lf 6510223377)) (node (lf 974951) (lf 8560036932408750424090) (lf 974951) (lf 974951))) (node (node (lf 7822230218758660702340) (lf 136347495645195) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 8486466144289054965814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 6272586616372495335436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244321) (lf 7969741127546529169444) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 7822284261949826400280) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 9150548943038434689100) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123160269340878) (lf 8191291194421656813580) (lf 123160269340878) (lf 123160269340878)) (node (lf 3539291) (lf 7674728336952530599984) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 819749693805658123) (lf 1122313) (lf 1122313)) (node (lf 303113) (lf 7084369473998944649260) (lf 303113) (lf 303113)) (node (lf 927853687049044106) (lf 5682272789415183171592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194343) (lf 7305658333195195957270) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 954868679756480523) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 8855392017465150701620) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 136905708339416) (lf 7969885237237047148570) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6715326495144419672198) (lf 6641530511643681980440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 434201) (lf 864793389076840506) (lf 434201) (lf 434201)) (node (lf 66526963769429) (lf 891789696731185164) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 8191327236412815376420) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 8265096191712208519192) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 8486511196778003169364) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 693635708623208468) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 7305793463174249873470) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 918833285130780683) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 8855301941074556616748) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 7305604282303086018568) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 7969849206241004863510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 9150666023434607001652) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 8560262102494514708488) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 936845484885409824) (lf 3482023) (lf 3482023))) (node (node (lf 2214797321) (lf 774702704831594520) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 918839883140268096) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622493337) (lf 7010528436916257636364) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 7305793449980110340134) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 7822194192156302082076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295867589) (lf 1117015860944044122) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 972858889278324756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473789) (lf 8560181070686570725444) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155659) (lf 3408255) (lf 8560226106682844512324) (lf 155659)) (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 6912860231) (lf 9150666047623862812768) (lf 6912860231) (lf 6912860231)) (node (lf 135805726957799) (lf 6494001592850987663380) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 963869285632622644) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 747672307484590088) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 7453367393773962166294) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 1035940071326973963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 6051198665889813790732) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 882809985133166624) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 6862999526919656341528) (lf 119307280507017) (lf 119307280507017)) (node (lf 102816283967642) (lf 954868680159297600) (lf 102816283967642) (lf 102816283967642)) (node (lf 9150593986187843240088) (lf 7010555458514021908492) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3408201) (lf 8191246172719034187814) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 954846692946640920) (lf 8560226109981379395658) (lf 1335443)) (node (lf 12148121765) (lf 9150422815860589019164) (lf 12148121765) (lf 12148121765)) (node (lf 5973352519) (lf 792723702222815268) (lf 5973352519) (lf 5973352519)) (node (lf 66528037642343) (lf 8191237155624174780436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647179) (lf 918834388602028086) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 8486322028001467220020) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 738675003700281370) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 1035945571099918422) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 8486421108292781178934) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881943) (lf 7231799293808627335180) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 972891874627551264) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 8264961083723387158552) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 9150593972437638709312) (lf 4228341791) (lf 4228341791)) (node (lf 123159531061404) (lf 8191237151226128269324) (lf 123159531061404) (lf 123159531061404)) (node (lf 3539285) (lf 7674737340853250474026) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 810733698323546123) (lf 11074183301) (lf 11074183301)) (node (lf 319525) (lf 9150666010240467468316) (lf 319525) (lf 319525)) (node (lf 12101532535098593296452) (lf 5534689829625983565832) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1949898) (lf 891795194289324054) (lf 1949898) (lf 1949898))) (node (node (lf 1695903) (lf 1116992771199516683) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 9150449850652492824628) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 8191147077034557440008) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 7305703371390492999706) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 1117015860944044039) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362526773) (lf 1080963973643976758) (lf 4362526773) (lf 4362526773)) (node (lf 53332287348821) (lf 7453178237092054122508) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260711) (lf 7305703376888051138596) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 8855301930079440338968) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592317) (lf 8855446073854818779212) (lf 4362592317) (lf 4362592317)) (node (lf 122609909481630) (lf 8781623033578455236620) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440993) (lf 8781541988576371720240) (lf 3440993) (lf 3440993)))) (node (node (node (lf 83572078723204) (lf 94564040146955) (lf 83572078723204) (lf 83572078723204)) (node (lf 7046832137) (lf 8486322023603420708908) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710733) (lf 7010438362724686807048) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080995317645164718) (lf 7305676347593705472022) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14026940553) (lf 105562176700480) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 8855401024664405458996) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 7969885227341442498568) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 8781650062872800903194) (lf 892989) (lf 892989))) (node (node (lf 1253401) (lf 7822122132363240767512) (lf 1253401) (lf 1253401)) (node (lf 8120705049) (lf 9150503897146556252218) (lf 8120705049) (lf 8120705049)) (node (lf 8120967257) (lf 1044912086343483404) (lf 8120967257) (lf 8120967257)) (node (lf 3309881) (lf 7305703377987562766374) (lf 3309881) (lf 3309881))) (node (node (lf 12819095707) (lf 9150548914451132366872) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9150666041026793046100) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 7231817312605183361044) (lf 6913024035) (lf 6913024035)) (node (lf 3408249) (lf 8191246185913173721150) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 8781623064364780814404) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 9150395794262824747036) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 738667312554737676) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 7305676346494193844244) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552966797) (lf 1008905281906409524) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 963864884297777196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747535) (lf 936823494652723208) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 7674737329858134196246) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46731190542357) (lf 963886877550231636) (lf 46731190542357) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 7527136373262611120182) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 7010429357724455305228) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 999903577189629984) (lf 3211535) (lf 3211535))) (node (node (lf 118757524684948) (lf 7896017195049270280216) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094124061) (lf 9150539929242110165056) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 7969786150348663422988) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 7969930279830390702118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 83571944144920) (lf 8781623070961850581072) (lf 1089541)) (node (lf 1368103) (lf 8855301932278463594524) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 5460866824533992112136) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 8560181044298291658772) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187979) (lf 963870381587218443) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 7822257255745224917044) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 7674593206973476683784) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 882790193923620890) (lf 958549) (lf 958549))) (node (node (lf 117110136316053) (lf 1117010363385823239) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841239) (lf 954863182601158710) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 7969669056758351577100) (lf 122609976631495) (lf 122609976631495)) (node (lf 3375389) (lf 999917870841004064) (lf 3375389) (lf 3375389))) (node (node (lf 837755303000948874) (lf 7084387477402337886232) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405471) (lf 8265096220299510841420) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338135) (lf 7969885229540465754124) (lf 6510338135) (lf 6510338135)) (node (lf 3473751) (lf 7231979457584931782704) (lf 3473751) (lf 3473751)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 188423) (lf 188423)) (node (lf 3288653833) (lf 7527082324569524437036) (lf 3288653833) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 6493920521460625080328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 1044917583901622294) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 963872580610506763) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8486421107193269551156) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906966672) (lf 7305766411889671651336) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577781975) (lf 8560081968405024210970) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834835) (lf 1080990361923141643) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362526745) (lf 9150593966940080570422) (lf 4362526745) (lf 4362526745)) (node (lf 6510288983) (lf 8781343810401557757964) (lf 6510288983) (lf 6510288983)) (node (lf 3375405) (lf 8560081973902582349860) (lf 3375405) (lf 3375405))) (node (node (lf 86321998758028) (lf 918817892907712536) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575905) (lf 9150666036628746534988) (lf 4362575905) (lf 4362575905)) (node (lf 53332689952801) (lf 6124994653782087483412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424615) (lf 8191291214212866113584) (lf 3424615) (lf 3424615)))) (node (node (node (lf 221195) (lf 819754097288069172) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 8264979109117012951084) (lf 32438613270563) (lf 32438613270563)) (node (lf 12249124497688531386380) (lf 7969669054559328321544) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 7674638250666331865110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 1080962874132348980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 7674755336560062316552) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 972868784883023904) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214797335) (lf 8855139800492854706200) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 9150548933142830039098) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509781) (lf 6494001588452941152268) (lf 123709622509781) (lf 123709622509781)) (node (lf 3506491) (lf 8560081975002093977638) (lf 3506491) (lf 3506491))) (node (node (lf 14966841503) (lf 9150593950447406153752) (lf 14966841503) (lf 14966841503)) (node (lf 945866985711370435) (lf 8486511197877514797142) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1900708) (lf 8559982885914686996500) (lf 1900708) (lf 1900708)) (node (lf 3506553) (lf 8191327250706466537534) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 810731504870522904) (lf 8560226107782356140102) (lf 1335429)) (node (lf 12013887651) (lf 7896026204447548293148) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 936825696159399948) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7674638249566820237332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 1116991672695062580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 6125057697579801018376) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 7674755344256643710998) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 1035944469373550603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 8265006136212335362102) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 7674512144379207122956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 972885277557686304) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 8855247886883911794712) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8855401031261475225664) (lf 4094074925) (lf 4094074925)) (node (lf 1558295504352788506) (lf 7305766414088694906892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457357) (lf 8191327237512327004198) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 1008889885857349643) (lf 8781650096957661364312) (lf 4630618117)) (node (lf 100617059360931) (lf 963856088204754972) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436383241) (lf 6124949611188743929864) (lf 5436383241) (lf 5436383241)) (node (lf 925801) (lf 8781587009179482718228) (lf 925801) (lf 925801))) (node (node (lf 1695889) (lf 1008906378532012043) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 9150422829054728552500) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 8781397851398063046664) (lf 7583965261) (lf 7583965261)) (node (lf 8121147495) (lf 972862187813208090) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 126450683035659) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 9150539923744552026166) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 693631310576697356) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 7010510435711887654948) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 8855274908481676066840) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 8265105227498765598796) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 8191264172823892541452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440987) (lf 8191210149419573297200) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 85767946993675) (lf 1237127) (lf 1237127)) (node (lf 7046750217) (lf 8486313016404165951532) (lf 7046750217) (lf 7046750217)) (node (lf 13893214411) (lf 7969660047360073564168) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 8560027923010472411158) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473609) (lf 1116994971229945914) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 954862083089530932) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 8560145008904202862600) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7969849208440028119066) (lf 2039929) (lf 2039929))) (node (node (lf 118209782161559) (lf 1117024658043895920) (lf 118209782161559) (lf 118209782161559)) (node (lf 532533) (lf 7527136375461634375738) (lf 532533) (lf 532533)) (node (lf 5973401625) (lf 792710503452639244) (lf 5973401625) (lf 5973401625)) (node (lf 3522861) (lf 7674737337554715590692) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 9150503878454858579992) (lf 4228128799) (lf 4228128799)) (node (lf 1581246) (lf 9150548947436481200212) (lf 1581246) (lf 1581246)) (node (lf 1585320401457250336) (lf 7674521155976508391444) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375473) (lf 8560262124484747264048) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1269899) (lf 864790093561856052) (lf 1269899) (lf 1269899)) (node (lf 96218878664867) (lf 864785692495446060) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027432139) (lf 693629111553441800) (lf 14027432139) (lf 14027432139)) (node (lf 62129454063665) (lf 7231979443291280621590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1080969471201902603) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 8560226073697495678984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260675) (lf 855780690384781344) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 7084324427007554584600) (lf 2214797333) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 9150666026733141884986) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509721) (lf 8191102043237306908684) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277119) (lf 8191210143922015158310) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777241) (lf 6715389547731715719196) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704818693) (lf 9150666042126304673878) (lf 5704818693) (lf 5704818693)) (node (lf 1892455) (lf 882786895388737556) (lf 1892455) (lf 1892455)) (node (lf 3391869) (lf 7674737355146901635140) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597575) (lf 837753097467133963) (lf 8781623065464292442182) (lf 1597575)) (node (lf 99517413499043) (lf 8855256896282189807644) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436399685) (lf 999883787524096026) (lf 5436399685) (lf 5436399685)) (node (lf 1071984270166769830) (lf 8781442893991406600212) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 385041) (lf 864791188308672519) (lf 385041) (lf 385041)) (node (lf 96768634470564) (lf 7822239241346715402292) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448519) (lf 7674584199774221926408) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8781587010278994346006) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 117656804606038) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148048020) (lf 7822338321638029361206) (lf 12148048020) (lf 12148048020)) (node (lf 122610110882003) (lf 8781316788803793485836) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227927) (lf 972886377069330464) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 7527091320773662916632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 1080969471202115648) (lf 4362592315) (lf 4362592315)) (node (lf 1843357) (lf 8191210129628363997196) (lf 1843357) (lf 1843357)) (node (lf 3391829) (lf 8781695105466144456742) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 1116976278524854279) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1008892084881145884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047159889) (lf 7453115184498247565320) (lf 7047159889) (lf 7047159889)) (node (lf 136905372803303) (lf 8191048005539336503318) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 864790090541957172) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 7231916385199915925512) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974935) (lf 7305676349792728727578) (lf 974935) (lf 974935))) (node (node (lf 7822230220957683957892) (lf 1035951068658057312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 8855401025763917086774) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 6493947545257412608012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277089) (lf 8191102056431446442020) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962132) (lf 7896071238244798824472) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 864796144299262110) (lf 1008918473160212556) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926440472734) (lf 8560226075896518934540) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3318163) (lf 7969876242132420296752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 204809) (lf 864785695515344940) (lf 204809) (lf 204809)) (node (lf 860197) (lf 7527091331768779194412) (lf 860197) (lf 860197)) (node (lf 1679437) (lf 675614713043927048) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 7969741119849947774998) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 954868683447631936) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 9150539922645040398388) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 7969876220142187741192) (lf 6107586627) (lf 6107586627)) (node (lf 16712122600) (lf 8781541976481743814682) (lf 16712122600) (lf 16712122600))) (node (node (lf 7895918115861830975622) (lf 6715317487938654404632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 991285) (lf 8265006138411358617658) (lf 991285) (lf 991285)) (node (lf 53332287332377) (lf 909804095509102604) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522869) (lf 8560289139485441769508) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8855446078252865290324) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 6051225691885624573972) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506545) (lf 7674728344649111994430) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42334217805837) (lf 954862086109429812) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 9150449846254446313516) (lf 12550774955) (lf 12550774955)) (node (lf 14027432133) (lf 7674539163777948139528) (lf 14027432133) (lf 14027432133)) (node (lf 13577312605488242360368) (lf 8191210135125922136086) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 954875276826345483) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 7084387493895012302902) (lf 12550840499) (lf 12550840499)) (node (lf 14295916741) (lf 8560289124092278980616) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 972874282441244704) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 8486276976612030644248) (lf 5972959257) (lf 5972959257)) (node (lf 102816351084699) (lf 8265060184905422045248) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762026649) (lf 7305676342096147333132) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211591) (lf 7674728331454972461094) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 9150359765465805717532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931077) (lf 1117019159478976602) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 999880487445200916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506557) (lf 8781541999571487998020) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286731) (lf 3441023) (lf 8781587035567761784900) (lf 286731)) (node (lf 3422904355) (lf 810733700873879580) (lf 3422904355) (lf 3422904355)) (node (lf 6912925767) (lf 9150666050922397696102) (lf 6912925767) (lf 6912925767)) (node (lf 131407277777095) (lf 7010510426915794632724) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 98965106933812) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 792708304429383688) (lf 5436465227) (lf 5436465227)) (node (lf 132506789224625) (lf 7674728322658879438870) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 1080976068271767563) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8486340043499488362550) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 6124985642184786214924) (lf 14295802005) (lf 14295802005)) (node (lf 3260685) (lf 891817184522125344) (lf 3260685) (lf 3260685))) (node (node (lf 119307280490633) (lf 7084360455804573614104) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575931) (lf 8265096213702441074752) (lf 4362575931) (lf 4362575931)) (node (lf 1117012018962530456) (lf 7231916387398939181068) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3424585) (lf 8560181054193896308774) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 954846689523597323) (lf 8560262138778398425162) (lf 1597587)) (node (lf 11611185285) (lf 7822284264148849655836) (lf 11611185285) (lf 11611185285)) (node (lf 7047094343) (lf 792724801734443046) (lf 7047094343) (lf 7047094343)) (node (lf 7584161895) (lf 8781532965983954173972) (lf 7584161895) (lf 7584161895))) (node (node (lf 385055) (lf 918834384642424843) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 8855256909476329340980) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 7010510420318724866056) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 747682203089240090) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 1035945568885194763) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 8855355989767643299894) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 7305586270103599759372) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 999913472794427424) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 8486322012608304431128) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 8855473088855513284672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 8781532961585907662860) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 7969885246033140170794) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 819740897712504843) (lf 13221666949) (lf 13221666949)) (node (lf 2617548809) (lf 6715425585324827770924) (lf 2617548809) (lf 2617548809)) (node (lf 12101532535097922191368) (lf 5682263782215928414216) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1949866) (lf 936831191234117654) (lf 1949866) (lf 1949866))) (node (node (lf 1695919) (lf 1116992772475125814) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 7896125296833490157620) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 8560081958509419560968) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712130791) (lf 7674638252865355120666) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1117015861950873696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 450613) (lf 1116992771199811638) (lf 450613) (lf 450613)) (node (lf 5973401685) (lf 7674539165976971395084) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 7674638258362913259556) (lf 3309863) (lf 3309863))) (node (node (lf 10537361557) (lf 9150449835259330035736) (lf 10537361557) (lf 10537361557)) (node (lf 4362592305) (lf 9150593979034708475980) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 8781650055176219508748) (lf 1843297) (lf 1843297)) (node (lf 3490145) (lf 7969903263730184568880) (lf 3490145) (lf 3490145)))) (node (node (node (lf 83572548509830) (lf 1008900880973791243) (lf 83572548509830) (lf 83572548509830)) (node (lf 860169) (lf 8855256905078282829868) (lf 860169) (lf 860169)) (node (lf 44535388872717) (lf 7231799291609604079624) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7010555464011580047382) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 105559156588555) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 9150548929844295155764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 8191246156226359771144) (lf 14430134467) (lf 14430134467)) (node (lf 208914994790460) (lf 1044925280483049504) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18143619768341) (lf 7895909108658213191704) (lf 18143619768341) (lf 18143619768341)) (node (lf 991257) (lf 7896161328929044070458) (lf 991257) (lf 991257)) (node (lf 6510288921) (lf 1071933684510359564) (lf 6510288921) (lf 6510288921)) (node (lf 3359035) (lf 7674638259462424887334) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 1008889885857890328) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1035945568885227606) (lf 13624729795) (lf 13624729795)) (node (lf 1594330349826490402) (lf 7305604288900155785236) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3424633) (lf 7969930293024530235454) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 702645113813434392) (lf 8560199086184591867974) (lf 1106053)) (node (lf 12013838499) (lf 6863008536317934354460) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 792710508083281932) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 7010555462912068419604) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 1035926879402246196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238057828838834188) (lf 8855401020266358947884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 972852292208558088) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367650955440) (lf 7969885235038023893014) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46732801155093) (lf 963886874261880843) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 7822284278442500816950) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 7231790286609372577804) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 1044939574134423584) (lf 3244303) (lf 3244303))) (node (node (lf 972861642219094152) (lf 810731501850624024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 963875879414054976) (lf 4362575925) (lf 4362575925)) (node (lf 1558297154224275530) (lf 8191147079233580695564) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342667) (lf 8191291208715307974694) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 83568923705355) (lf 8560289163674697580624) (lf 872488965)) (node (lf 3691372583) (lf 9150449837458353291292) (lf 3691372583) (lf 3691372583)) (node (lf 7047012361) (lf 5682227753418909384712) (lf 7047012361) (lf 7047012361)) (node (lf 860263) (lf 8781541973183208931348) (lf 860263) (lf 860263))) (node (node (lf 1187975) (lf 100064618561590) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 7896044232040197341236) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 7969741112153366380552) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 891797393312579610) (lf 958517) (lf 958517))) (node (node (lf 99516339626117) (lf 1117010364392734806) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 8191029985643268849676) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391773) (lf 1044953867785797664) (lf 3391773) (lf 3391773))) (node (node (lf 837756402512576650) (lf 7527109335172172431384) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372719) (lf 8855392030659290234956) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087639) (lf 8191246158425383026700) (lf 6376087639) (lf 6376087639)) (node (lf 3490135) (lf 7305766433879904206896) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 954848891969896476) (lf 319495) (lf 319495)) (node (lf 7046832167) (lf 7896017206044386557996) (lf 7046832167) (lf 7046832167)) (node (lf 12175202411205714526218) (lf 7231790284410349322248) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584194605) (lf 1071939182068498454) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 102260621656075) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8855355988668131672116) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 7674701293364533772296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 7231979445490303877146) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879251) (lf 1117019160485757030) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120705079) (lf 8855473083357955145782) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769431) (lf 738667307118886924) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391789) (lf 7969849213937586257956) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 8265060162915189489688) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 963886874530332756) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 6493929535256949604372) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457383) (lf 8560226095687728234544) (lf 3457383) (lf 3457383)))) (node (node (node (lf 352267) (lf 819754091852234763) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 9150422824656682041388) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124496039062568972) (lf 8191029983444245594120) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913457) (lf 7969786155846221561878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 1035933474257109003) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 1116991671688183860) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972254741) (lf 8560199052099731406856) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640521278) (lf 1044926379994693664) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48930482233367) (lf 9150287705672744402968) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834534455804051498) (lf 1116994970223067194) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043093) (lf 7010510422517748121612) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522875) (lf 8781442903887011250214) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552459926) (lf 9150620972045170425880) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 15570862244) (lf 738671705165398036) (lf 15570862244) (lf 15570862244)) (node (lf 3187075) (lf 8560262132181328658494) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 810731505138958360) (lf 8781587036667273412678) (lf 1597573)) (node (lf 801734203301724323) (lf 819740900128636956) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1035945575395639430) (lf 999876090942701580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 7969786154746709934100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 1116991671687872523) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 9150666019036560490540) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 6493992579054663139336) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7969930271034297679894) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 1080980467862077524) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148162724) (lf 8486367065097252634678) (lf 12148162724) (lf 12148162724)) (node (lf 103367511432038939215151126) (lf 7969660049559096819724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 999906875724562464) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 9150395792063801491480) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 9150548936441364922432) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287405265141786) (lf 7453340366678639755276) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490125) (lf 8560262118987189125158) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 1035911486239457304) (lf 8781695132953935151192) (lf 9463472261)) (node (lf 127005875298467) (lf 8265105201110486532124) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159877) (lf 6493884492663606050824) (lf 7047159877) (lf 7047159877)) (node (lf 991337) (lf 8191327227616722354196) (lf 991337) (lf 991337))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 7527136372163099492404) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7674611221371986198536) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 8560027925209495666714) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 131948912263179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 963870381855916086) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 6051225687487578062860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477275) (lf 9150422813661565763608) (lf 33537319477275) (lf 33537319477275)) (node (lf 7084410014100092207262) (lf 8486466156383682871372) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025162959) (lf 8781559983183671934988) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473755) (lf 8560145030894435418160) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 401445) (lf 8855247897879028072492) (lf 401445) (lf 401445)) (node (lf 13758980291) (lf 8191020976244990836744) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 6494001593950499291158) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 1116994970222805003) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 8265096207105371308084) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 7305793433487435923464) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 7674728324857902694426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118209782145171) (lf 1117024657037197323) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362510361) (lf 7822284280641524072506) (lf 4362510361) (lf 4362510361)) (node (lf 66526426882073) (lf 855760899175350284) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309873) (lf 7969885242734605287460) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 7896161310237346398232) (lf 6375612447) (lf 6375612447)) (node (lf 12953567408) (lf 1008922871206723668) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401054597152) (lf 8559964871516177481748) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408241) (lf 8781623053369664536624) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1400971) (lf 864790088797028363) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 8265006130714777223212) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 6051225685288554807304) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 7305766419586253045782) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8855473082258443518004) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 8781587002582412951560) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3318163) (lf 882802288551657504) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 7822194189957278826520) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276715) (lf 7822338327135587500096) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043033) (lf 8560036924712169029644) (lf 136903762043033) (lf 136903762043033)) (node (lf 3309887) (lf 8560145025396877279270) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293661) (lf 6862963500321660567580) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931139) (lf 1035951066443415642) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616135) (lf 891794094777696276) (lf 61029942616135) (lf 61029942616135)) (node (lf 3416479) (lf 7969885260326791331908) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 864774700399067160) (lf 8560289158177139441734) (lf 1204363)) (node (lf 11611185315) (lf 9150404801462079504412) (lf 11611185315) (lf 11611185315)) (node (lf 5973270597) (lf 118755108257824) (lf 5973270597) (lf 5973270597)) (node (lf 1108013067185733798) (lf 7969849205141493235732) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 90119) (lf 864791193073483830) (lf 90119) (lf 90119)) (node (lf 96768634470540) (lf 7896026217641687826484) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 7969732104954111623176) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 8191327228716233981974) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 117653784674315) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 7896125297933001785398) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 6272568601973985820684) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 999907975236206624) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 7822239225953552613400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592311) (lf 1116998268757950528) (lf 4362592311) (lf 4362592311)) (node (lf 1745101) (lf 7305793435686459179020) (lf 1745101) (lf 1745101)) (node (lf 3424597) (lf 7305703380186586021930) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 1116976279532273688) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1116978477548650524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973352457) (lf 7674476113383164837896) (lf 5973352457) (lf 5973352457)) (node (lf 16712081641) (lf 792716001010778134) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433735) (lf 1080963973643681803) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 8265006135112823734324) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 7305703361494888349704) (lf 123709085573325) (lf 123709085573325)) (node (lf 974903) (lf 7674611231267590848538) (lf 974903) (lf 974903))) (node (node (lf 7822230220957885309060) (lf 1035951066443415563) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 9150548930943806783542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 7010456379322219577356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457315) (lf 8560036937906308562980) (lf 3457315) (lf 3457315))) (node (node (lf 10478020867438799962124) (lf 864774697379168280) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 864796144030826654) (lf 1080976068271882316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269340830) (lf 8781587004781436207116) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342687) (lf 7674737344151785357360) (lf 3342687) (lf 3342687)))) (node (node (node (lf 684626317392527492) (lf 864785690750451723) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046733833) (lf 7896026213243641315372) (lf 7046733833) (lf 7046733833)) (node (lf 44535388921925) (lf 6051207670890045292552) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 8191102048734865047574) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 963869282344288308) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586579) (lf 8191237149027105013768) (lf 6107586579) (lf 6107586579)) (node (lf 16712122584) (lf 7969930273233320935450) (lf 16712122584) (lf 16712122584))) (node (node (lf 7896026202252887867526) (lf 6862891440528599253016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120606745) (lf 8486367067296275890234) (lf 8120606745) (lf 8120606745)) (node (lf 8120901717) (lf 936825693675978764) (lf 8120901717) (lf 8120901717)) (node (lf 3424567) (lf 8560054953404329705510) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 963853889181499416) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (node (lf 15101272273) (lf 6125012668180596998164) (lf 15101272273) (lf 15101272273)) (node (lf 3424627) (lf 7969876249829001691198) (lf 3424627) (lf 3424627)))) (node (node (node (lf 80999653353768227677749252) (lf 954862082686615563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 7822338316140471222316) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 7969687068957837836296) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 8560145016600784257046) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 963882476215304203) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 7822257256844736544822) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 999895880608120864) (lf 3383707) (lf 3383707))) (node (node (lf 5972893705) (lf 8855211858086892765208) (lf 5972893705) (lf 5972893705)) (node (lf 104466155454634) (lf 8855355995265201438784) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930329) (lf 7453250294686092181516) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227975) (lf 7969876236634862157862) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 6715425576528734748700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295801989) (lf 1117024657037197402) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 1044916484389994516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539325) (lf 7969903274725300846660) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p36196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a049c073012508e602b82388483015c120423d80ae08f211dc057047508fe02b823e850701dc141505980ee416220ac0590829056e02a815a82c301540b0416380aa058a033c05300cd02460398090811f01cc047409580e602520afc05502bd057602a815ca09b01d482641a980ea06a20d3c075034d06b603a81ac882f016420b441980b21062209c05908251b6e36386daa1030f9c840504780ae411a3a8c7db0ea1452e8a581faa1cf00dc02990e6a317006401384148837016420d47778f7a1dda546c5ad15191e3e3bc878ea12700ec8494061807201828c4c0ed02ce05128c3c07503ce45e28c2c03b20e5460e0a681048e931a1c07182bd07aa0bba138c74904e11c4606e8710a303189c8504711806e41ba055c711015545fe57e835316c145f60719172a2f7039c24e80c8a2f3039c8bbc49f019145d62898bb2a2e7006c00a8062a22b44540415171941e0e7c510477d80de447a392c7250ef945be28585c4a233015c88c516da29607fa3f8c0e722d51e363f8878ca2d701dc15d80c8a21302ac8848146a2d30cc41e0516780ae0af4064516583b601b40788327223d458e05a82eea2c3012c0b58146a2bf0f8c2f5470b8e1602aa3bac7d30ee943e634382ea8e8b02ac3a281fe8de7003405590f90de51d2e3de874a8f0701540f5852502b906760ed806d03391ca63bc8782833b0e9c0ce87770f7a1ca288ad11501554576020829722b70834115470d8e1a02aa8acc2c10d11455e06f82e6a2ab082c115515381620b9a8a8c4db0b521642877c05721dd453e0f282bf0779453640287698fee1da28a5c71d0e75452631d86dca28f079416483bca0e3014c01c9070a233183c20c479980e6037c14c91188df31be43cc5145857a08e28a1c6e70fca1fdc3fa405f816202f402f514187360f5237ec6fd0f4543be15e90eea27f164489ec8050f671fdc3d947e78fd21f9a389c713015544ee3d787c910151e763fb879ca273049418c513783d20cfa89ac6bd0b5a1bba899c1e50781200e17c83a106e11fce3f986e69003200c40090d0a2632a4c2d78a90a25f1284064512d895a1702895c03900c91c5606e8714a25309bc3a4c0ab21f21d22893c03b00c944962ee853ca24708142fe82328e871f843a1512182d607ea88fc04d015644240a5476790061d9a88ec0c507811c0e3f88702a2371bbc82dc6e720b6200237fc6ff10021bba3fcc7f90dcd4466020808ea22f1fc43a451158e161fbc380471580e600dc04746f981561be438a470f8e1e02aa3bfc7e10efd444e1ef8513081144460789106a21f00ec835510d807641ba882d1050155017e01c805ea21744240555107a20e02aa38ec7e10e39442638e87e10e1d441e388908b02894416389875785b61bde37b8756a2070c64115510187ee17aa38dc7ef0e351c9e3e98726a1ff053484250fd83b2051287dc05300bd1c963f88724a1f31fc438650f583f602ac3a2d0f50e6d01860c08060835701d40d5471f8e3e1f4c3a2471783f6045439c87f10e2d1d1e37b8746a1ef0b2419f41af80ea03ec0d750f58fde1c2a879c0b3078143c602b82c921df082c11c50ed80ae0b24105823aa1d720243ecc6790df71bec3ec50e987364392873c0dd00c1439635986ed20a3414436b50e3802e00a411550e1807a41aa86fc0e305d50eee03a81ae87730eec06183b8a1bb159425c86312139436e2b786dea1b3084c35446fd8dfa1fb286bc1f50ba543560aa833ea1a71ad431586d6837b066c0de50d18d661bba867c1252171433636084070a2942e617d83188bab1b9c2ea90b90fe9432e36586dea19342ec2e950c7a10600aa862c6c90aee1b7a861c6bf0ddd430609290bf85fa0c6285ec5d121771e7485cc7f70f8542de17e87df825a0c62350c7df0d411cc6398879f8fd21e7a3d8c7b110061cb285ac63d21671b1c36e50b18f721f243b650af8f3642b640187b0a1571ec440187e28db718f436d50a98a2a429e3cd87a790061e9a3adc7e90eb5429617282df0191428e1628282a1431bac33b909f9002200c3ea509d8dae426e2e884d18fce1fa43e244c7898e02d426850998d5a151c26a84f0a12f004c0138400a12b083c1068384a127014c071805e80cb014c032453f87ce14fa848d09119e2109c6725091a11e33d42158ce28ee31fbc3b8508f887a1094674508d80b2105436684128f031e04845c7d30e3d422620a860b0d51421e17e8316a10b02ec060802aa107083c354508180b2128c209507f8d9216ea83ec4ad019141ee07c84eaa0f31b1c3705077804e0f9409e83150d5141d60798136a0e7014c838c0e300c541be0298062a0db0b04332453f80f2128c22d45398a7e1a8c29c447380f20f8c23945bf80b20f8420a45bb8b7e03142dd506b80a603940315069893e1702833c05301ca0182239c4730936116a832c49d0825418e27384e90d4e0c5c830c229044200aa82fc58f20bb1b9c3d8905b90061fca82cc2110505415e14590558dce1d443ed87faa0a71a9c35181e303ca0cf2828c7e3209f200c400504d820606a2825cb8b07222a22824c4e309ca00aa7f9c64f05ae19fa7f2cff31fca17f47ba504784220b0c12050458b52410e26d858ea07315342599038a0831934234503f8aa615945c8503d85ae193c14546d78d561b5a81dc4b509722f1a81cc4070889) (ReplayFast.packedGroup 6 0xf349075263a09e1baa930c57f0dc5497e25b90a0a4bb450449a525b8646397292cc4d50a8a13ca49ac4d51269432626a85450b5a4324279520f8a8a16b489a89518ba624fe3df880a926b151489a84f3124f1e7c40349158d4a0c62477c6cb23fd04fe07a81a6827304fc009813891a30e6c89a48b9844a0c5a41cc0f5035111ae2358935241e25440368071107223bc45c893f24321ee440588d1122a15bc493894da28244d2468c5ab0a8601c403692190f661f0c2e887b50f261e7c907895109ae13c446889270d9212e48ff894c91a3150c92c48b9a41e254449a883911de01b403885730af2249c48a86bd0b5e47a43dc880b22821bba41cc543241e2544036807124b624fc2bf85730af220e449389150d7a13542d791e90f6a1ee43c9880b0a2e1bbc0a0814307360e7445c88d10d960c0c19e525b8a86483c4a8806d00e216ac90c87b50f661e7c3c987c30ba617440fc88390afa15dc48a892709ae426492cc6bd083a145292bc2c5077d48f61c3923ca4ab0f9c20a52538d5a1bd2928c477098d493e37a86fb0cfd49360708092a497010c23d924787c6100291ac63f0bd9480631f86e2920b1e8c3e5446b88d624549078951246a24fc900859b0f6a24143cf83f1249548d60368071248e48d2925d099124e492636486dea48f24d43d987c30f6a1e7c2ac920f12a2135c2d584f10ba20fbc25c924688d7483c4a8806d00e201ac49a859f0b32241449f84b324321edc3ca846d08d619341f79247929a491631f85eaa48716ac2e9522ba09e48aa920c2fd070948fe2d78596a44f13543ce84f0a41f489c3f287b3241d48f61ce8372a477089418d523985fa0c6a91bc225063948d68f48934a457194c37552278d66489c49f8565245548ce0aa92318da21502917c6d1067948b62708508a44f1acc913922b8c6e1b5a147d055051d48a62f685eb00920f9420052278abe166448a522587f617c2911c6d102aa0cf2907d20f240224fa910c27d0709487e3ce85ad243b1f0c2e8521b8da205542b8853aa41f159449a806d00e216ac2c987b90f66202c3e1920f0ba548662d58592a42f01b403891e9242b135c909c7b524231e7c279520f8d661bbc1cd83c907aa23ba906c2c50779482e25b864d08d9482616b828ca40f1d443b5520582260702900c06d00e21664900520385c60f62900c93523d224528ffc63f0db947f617183d6a3f709f432351f98f7216528a1d1430dad47de13e837ea3eb09f48f9c2fd06fd47c617b8374a3df01c403584b708d947b6036806b072607dc0df51eb87de17aa8f4c4d70b2944ce162837b2265479e009822a80ff07ec8cd807ea3cb010c0484d85855a0ae46c24feb9fa20aac7f551e3809a144c3f4878102954786018804d019a47743ed91df8e361c028eec1bb00fd476e15583cb074d1dde15583cb0e261ddc1d351d9a3b23f0421c8fb8a3b3108c2168fbc806f00dc04851d783c603ec0d351d5864605128e9c07f233607f28e8c10105fa069a8e7c0e3239b00f483751cb82b6058c2928192a393034401a84670105471e17580c7099547160718066a387059403351c18b46024a1f4c3e90d5146fe8488400a37b127420a51bb857e0b9a8dcc4ab082946de17d8316a36b122c38551b380aa07a406451b183d6056a008c01120dd46be00890faa35b0b0434182eaa357031c26451a98d0e133a8d3c3ad0191469615f81ed22f11c660f68718a34704dc09f80f7062d468632e80c8a33f03cc0b1519d83fa02048cdc7030e714666256917aa32f0f84209507d866a0cb43544719859a41f208ac07f022a1c643825195864a43f28c9c2f706dd46462e781fc828f051c006d08b0019463e24e84c8a31b0f8420051898a26052a8bdc2cd0cc9440e01280132205459605883c0a2c312ac2df510381fa440a891c1e9222b03cc0ad511381c211fc049509187ca1aa2847d05b0dd542263e590778f7e1742820c03b21f540f60b590fc86830574368833a86730ce435283408fff01ac88a47fd80b242223fdc04720ed1fde01c90fa8feb0ad48b247ef80a2448a3f4c49122251f8631190908fb7074c8c4406380b2018a3e9c05922f51f3e0e991608f9b10fc847408380d6020a137c06f04dd067e036819e834301b40d0407f80d601fa227c071089d102602884088467013c119414b809a052a0a3c04d028d05260268148828b01340a2444d80e21132040c06b0101021603580848f9312dc82043138d5e0c4a27ac6ad09e913de35684f689e71ab4279427380de09ca228c07108a113c635684f08f8f0e4481e406180aa0182350c7e90d411eae3f487cc8f271fa43d547878fd21e1a3afc7e90ebd1cfe3fb873e8f171fdc3c9474f8fee1d3a397c7f70e5d179e3f085e68ec71f843b147198fc21c62385c7ef0e151dee3f7878a8edf1dec3b7475d8ef61d723aac77b0ea91cd63bd87348f7f1f243e347b98f921ee23d7c7c90f5d1e8e3e487a28f2f1f243cb47338f921cca104c7db04111ef63ed87ce8f2b1f6c3ca47898fb61e223bcc7790f7d1d963de87648e7b1f4c39e46e78ffe1b9a3e5c7fd0dcd1cfe3fa86e68deb1fec37345e78f96179a104c73f0411003637a800c83b70db40ed82b1074d43f6078804d21f9446624e9118a28b015c8a250db8d92436a851c0772145419602c906488b701e422d409780e6)) (q (ReplayFast.packedGroup 6 0x4d0c2b780c1017a015402985c318dd39661a888b29b9b4d7c2fb935502ca17dc02b8055003a00640079365086a05dc0b88dcd1cb204dc2d18400a6cb015c029805526c731840b68c84a6c30164029935d203e1104673535f8bee014c36e93451d224d76214842719f93a4602c805500a6339c0b88e90a6b71b2436e5351821e13da41dc833097220ea9a1d3510bee0164029934319f210a480c535989aa13c29abc6cb265d4d462fb934326a201640298251084a339a9aac63b0c7e46a425c88bd0462252a9a9cf3704b23d929a4c6c926914d4602c805700a6109421f8caaa69f15642a38920a69b227c16c88bca697090c1238cc2a693016402a84e10a794d1e455823112494d1606080bd0d92170a8d4c8b3046224f27c7c05900aa014c67c8c6f0a1e339a2fbc5f700b2015c02a8053268614e47c78cf918de32c467383250a1e432c4554f8f8bee4d0c37180c1015e015c12882611f1e46a47b55343818202f492485c2a67f05cc62e45f7906e17da992cdcb264a05d499dc16d18894c9602a8dcb00a640c662e81691891372e0bd817702e2372a74cc2330e3e052a41bc0c1017a17022fbce990bee030405788370b3e132241bc05500a620da74cc5f702ca160c36486dd018202bc9929328906f3a640b88cf28bef20dc2fb8543206215dc41986bb0ba21f0482786eb0caa18fc41d50318bee20dc05e80c10b8618fc2fa80c1017e02bc02c8057099e19947c790130bfa40c241bc5f7267618ec41b533b8bee030405e80af00ae014c2bb85c30c7e133c67982511f1d4c9631f84ce8bef17dc99d5263a4c61f022fbc5770afa150c99c90b30bee4c9445b45f7a1664ce405e80c10aee170c2a180bf00ae01549a0933f077e39f49a186c3080e17da9a1c39f11d94cfe05e80c10aee170c9a085430dba1b1c99f83d48bef02f406085c300ae248449285d10f82413c37585fd0bee3e6a99fc39b2686101c99f8920a6874cfc49e534180b2015c02a8e91064a3e1299fc6b1267b41dc377533b8a8620cc99c8819267a0f541cd933aa67b20644198543103e0e7c99dd0c320ef41dc40553398d961b7299bcc85049e321a774c25504ca3ba2427c29305cd203e427880ea66b386c62682551c094cce11285f0a6634cc41a8834710294cc640c835b10d94cbe02b805505f60cfa996d32d06c20d6c43a532d902a0d5440f532980aa014c994932b98d605b4646532982f605c4723532780b2015c31784071f0d4c9645988ab263e22a2991c05900ae187a990c0572642098412d8f32a643015c0298ca504ae3252664c25119914c7e26a90cd0ba21e9c3e0531d8c8618628edc1d523b54c6e1818380a63300f40325317802e007401180292092142298ad08508294c4e307929ca6233c041268eeea2d30b248b4530f88f64c361f1845aa1eb07541e490f4a617436411c51c1a382023a0d0c58d03414c260ec80f102954c1e0ef80ed02d24752982c0f7002a0bfc09a5303855e08ca980c0ff0a5e058a43ed1d10635209602a80530315203e407882502262052427c87d1086043c427487d821a042c43e52ff80ae08ec01080c892e725cc03e895c8f631ec40df52fd89c24bee36886a8a5f31acc36b52f587324bd2923c5ed0bd6012492352f784ee191a97ac65100fa4bce37a879508e14bc63688536a5df0c04090831aa5db16ac2c752eb811a0a7a974c043012d4b9e1e982cf0cf14b960398077044a0a82971c57d0dbd4b861918f34a5bf1e6c96ec7a70a2d3a0674083211cc54b6e08692bea5b312d433b52d7a5ae34ac22f8d24a5af11842318e869cfb39f41928f74a5ab12dc84452d385d60f62968d27b0ba54b3e2b99248a59b413c37652cb8cb61a2a964c07900ee1922963cdef036a3412962c6e70e6a0702961c55d2583135c27952bf89aa152c27952bb8d8a050c2a5810d0a2e429c27952b38eba1e92451ce1f1146007c05b815b02c64acc95d52bd8c7e1b82959d0c525654aee00f80b702b6058c86288c6a5531bd437d86768fb31f6437a505ba0b61bb2451ce1f11454a9e37a86fb0cf5228e1a988a29d5737cc75548a386c6228a70fc0b701720f041ea4d9b9c3e06e46cd4df3a54e37cc0dc8d569d574aa475552b9863a4ade8c283d8a56b16ac2c852b3869623ea958c6fd09e54abe0dd81b31a8d02ee05d80ad099d4ab637d86f4a42348443fc52ab920a13c2954cde3037634fa953c1b3036a34326b0c1b91ac14a96161821104754a8e15e929ca543010c04946978d2e1a7428a4215842a1aa294fc7b30f86174a94ec20b04754a6e2e180b109994a661f284e108014a5e0789108892301c4248870aa52b04a418e5293a52617242e78f16a52740242e68f14a523037c14a8092a51f1aec376528d89561062945c2bb05264a261068282a50f009c9389049026d331e9438cc704a23db2943c26304960984659480190021f8a940c05525014a1693c80c900ea0e12941c6fb0fd54a0602c8538a4ff10fc21a8e88a4fb011409d527b8f7e1f2a93cc077058a032293bc0ed01e2340293ac101077544260269108a4e7012401552718d9e1aa2044c2e101120a7a937c0c7016a45ce8b9823aa4db078c07d8162a4d7148c934c4a9083149562519254a217074c885814885e307941bd82c5076d0ba617880b305d1499e1d4830306fd499615f83c0a41f) (q (ReplayFast.packedGroup 6 0x11aaa27c113242d513695285fd1a71512e3638620a8931b34310544783ee3cb29f7c6bd0b5e446a268c0c5077d0d3e2e984d10dad0d261a793ef11ee0d2444f5445858a510e0f283bca43b1ecc90e544186aa2eaaa1fd0c515c150f601283baa877139c01554398d7e0e7c376543786c62b0aa1ad3ed09e150ce3668536a86342c48f4542f8aea14daa16c6310dad189632a862521c950ae19e942983c603ec0d45427872e0e3c5175425941a0e4c5625423873606541c054138c76504aa10c63b0bd5507e25c927aa83b150c9245417a816135c3da879f282d506e31d90b2a8331aec32a86eaa82f1564279541581ce0bbaa09c6c70c3150461aa8ba2a81f0d541a38b18979f16ac2d68bcea81b0eb41e9540b89ae4bb2855cabd15722afc562855b89ae4bb42ad90ab25f150262788515280f10742e854058ab2151c570540380560c2c3f0c4e90d511f363f087cca15f135c85791e8a8030d4c55153ffa5da42be85784f0a7fb16bc5f653fb81e60cfa9fcc4e902ae48c29fbd0ad0f814fd6253868ca74b4e940c851f1871247c29f9c36713214fc617082a2a7df0d641a288c2a7db1e8c3f692f8a7d70ff49f4c2270be14f9e522811317c94f9635586ad15b94f8e32a928e94470e241cb8a22a217013488553e18bf641429efc29307a14f764de840713854f6e0fb927aa7b31cfc3f292f8a7af0d4c4c15365a6ca2aac1c68a02a7ab4f541cb838f144d4f56502839315714f4e8378188a7a303d409e53cf86721b4a9e6c3a110064f2e8a686eca6230e241cb838f14414b16356839702264b126fec5ad20a113be2a193110b92173c94984ef1bf94c4698890030b963c4a1a7c875112a0d3c436536587260e1c500531189de38cc2e58df8a3a703348e951cb83d6472a8cec0cd23393ba67749310a537127c94d51e383c2478a9b0c4af26c106f61c681bca14f10bc8535363a6c64d920d0c1dd03414aee26a92baa1f3039c87c51dd8062477291fc4db247d47be32691ee8fdf0acc3f747e980a21fa29e4c1e727314f1e0f381a8a78b166441b537580624dd28b4c1e922d14f0e1cf90c28fb701343ed406381c6018a9e0c38927814d260f39352a0b315bc9a44fa38586416265bcfa51f46108c65b53c180da01bc8f853bf871e0e5442f53bd8d5e0e2437a53bb859e0f5a9dcc06d00e2134c2ca8932a76f0c0c19d53b58cfe4ece16783d8a7631e5c3ee53af857a08fa9d6c20b04794eae22d8648a7531a9c19f5155807645529d3c2fd07014e960b0919f03254e8e0708094a74312b4981c1ed0b813b5610293029d6b011409e4d9b86ca0d644c24d61872e0e6452c4d499b363b52622cd491ac23ad20bccdcb18da05a462a41739b9605cc0bc8c44a73f039c2f0536188524dea8a5c6cf0c311f868a587e0a64b038c17747cda29633d43e68cfaa2974d8499240dd82da03c40da80cd229500de06e8036a0a31acc82886eaa73b0f84832539b870a0f029bbc60723714d4e08183baa3ab4d4c1269376a297074c1e4914b23a94e6625285c0a72f115c322539583d20efa9c9c27d05394e4615e823aa71f152c2a8855717bd4e360338065016a4e2e00b8412a7134e24489854f12194e262ad854912414e1e057800f23814dbe02a936f084610a47435385883a33ca9c1c4d709e14676018919ca4f749ec2eb53818bba16f29bfc22b0be101fe066807e8f031e04204537d89d61aa26a4c1bb0366352241bc05500b220dc29c5379803a003c2409378a6f74dec21a843b20294dee7fa84411ff54de62808400a6ef091c7a253758376033404043438da20d0a9b9c01d001e16649af519d837646729b8cc89191a1074645536f80aa014c633936d883a31aa853c427214d1be600c800f027a15ec09a44bd8df212f29b5c6fd0dad4da635386a50a814d9e215843719ad4d969b28ff708863fea9b2c4390876406a9b1c423085e10b48055361885a10a4217902aa6bf166c200535599d2107c6705345883e32fa676c16f03a607fa231cced08c630fa9a1cf1108523c4a992d325087e110480d5325a022110c80a52978fca1e7427b50a78842336a757c0090811311e6238eaf0372356a623c1bb0366350a618c6b30dd524a60ec9296922f02f400c85a30351229609e8188907720ec6248c2d036a311a41dc83b186206e463a483b837606cc617463d80b201540298c71084e31a22fbc107031113d631e93430bee13d42be883b0c7e22942fb44f58bee13d4452c6dd268a4d8227ac63f0c764c94083863d268617dc41d8577114a13d448984b9122d13d69a185430bee24a425c84f4914b4d0c2fb863f0c7a20ec2bb84351149252e26a90cc89eb248449e84d5219a429c27a49299282252c49484d5219a4d1e8539258a64b015402981890c7a17dc31f883a9d23091465048a58bee030405e805900a610742e18ce68c7b4d0c06080bd00b2015c02a935f0db218f419f86a7114a17042a04e5980b2396421484351c41396602c8053189f314420e8c4e9b9b01540299324914b05944528583268522969a185f7018202f42b785c31d2201540298429083a31bc66f81690a0a315a31ed3430bee016402a8dcd0c7a10a421a817702e2374c2828e828c7b015c02a805326c64d0c6e6856f26be17dc72c84b3097218f49a3859f11494d1e0a193548c7b24a431e9346a6ab) (ReplayFast.packedGroup 6 0x2beaae1d5bd04fa191c32484a708b60f8c1f585f10bd60894a8d9451803a09f4181945124e20dfc1d9917b250a1a0c043829eaa370d74a8d55c18346072406482c1053d56f62d195bcab7f2fec5f58bc117fe16b435e925f8c9a497aadec27d0c92191c25395bd00f2116c00e91a70706068c06482dd07a137f65de8dfd1765469e1d591a6ab7b021c170829eab6b56d42b08547137956d65c185551375158eade8b8c8aaf155c2a485570ac626f22abcb830aae26eaad9d5b50ac256caadecb970a96271aaddc55f0ad6275aadcc553170556de366861aab6b2f542aa89dcab67151c4f255b19d0e319c2148e82a36314f48d8853697e71aec5f955af958a0d844cb55ad816602c41df55ab8d4a1b7aad4c3e1082d569e26084c52509569615f83beab471b3c30d55a189ae13545c7554baa961fcaacfc6bd2b261baaacec6bd0d7e2cfaa61c4db298544fe35e85af09b644fc375559b816a1712accc57f0dbd130e26b84db17a912fe26184bf01910676077819cab2f0d9443a55958aa62b82ac9d13b0a2d564634f8590a847135c3f287e30f66413ca118590ab1f050419c52dda5ba1f8aac6c4210a290bd617a86bf0d41562e1bd83d4a1ab1b4486a558989ce5282ac3c5ab256a44f4861477b8ef61c02145c269051556163d387e2a9871b140a194c2ab07100c30c54c3a9861642ac0d2cd0fa955fe1cd94b8aafb15bc37054b98d7a136c2d7913f0ddd52aea5c94aaaaf716bc91f913d278555e62d78bb492a325443775577951a0e54a7c55758d321642931d2630ba555ce2d585ad17d12a362d58a8caae31af435f8a9eaadf16ac2d689dea9a716aca6954e586aa5392ab6c351130d530ea6185168b7b12942de556b805213aaab4c54309e5559e29d853d09521702ab2c3f120023ffc2308da2aac712d4234556185964c2aa97d52f0bd5557e06284c8aabb139c830555b86ce26e2a9dd53b0ba14a9e0b385d285af0b5c1c892a6aab30b5433c5557a5064be2aaac4e70d51554e0e38318aaa32f8c31c8be4aa9f0f2488d47d985ae1f62aa6d05d2a4d552e8568590aa93151c2b089e0aa8f15342b389d6aa8b04bc114831aa43f156490f9098aa874304aa0c6dd0dc61b242c1553f8b5654f61f884b30ab242f49c1553b8f7e1f7292bc38524ae0e02a9cc2d10cf154de32a8678aa6b024c06f83d8a6d71adc9b59098aa670fc484c52c3821e4b0aa98c353153554be024822aaa5b16ac90e92ecaa5715641f884b309e211a43ca87a0aa531f14a54552789ae1642a92c1550685548e00a80290801548634c92aaa56b135c95a551f87ee17c2a59d4b3158a0e4452c551d8ac25432a8dc35306c62a62a8cc4b9072a537aa8bc559169954562b28b86aa272fec26b8bdeaa23544457a855915b954462b2855f15ad543e2af8b2ea9c70d1ca71417382e605e2a86c9ed0ab22772a83c4d525555416a8385590aca5412a85d02b1e5e1734819550986120dfa9c7d5070ab215944ee938f17a9541ea84855f2a0d54265e8855317bd541e2a38bf0aa0b15345ea550382ba0ce2a80c4c715c22b2c5798aa313222bc40a184b5080e3a32a7fd1510b52487235cc6b90d6e2a7aa7ec5d127ee164aa7dc5670a9a2632a7cc5ad0b562b7aa7bc4b30ced514ea298ac4a9eb12dca6e54f38576037c17554f18c6e4be2a77c381070601dc18454ed80ea01dc1c154eb8ad6154c4f054e9816a16f2a73cf0b1fce17347f6430986120c2c01554e586b60d1c4cd54e386aa2c6aa5cc38f297153862be86e2a9bf0b5492754dd8b5248748225111809a4442a6dc4b30aca1742a6cc63b20f1535e31d86e0a9ab16b42a790771861534e2d68b8ea7634ec433b54d18b5e2e42a67c61f0c3653362558412a99716b42a790508c63159431853ff89ae4ffa9ecc6230bdd18c631893d8a99316b486b54c787520f52a62c51529871e4c3da54c1807e023aa5fd0032026108c67954bd8b56446a468d04f11a152ee1ca8a78a9730e5453b54b7857a1a2aa5ac39513f952ce1c7839514f952c601f80df011d52be2d785ab17e1523e181948f01ea0e12a56cac107222952a55ca5307222afaa54c4b30ba1529e18192fca2871aac8a1442b887a10dc2158ff4a94b041c0e054a38c7217aaa50c6cd0d51508ea1190d0a93f0c0c36586a8a137426c97c549d89ae526e26a8beaa9330fc48575469a8d227cc1c88a02a92f0e3c1cb839513f1525626b92aaa9270fc4955549186aa2e7aa47c303070a51440d4548d8d921aa2a45c5432865522600a9144a90f16b437554858d960ceaa41c231080e3d928acd1590d2150263df87af0f461af426a85ad28115206181947f8d9e0cfaa3ec5770d921b82a3dc63f26b54af636492bca5571ab495554798da2055429d547786b625d2a3ad0a507b151ce0208096a8e31354279546f87d61aa2a36c63f0d111a3e31c945d0c3a1a3c8a590eea6ff00a400b937ea8d7039c173546987320e4c525546786060ea41c041c38dce01f439a81c2851f01f4147446f80fa1f2c3cb846ea6ff0f8c9bf5465880217c2a31c35d170151861ae8ba4a8bf48c497881550b15517631c85eca8b72b441b18ab6a7eb126c9fa4905920a13daa2cc30324e1515e2d692d0a8ab3f9c7f1841d1fbd514e1a58aa8a8a30c0c1da837ea89b01ac0368d4d1a86504c036806b289a)))) (q (q (ReplayFast.packedGroup 6 0x1674064802b07ca0fe484882f3286e0d8456493230b0254140c9946313da26dcad7956f071244daa31c35d28c52b269d08ac8a86f502ca3094370b4e4c8ca69543786ba5742991c15924612dbe5b58b6f16ca54f45b95137873a0dbc8a686f096d32e7c2d58ba496cf2d9c2d78b68a04709dc15182ef0ef702c45aa4759823e0c74a2944658ebe201a227d5bd1755047e0f7827b04ee514411282970eb21deca0d945103de09dc13d8225052e1d643bd859d2516089c32186530cca08ec05a80c5094212b490684cd089e047c08b940f29ca43ec36485a308ca331e6638b7984ce098c1298ca4899b1b2c5bc444f83de0a5c0e681ef28a209dc33280c5241a12ac25684a1016a09ec11d8225052e1d643bd859d2516089c321865303620654080810301f61aa436485a10b46113c9e994e4889f089422784658c4617a4232444f844a408c89b93230c520a14266844e8ef7514c3bd866504760314906833901e603ec0e6540f81ee03e43545323954a2b6457595c115e144de5538af315b65704576502795f218a457d4fc98d665672227cfc31f920f7c22744cd8772089481182d90999408e55d913f15792df631d86c70c3d2de6183833a8ef70c1c938810301f207323acc1ef28a2089c112864304f609dc03b875916fa2de4015877b26452de6a2881ef00ee09dc13d86430eb22df42f58225226e184c36e8b7920460d5431a95c6a04718d4a1b4b79a8a207bc03b82770c8608943ac827b16fa17ac89b86130dba2de2227cfc31f9e36447e4848f01a2113a5bcc1ef0c865144945829700ee09dc13d875916fa17ac1f083f707ca408c3298225226e184c9859091065e0cac1fc8b79246214f42d385430b3a4144813946106aa5742813c225286e2bd4ae284b91f9d2de65bc859d0b752de62ce85812a0a3fbc7ea901b206640ac8138dc31d420f1c230851316f144de1f0861f0ef71b1c3679452889f1184042c44f0ef602125bec227044a17a431d86090c0a181c5be94e30055408e2ce84c696fb0fb43539453067644dc1de4b55877607323acc1ef052e51449458227044a190c13d82770ca6199411d80b5018a12842569085095648343ac85eb07ee0f941fc906f077616748118b5524664ce42c087cc96ab089c05a906f0b3a331c5aa940f06aa0d1c5be4b55844a18d4ae74759818a08942f483ed0b461a8c35384e309ce167419d862302c611941aa875929a62d54a6883a11cf953465868b0f2a7a2c4a5aacb5b16aa54f45ab4759ab9a53443ac5023827607327f4c5a92a791196ae595712816573ca7c84b91b76408c7f490a108ca0e7c54d41ef8c92129c0f785eb07c63eb2a71d5c328a5516e316893ca1570d4c44f4fad8b46116a5bec629162d1d663578b1516ba2e8c5be86bf07420e24326911a899b08945598af7154e0e741188f7683df07bc14e868329c507be311859d0c92129c03c844b0ca65144112821f0bd207bca1094a30cc6182430286070b42168c22d802707d61aa418684cd215651442d1864908961d641de80b105de0a7c03d945a8eb31abca2882250b46192422d8027043e0fac354830d05e6131c2d082190896516ca30833900f60a7c17780b107760734083927d03063eb4a82835d29ce510427783c50eb20c4a266c653099a42ae9d085c1159307ac19c44cda156544426395c9053e133404395cf073646cc56490e5246253d2ae4d511098e0a6417780b10776073493e8fad0b025724a7a9463a0a253e4a084fad82aa1502266c4c71f5907be2f4821f044a188c2ce8649094e01e43299451099a199411d863f0d021a0c92a85a3053e16840e481cb010e1c4422d801d07d603240f783b903da46cc91885812a0a062ca3141ef83de07ac19c9452aba32e045cf953d171907be0f7945302b205442c0950528c7518ca30835d06aa13baa31d4112b5e53e482853b18b563f365ec9405178113be5c09405171913362ce8649094e194c05980c30cbe0b04166829f00f64bac26685e9044a188c324844b28a217042d081cb1f5a2dec1aa8fcd276213ba7e6d5d116fd3eb6a0595cf15923eb425c85ab05b23f32a2dd45b28c20d54ae393b128c5571e1ae8baaa8c30d54a30545b844a5044a1b93b128b550de112943715f5504657a8363157d2deea0883552b8e2df2277cb7716f612e426b84ef2a5957465c5953f1739571e32686af16ba2e1c25a838907e24bca9d8c4b70c9a4ec490554058966571a7d6cab115ae2b2c1ce82d907e23eb2564cae91592501456a55cf95da2bcc56d953f159d502e55f8abd156e54fc55c540589720b641f88fba8ebb2b5c57084d7280a16bcacf47598eb21d7485686e70c9a2f1c5e0940b1761156e5ae8b5b0ab62d5a614cc29249d570e02a80bd077a0ce2adecb97170212d435e8b812b7a2e7aa1bc225286d56f62d7864d2141538e150829d010e0b041775453aa36514aa28c5a32b7a09f43238649094e116cae183e307d617c42f5822528a2538c31f9452ab972bc456b8aa31596572c57955cd97ee2fe45a08bd7177a572e11883f1096a3df2ae4cae915922bb456a84b92b8f0fc42ac9000a9eb2b445738afb29ea2bd2a71c27d0c8e192425385a308b60fac1f185eb28a217c4112801d2b8656f403c94e32842514aae0c39f2b0d538e332917b016657041c15453a9c6514aae2cac505b2) (ReplayFast.packedGroup 6 0x156c82890e50742578277fceff06c654541c895e30b56544e5ef8bc70ca20fc4a8992aaabc70d2c5a34fed8052115caec4b6f96de0e747f655e1962616ac58a55df99823eec2118fbeab931084672549b8986526c5ec540b889e17c48acc29703dd444ea05835d0df9113e2d0924b089e158e32d8644889f158c227915905fa444c2f481cb063545662b1859d089e492c322865d00861c445b186230b7e168c8e081c9080202c41f285c12bbe424492b83810d623d44978839b22b2541489b95c929e9577e1819452889f16740468087089e17b414c950d8d225434345444f8ac617a4843862300860234200859d07de514c18190910da25414ae8844f06aa1bf28acc1cb0325444e8899158ab834184ad795c0abbb1b3ca08d4e70d51408e8119410a2b31a448ac9156abb70f84ad755d9ab7a1912aebcfff1dfd53ae2b294eaabab2b9cae9c355172d574697c87e50f3a573427884d52b9f0d8c1ae8abaab9b0d741b18ab8ab972e341ce8b6aab931b5c3f1904f0dde0d8ca6955c7867e03fc35455c3816602c41de55c1823a0c6280fd01f26ba40baa92c5812a4a162aadfc6d10fc156f632495b58cbe0a0a5b1c64922b617b22b1cb630ac556be17f83010055539e18294e6ab3b015c05f95c2a227010c889556f952a1564545554783d60642295c52b2a3b14843544dfd829a062a2b1cdfd0c8a192432f85a30ac5545654a85ab1525158e14180290086158a0f7c1ef0c8d543625084c8a9cf0c1c01554e3893e1322a3ccfb719aa09347bb5461997e144c6315437859608eaa08cb6107422c6a9bcc5ad17d5279e5e789e6a6475474a86856717bd4bbe1ce83870dde45341b95193a5de0c6c17f802aa26f5184a084fff8b5616b4a7c835917d537f6046807b0c8a2d8e2d0924a8ac7168420045578aae158a042c6d109d20c1c354407b80f6196c0f7827b04ee514404292350c7e4a2c2f5869104762d8a6cdc5590a9a2b4a5b3c4db0b5e4332042c5a100f6196c0f7827b04ee514404285eb0bda08ec5b34bfdaa220d643ae4b67a5161a445b1d0e1198d113e5688af515ba2bbc227953c8dfb1bf45d24ac9820e44dc27b879b209e2dec5fe408580f6197432d81ef0c8609ec13b826928a206c414286230d021a0c11d859d26f22b2415182250bd20214277d51106aa1d72042c653010a2d8ca05835d09dd2d8ea7a8d9b21c90216042865316c613bc329905128a6169ca05932329a651825b1cb6329ce0e741c38bfd100a1da48c98ad115ea501456e4b63a0a24be487287e307360e748278b632796551a277c4ef17492d8e8288b672aca37f42d58b62810b368c8008fbd1ffe033c2308487010a0f6c1ef91b91fed4c8e0aa94790a72139c20a4343a74217042dd81eb06852b262ce862300ee021c04582970e22072c2f894650b7e00741f280c9063a194c0c98ac9286e5414a88932329c950de0c9945329ea50dc97894e295932b24a29537980f616740f7827704f6196c11d86830c4609a432994510a8616042c5937905460894a8a94530da205549e5833f07360bcc8728bfd29ce20143b4836f070e0e24a0554e7a9ce2daaaa3d439073a2c142d58b02aa2b08eca2993cb0736510c87281cd020e2ff4402879d09ee540689b8b8c97fb1bc49478bfd0b56300aa73c3f116c94de603d859d0b16160432e81ef04ee01dc04382970e22072c2f893790192054c0c454e3a0a243941ac94f9073a2ac29e5c15506713ed6092831c9eeb1a9c19d4f518b1648cc2c04f4b873a0e1c9e5837296030e741cf8b009e1b545c59a475d8eba2e342ac8ba48ebb157ca8a46fd96d25742227caef0b5e2b9a08fc98f0b5e263203dc1ef04f609dc3299451023e17c42f685a3089e18ec332823b016a031425684ab05de4834151808b0dfa1c4403d859d210a072c3ae4bd7a9ce2dee1e383c91df91d761fc80c50c761d745bd815b063a2f5a70cc39d070e0dba5ebc30d21221b24a728f0d29f254025bdcb7b21220c741864b7b8d921b640b1818e8ebb0fe41f286cb21220bec3ae8bd71dfe0d845eb8e190b562dec4c84e1986aa263a5ebd40b16f62f5c2d5835b137d2f5e1ad89b9137654f44df49e797a216bc5eb49e1aade279c2d789e099a71564aa3475da4660ce40a08cd30eba502ca698b7a99a738647a583c719a63d441238f749e973d2c1228f6a8ebb0d54a7c875d15d13c3670c8eff9dfe0f1c1e78f0c9dff3ed41e48efe9c33502c70c824b04ae3cf270cce1906223d2a227c11f0b4617c437e844e8eb31b4c35446fd8b42425a227c44f023e17b431185f107de194ca2886410eb2181c302810728a6049418b813128c61a9c37e444f83de047c2f685a30be209ec03b94e3089d53d6ad7835506b6271a6cdc39d1b35538e18380130032190484b904924e1518ea3194d186960d844d5546396360d444e346fd86c61bf42a191b12b691bf687292f90dfa13dc5abcb5707422c3a227c11f0be21d6402385ed03de01dc13b827b0c82181430486070cc2188c32994512b8600ac1fb83e507f2424417d813b0b3a113a89bc35515b9113e13b81cb05460bbc058920d0b820ce491981832a0a518c22795bf295e3cb41e48feca0470e7c1ce8b0a8eb3047c2f681ef00ee09dc13d85f10c82181430486070cc2188c134865328a2408c046808701161c443ac90b92b86)) (q (ReplayFast.packedGroup 6 0x17b418e86830262544c3224fff8d9e4124a08407b8b4201ea5b7c21f0bd901ee2d1807b0c7213be923856280f7168c1a1844f09de0a7c95296272502514c1a1844f053e57c42ce911300f644dc9fa868d17ae48342e093cb2bad13beb1392812be2514c1a1859d2226585c89b84ef03de09ec92a92472516188c2f883ef261a0314252920d295e57442c08fff16dd589ea288342ac4b011c09d5623860e0eeaa57d45f0d4e57d29bcd4af26f22feab10c0af018213220d2c02b034a53bab0fc4e707d9587618190d4aaab1b44aaa561b95ae4e0c574561780f61912b09c5ad2111570611495c0ac17151c5cb560786aa2b42b00c35d156d57fea488aeeabf308acafbc20b21a957a61ae8abcabcf0d8c5c755bd85f649c2adcc65f1fda1a32adbc387149155962af95b8aabf196c32355458d361bba3f0c6cd0fc154d6af295bcaa5f01d403b8384a87b50f414155138be2011ca89552580f2581aa8ac1ed0701544eb009464aa1b0e741b854f5893e170aa68c0af017e0b9a9d8c61d2b6e4202942c0c72c253fb615d8b798582191a5aad45d0cb62b2694586468ab7491c32244c385760a0a1a1cb79250a088456484c3250216742d185a1089e4fd496595e52c0a491c22d83eb0c4653d434083430a8654143ae92fb06c653440928b55039a078c0c64343844250dc32985a308b6007403c844b0b3a16847f6855b05f6433c1a1858b2c161bf4a8993b103f23cb22adc44b0b4616742d083b928c6156c09293c903993fb62d1859d0b42414487285a70736156c17d90cf2aba3fb2a7ac68d0c8e13240598282a50b2de456485a1089e57fa5ebc0b12abd2de656484c30b4654bc2d08ac90986168c9fa95352b792b2626192810b3a168c2d0844f27ea4b2c56482fd2a8a421c85f913900ca071c08e858b07020e141cd807704fe4a945eb83b50b824a1425784c9015e55740ae833f0d622de4a8294f50dfa544cafb880b0f7e17442eb81f913c153d6af392f8a50b01dc1cd93f50d221a3407486230bd2194c321927923660164af490e5123255944844bd7873656b4a8684c90c461a343298bd72a2a1d725ebd0e528c52b2626193f50b46113cafc953504fe19145b18681250a16742d0928109de168c2d0859d0be20fbc26193f52a6a19145b186812c2e0c0c96595f9254a0d0c311865305024a042279113226e2f5c1cd837b21ca0734a7a8ac92bea16025ebd52517ad554e0f1815ca50b4a14aa9804503460732b0bd28128a52d8e2f68b632c1301242f55553abf201dc942800f007603a406452cb8c724b2a5aad139024a0c045aa51538186454a261d5530b42130c2d19608ac2b570c8dd5553a502168cb0a44c3a50216742d185a12c2a4614b0e858b2aa60e6c15f82e7015a02bc05a95ad01ce586c18192852aba42fcae08107038e0e1426186450cb61a0c94687cc8987168494085a3248e0f8c32183eb0c4618e435486b10b3a1684a82858b0986579c36b5553a502168cb0a961705760b9c05a961b22b60bf4aa993a6ac3b4a042d196152c3a0afc17380b52b5a586c8679284ac3b4a042d196152c2e0aec17380b52c3643048ad561b802e012422d85eb2c331a0c3225617a3e657e2b0ac5f10bda1a0c322864707c60aec22d9613816a0b9a940c59d0b424a02a97d5e527ea54d2107c20f2a5d58461a895fb86b62aa29fac65d27ea1912940d2032502168cafd960907b1583e1f087ccac1b078c07d815aac17162c4f689dd280a2752b04d28b2bca191c3419246ab1707941dd5285a2b657e28f3c02523cd4a0690185a32bf658242c5958b05fa4a1432486450cb6197485f81c707aa0f64a3383ad27420b94341916b250248a43ac52858b4642fc08e83d507b20eac1d682e5250a0074060845aa50b01e417e906108b24a12b04d0c12b17168cafd844f2bf2456c022958b0399581e1f1802aac0b0f8cb01d3f508b557ee22792a12bf6421caff560187c617c2affc5a32b7a17c41f1909728ca116c09795feabf7168c22792a107aa0f64b0095fb2b7b56f432256018b4657e42f885ed06f61a0c32281cd26fe011ca324a6d872a0e2453655ff818a2d52aded5bd2bfb00540149464abf74dfcafc946508b600540638282abf3191c324865d2a6b4dfc22d52a185c60a8a227c44f2a6a168c90183d901be4a842f85535889e01042d192032a69505e35991429f9b0fac22d444f8b42113a77fc33f067607a40ae444f9dfe113c17e81cb0631130e322844b282e168caae86fd17e6544cafb88050f663f3426192ecabef1bbc89a94af17d5544e54a83912a25505e4a38939282e2462af3c7e3209e3fb4868550f8aca543aaaed2fb2b7e5572227ceff089e51442f880410456072484a4eff8b3a3bfaacdc0b12b35502e1aa8af8a7cb1abc9f24bf38d7a2fca0cec2b103393bfe77f940b089e17c402095e50b46579aafac15521aa48bcaf9c2c9047557c6a7a95ef86c60d741b38986833b0db40ce55ed89521052af5c513125157a62a185392a09579e04980b508b557963228649041a56f21a0d0cf05f60d0297dc2fb25f5578e1c58802aa2b0d8c9914fed86ce27821a0c34106713bfe014940b002e113c2f8822b0bd6188ca518fed012602cc05880b501be570c14185c10c8e1924329844b24aa0fac0e5831921721a942ad85430a6e54122adceff0dfa) (q (ReplayFast.packedGroup 6 0x6cc69c4f758d463dd2b4ccb5f07422c5ab4bc20b06625a561648238ad27127420c5691ad22098c12e82531e655a46b48824504ae3db2b48cf4d04963cfaabac5ab209e42b4aba86ea9d5b1ab439f4d419a8206e40d98d589a8335040dd8eac9be337c46884ddf9bbe341ab47c0e520cb419400b906e9bd7345c6f581b51bf55a366f281b51be937c66fb81b51bcd377e6ef81b51be14dd60138162a33703340dd93750403466c100568b849a35dab44c16d02f605f4636440580a210143855685ad0a25bab43c42d1ed1085610a8282ad0b0d744ad5683894a4c32b40c1ed0b8959fe1088609047559f610a90a2acf7039c265567985f20dc2b3bc1eb02c14cee0ba8dcb267559d61fc802aace70cc41e8567180de01b469d566f891a125c6d5566d81c60f628b6c1d322d959ae0e9816d22db45b40a24e518642394272fc3251cbd59a60728066accf26442d6898caccb0d2c1a38abea32303648c856638c7617b2b30c211058608e2b2fc0f300be056aaa9c0fb2aa5106e25183e70835597617d80450631596e160916320d9596695185f08cb3193c32c565781e6057ab2ac2cb047d594e0f48160aca305540c8564f825a0c72b26d59729ce4352b20c237045557dead7802b02320c62acbc40f0c3d4fb626a854927da13caa2dc2fb2bee57d2a13c13121714f86252845aa7131a9c352853aa5cf0e6c3eb92e6a6831a9418b52b187620f428efc7bd101146a61cd93baa3130b141e05177809254927c7c7c3100a174433686ea9f0b07140d445bf8c1e16fa48ec22b217e428a46ac20b047122ce072805303da45da421c1e123111f9e9ba91df0fb51e1611886028ad31e743c24179908615a40bc80c1017a170c288844f06ba16b445985430fcd22ce02b805525611f9e2d6805900ae44d440088070c461f9c30f90d3111d210e2b4835d110115a62b4893d125d15a622785ad02f215a40b284f50b1115a60bc80c1017a170c288844f00ae01542b48843020e247427a88951166230c19c833f07360c0c89a893511aa201448c8769024e20cc42b819b127122ce35e81070a86014c9a08f8512321414459933d0852107466f4f85916624d2421c56900aa014c0c445699f1e113a0bcc0c1017a170c288844f00aa014c421818f0ad23e140bc8f8f907e251e4a384f482f315440bc4f858dbe24ba2b4c05500a6063c7c288290ad205e27c2c05500a6063c02b854f02f2251c7c78e9f84a23e52421c019001e210c09d887380aa014c0c84843923a13d44218881125e0154029835f032220a2421c91d09ea030405e85c3089e01540298f8f108621cc0c8883e90e715440b88e9e90870d747c786bd09ea113c02b8055112a221c2a784db1f2a3a7c7c2886d10e6210c09391a890e7221c22780bd003206c40d48ee3033621cca33944710e94d3e22788f709ea1b242d688dea64f0d7cacb51f18c8e09a48f8492180ae015419c491383364542419c2f707120dc2288c51106ba2482288c44f1066220406080bd0b8616b4489844f106622042d680c1017a170c490854f00ae01540298511196210bc40092b1873622cc19c886ca35305c440a45118d6201540298f89111e1b3c4368f850a2231bc217886d116620027c4c5fd27c13e1645990d1064a564a490c833089e248444a88810b5a13d272fc3231ee131ce2119004923b247422749478b5a20a2490c8331241244e02c805700a6244a490c44f018202f42e18921127b113c27a891d8b5a16ac48e492180b2015c029892f0b5a0d1c46186cf129e101c489cce704a23e12459c05700aa222e19183211cbd20ce36886c9106622541a388c290671b441ae835310d9113e639894700b2015c7c488b306a20d1c419888b218a248422786a50d8e1f7c49e91a91226101c993934f0db23e0a227cc73128e47fc2274f8998e6251c477844e98e7006c639893d28b61ad41ae836706a6222c41988b305f61f7c18c95f51226041c49093891cc7135465ad2b10dad31ce1ae8353196a222a227c44f111631cc1ae8b7d128d32d645989418d9e4cba227cc7312822df44a3844f0c0a0d4c99788b2889f31cc5be894700b2015c227835311652df602c805716f931ce4a080c1017e19924a0c94100ae0154639894706ba0d9c1a9888b106622cc17d87df06724354997938907361b3c312893c98e70164a0984f500b2015c02a8053127a19546398cb51cc63e240b88513106643144904c7389ea169c02c805700aa014c8d482510d960cfc6398ceb0d4e144c9188920a84b509ca1254978d925902a34d49728d1477606691dcac971b2cacc528780524a1a883c04d220d1dde0ea8776925301b449456498076431ab23c2e105ba0322b22c047212e04dab21c40700ba3392b20c5730dc158fe11282a2ac7b1e74a99563b81ce0f62b1cc047080158de1808318837b135c08684f30e6206f2400c80125f158d61b3835d131558ce2d590c2a7e3021c9f856318c8e3e8c31055c9a6c63374ae48cfaac5f055c29e95ed0a7558b60ab833eac5740cc80c842f19f158a6a7395beac4f053419f56178d461a94082560b87f217aa785d60b17192dee5bd8fb3079e3c2a5f9c6b317e5575e01881d500fd54d630986a8a8230e744cc5281a48e54d2889c1ed07793c3624d84c8889f1b3c30f4343aa1e3c3203dc5a3089e0d0c03d82250546) (ReplayFast.packedGroup 6 0x5c340c29764ae1b5ccc68a84251a2d4e2eb998d1509121e0468381cf1a0603649c585131a3207b40f38d0d1a0249dc15a832700da441c0b2816b2eca30b29c5d7331a2a340c06c8489271634340f28d012e1a05b4494570d8f02341c1548d0b2e6634542148c2d0f025c329c5d7331a2a10a461680b127155dde00b90faae675dcc616910f1a0a1e04b99577587ce4ddabb9c7812e495dc614990f8aedf031405884ceaecf035c68157658162019aba6c60f04755d1e0b88c2cae0b05b4681538bae9a5d1a8e1c0c501624e2c83747818162030c3c08cff2eca470c11f823911aa005468290fb030a345c12e8d1b239a183c687841f1a21470ebb2878119fe02c40a890fb0076341412e82571a361d24685517381620594bb38c2d21f600ec68282572e1d1e068b987812ec945ce0618239002a02c483797648f0345cc058976d0c12183c68e8d112386125c05891cd1a1e0c7c20e8d15221e34143c097051a195db668d97572ed7098c68551738162030c8b95769892e3472bb3c17b1a055d9661697532ec6346c61680c32626344421185e91a1d5d8e1338c2caec30994616575f85260baabaed5bf08255d6e0f48162aeb30a9c1598d0b1a3a039c2509166aeaf038c837803b007a17ba3a4c3312eae1d2468a5757a39e343c8be860f083a34428bec2bd22fa08eabaad2a32ea7096c68248b380ae0cbc354909101fe412427547818592039468181d32dc6438483788b31a1e005468c83dd0476144c2fa8780aea35d346868d0302da074c12282572dc6341c68591cf0592038ca44906f1a1e5c2c18f801507ba08ec2fa974f1a2a22cc68c85130f031e040a4574dae9a345412b8d0b2e9f473c20e8d0eae9b5cccb82d70507365d343a4974aae9b0fbc10c85eeae97095c6855749864633faba3d10d1a095d161658d1d018e030c37485c51a315d0e0ef804d064e3a64387911f0e86002c1194e99800a001c74c5741854a0af415f8d071a1a0814193930984661c7c984573f83a6075467f83311a195cf60718c2d01ce5cee2148d14ae0303948869700ae7300ecb805737a21a41bc68280172e6b5cc4b99c2451a0d5cc6307926f08295cbe02980e301915cb61b5972b8362069a3bac0e71a2a0ac621a8d0e83b70f240ea806f056202ac87a87750362076c1d38d0106d6069ab94c2611a155c9eb4984130d9e0fa4197972584a2341a3f8c2a9055e342c3f88d08ae470b2c1608d072e43092c6855273a12249cab8fc41d1a1e473c68582570bd234123c1cd17030a1e0ab8ec3311a0d5c6e03884271a36107468791cf1a1659fc68180d9091201440eb870b2e3559fe15282a705520ab46848d072cfe3472b8dcd030b9a075c20e8d0f239e342c01e80d90e6e0194b8cc1652e2f0f3c0ff570b892a5c2c68c5715883e5c12b89c24b1a0d5c4612b8d04ae1f4714685570dae06341aa44d48920dd5c2e24784891a26345403c88b2ae130984616570784b23412b82d0e11a1d5c0e8c29701848a3412302c6050d514c8e9918cdd08524002991c41d084633c22b5d3230abe15ac2b289daad330c5c85c8045026d00ce0da80330b9a474a99fd6fb07160e445554b07ad320e7c1ce8b068a4f149c28f86a882ff05fc64781711c9105fe0bf933ea243034c89056ff971a28bc0898ac4adfb539c91756fb871e0e541c48a6aadf305ec0b88e42adef074c2878148adeb005c20a56f381da441ab45c1550b015046023813ca7b74a9495182a09e7f0e4c9ed461b8cb6186a73ece7d1e7e099c64a4e7d84b60974659488b911639f299bc38503ca0dfa6b6d3371ada30dc1278c349adb09541328d6ca66f3644b458c40a66b50444cd4ee99dd24cdc649521389ae484c2c74c4ba66a312c62c824d1c11381608081a6989738141278c4aa6b73fb499dc65f0d1540c637185eb0bb240c2493c927270540c6b76935a9b97372c99d9030a6b714049ad8582ade310a420e8ce0addf10cc80856ed8afe15dc2dd56eb88f25a0ab74ccf3085e404ab73c4e1294137ae26a854909e531166228deaa6f71fa470f4e0584aa099470252c7a1621652325c07900ee192a752c6a50c3111c603e84709bdf188c217937a9bbb4b1c6ee4d4f9a9e3a940dc8deeadcb177c3484d51837235426f8cc471be146be05691aeadc702b4008456d89c215b429e5241836a07f23f4c07700ea4902392c7e90e4a0682b70c16d19150c36014802706195b7eb308620a7d30ffc9f4539384fa4e4cb6ec2a12db7037c04856d9843e4892b6bd2a50c8d5b561cc873eada71884b68d0810c895b3e84983d8ad9b129c8bd56cb9306267c089895cad93115432256c789722b92ae9c35d2ba550061ae940088ff11fc8f256c59466043c50656c3acaa4ebc34556c18c425af419586a8ad7f08e41098316ad7b0b2498556bba81e00aab5cc27907093d5664e842d1ea95ade01f8096ad6b0bfc18b56b3844a17b2b58c4b50cfd5abe21a8fbcac5358a401556ad895a1294322551583ce5452646c04b2d59035606a80d701b63232b56c04d00a231a2b55c1d903a23172b54c4e12d4f1b440aa853c986316ac618509d8d6e16a484e55938d7a564c37756a589aa1af489a85ad0a8a564ab51c59d03514936020924ca437138490d50a9a6b2135485456a187420be41b7569f8d5a1abc4c5569d8caa1aec850569b8376))))) (q (q (q (ReplayFast.packedGroup 6 0x148c68882730032007c012873d090a125c24a8d1d1a320b2c12080c9060e0414274959a815706542918d1104e6006400f80250e7a02ac164814504720c7c183810509d23b5424284950192566c68c4ed584e633fc0ec806d013a03ac3a0d705220d05162fa85231a2209cc67f80eb0032007c012873d01965d94bb380c91a2a342c24f849b228a3464689831f23c502ae13981952c2e00940559767028902ae13981952c2e009405581459a164514183833c815709cc67f8d0d0156346c3048d1d0552148c688849703b2027403680eb223e142cba2850f1a2e144c68c8025056e34240a2836b05060a14b5685231a22125c1398cff03b201b4026809d0e7a0e7488286710c33170c2ee8d14828b09cc67f806d009a051215bc27319fe01b4026836d028b1ddc68140ab9a1a06542918d1104e6006400f873d0c46186416580ab090a122415b80c8815709cc29181950c461864165912f19fe0764036804d013a03ac055908b0552051230cd6170c3114b6139832519fd148e291827319fe14b476a8c2d0e82148c18f80250c1e451468d82651a153b56291831f04e633fc009802520de02cc11c852c8fdf09cc67f8019003e1cf43f74741804e1d0420a47efa34a039c6869167064e341a3a0c523063e09cc67f8025018e0904296c3251a0d148e29184a91a3209cc67f848503c2127468a976501d602742518d1300e2441c0b280b5002643ecba345238026148c68a852d20d630b2296c52d1a16009c20a824d1a0e183c1328d1a8a5b148c68a8019003e1cf4073852d22d6191a291c027082609cc67f87411a32148c68b87ef087e30b23f7c07502de340a3a0d765004e10542fa841309d2142c1398cff013a03ac0f0848b223e01b474c8d011a0e040430b45bf886a099468785bf1a351c7e38f8ed485535d24139c2a904e65c8c68e42738552470c68582bf05760af46868d091a0e09cc3a087ef0bea0c8476a47ef84e61d0415491c31a160af468382bf1a1a0aec68491171a220c843f751178552031c8c5427381f6340415491c31a160afc68682bb1a120db415e8d07040a027488b8272a3875c2415480b3002641ba228d72f2e190f7e24284ab095a129c6888d191a2616341ef8450a2e70934616512f8032007c39e80cb2eca03242508d1485530aa43f8cd070ef3091412582511a0a342c19bd18518590aa607f80fd05520cdc35446178c2e1aa2154c025047102761528025013a0aa411c4145ae0a051215bcd1501ce0394bb08d0a85530adc68e82a91a220274075801f0e7a0c7c18387790bea182433095351a3656fc07f8cff0b8a34648f18d130c863424213912f1a291de604e82a50b6b009411d42b78ca6191404e82a5004a08e41568d0b0572343432982a91a2202741528025066608ec30c82b7185a1d24ba78d14856f108c68784732e750aa6152809d004a08e41548d130946009c183975c8553027422580270342347430a91b88343194c32240a988525c6c616409d9a0e0abc68482b51a1a0aa41bd8027003e00640098309013a00940548d192d0213a4a018533020902a668382af1a120adc68e86431a260ad468682a906f634041b580191a061fc468a80a9014e03ac01385cd0b1a0684395878f0ef211442da83df0a16533468842a99a0e0aa4685873d003e0a9404e82b51a1a006406482af1a12009485182e12419027600c8d070fe2345415a8d0d056e347404e82a501d61cf42568d1922e60f041de831f060e340c1e185cd2b8e0cd4b358cfea2e70adc68e84a71a2612ac68883df095a34641578d09056a343405480eb06d60dec680858d03421cac3c784508fe30adc68e873d09421fc2897d759055e341a879c2b70a2617f49845067809a013cb8e8cfe8fa7123424b84931a2a344468980790fa541962148d10a08310d468790910852110421f8d111a36345c3078527082d24a615d97708e93039c83787492e72341a3a4c0e720de005c8878d0529125cc43a48d110ffb5d4467f452d858244ba137c2b304dd0926072849f0e7a092468596e322ce5c046834249a21e5c4203ac73d00ea005c3fe8d1b00c6039483382490a5a0632031c01700c6342c1f08d0f1a2a24a42188d16925349ac30797128ffb01d400b90732ed514b62989064849312a4291938080eb12a4af684130a46345c03a8d070c1e346c21e8d1501ca438488685ee80eb12a4209853119fe14b428595ed0bea014c39e97011a2a4104bb282491a36181c3fe8d1d056e24a4ba18d011a1a5ce403a837920de57748795041ae0234542468d1d26ee346c124c249049e34148c28d0a8f031d1c76a473d839e1e0468397331a2a5d94681873d1a3207ac0f681e719fe34346809277056a0c9c0369173220e12c4bbc473daee630b43c08d0701621cf40b290411a0a090cb87473dae66345468185cd09165d943c08d07009e073c8e18cff03d2078c6868d01056a01b4055873d27170f240ff51c3ae6634542459773185a340cbb2938b1a221e0468380c52e06079468682b5064e470c2fa841924aa142c689807122155c0e3c08d072ee630b4bbd82a92e055dee680806d24ee5ccc68a848b2eca1e0468381cf064a441abbcc3c922d95c0eb818d0aa3871e0468397331a2a5d9415a938b1a225d0c28591c2aecb0364681538b8f02341c9c5970d84a230b29c5d38b19fe) (ReplayFast.packedGroup 6 0x2ac05a8005185a465c101877501d1080e04d873d02c602ac05a80052e4e30b20bec1051a1502ae0558105800a5c22055c005185a342c0be8d1b01561de4683860f2ea902ae3f8817d040602ac082873d0c96459a101c2031a2108ce15d975e840b0aec4274105820a3442101c2051a2904163f8820302fa346c9ed8609040a041468a4205800a0aa2101c17d018e346c1758005185a1de468397530c724a8a0bec0052ec501d686c823a80c741bc93796f4800b5db41028d152eca340c0be8cff03a601341198d0b2cfe001468e80751a22181c9bb9255002e018c68980651a3212442e687372e3100160028d1100eb0814b8f8d14800b081468a848d0466342cb3f97651a0605f467f81d3009a05b41e780751a32173410187370e1601bc002824b1a1245b4683831f2cc108ce071918520de341400b82332e6a3442119c7fd02fb05f468a8205a21e34143a4974a84075d9cb8b417d8406340c0be81d71a3214c4119417dae3e05f4688420381361cf40ae82051a2a080c119d71f1a2108161018d11030a5c5468b420382ca340c03a8d1903ae05f4b478d1482fb05f468580e32e6d05f6101967f059e340cbb284af01361cf4b8f8d11079e05f40b2818500ea07fc68c85e10e6e122c102908102c6344c248906707a223a2102cd03079e05940ff87372cfe0b3c0aa85350a5e0814385804f11d2341cb5e83d0840b01bc03688eb1a12340489983d082fb340cbb284af01361cf40ae85290a62345c68c85e102fa122c41a88310e89080e681809b0b9a173c3c18d1883b75d5425485bf1a15052e0bd80d3063e012c04d873d0296342c15e81db0fa6076668e826704b6346c68286092545052e1679728828b4954322410589361912055c0ab1a16346c08280e52e1104162508d0b2e261cf4165860925fd02ae68d80ab0e921824b928c2c81d7132c2cd84ce8157128468d868120d902a605484231a2102a615e974d1a365d5cbb1409d985a02a4964873d013a0b048bc40a980ae5c9204ed7091a15026e39e801f0032009c2918d110152340404d8485092e125424784891a3a34646898d1508b64f2425f82cb0582341c685824922e5026e0558d19013604140a280a91a02148c688827319fe027407580130032007c39e814b1a16461c68a8d0303a610a4616972f01c6129487d8d1302ca01c4884414b840a5c4a04dc145040a341c2918d1104e633fc04e809b03b234742fe97431a1a0afcb90409b818e05141028d07015634642918d1104e633fc075809b2eca5d9c68a8d0b0fde0b0415d814b1a3a342439085fd0f0107660a282051a0e09cc67f809d01d60b341638d0d1a12077c193877c828b02ac68c85231a2209cc67f873d0a16143c68b81452eca041468a80c7270105161398cff03b209cc67f82051a0e0c941398cff0a16027407582031a3a05143a04203856e081468380ab1a3202a468085231a2209cc67f804d013a03ac00c85fd05861c3c883874302ca092c1198d0b0406461c6828d150852424c61642c38156346400c801f0e7a01c468984a5066d0ade0558d190e7a031c2e242059a0608140558d1905863424037809d057a342cbb3827319fe01341648d0d03be1c3c38e80c701d6004c39e916f22121f3c0b2806518590aa62148c2c840b02a46808103004e004c00c801f004a08e4aee823a83b3074c68141058032007c39e80cb2eca032424f8d14815700940558d0703b20b24082831f047104160558d0703b20b241398cff03c2148c6888513015234040818101013a03ac01288430e461ca4082911f001210242fa824106661aa2082c025020907660558d07004a343415481d92ece342c15e8105820a17d411d41d99a1a148c68880eb04e633fc15481e10a26027488f81450dd23472055c52d0496342c2918d11015634742fe81d904e633fc0f08513013a03ac0828e99223d07662918d1104e633fc07582bb057e342468683270e3e210a055c1450156340a0a2c06f00e234243218d128157092c68582c1225e09cc67f81e10a463444289809d01d605b488440a983b2051468e80ab1a0e007c39e82c108a2051468e85231a22129c25684a11a2634640548d1483b309cc67f80ab1a0e0c9468582050156341c2918d11056e34340ec970b22e5076668582b71a1a5d9c0a28d1d04e633fc0ec806d0a46344404e80eb223e142c2898d19095a5a0215bc2052ece051468e80ab1a0e09cc67f81d900da148c688804d013a006400f873d056e1c343fa878d0a16144c68c83df066f566c06442b78a46344400c801f0e7a121424480c91a2a03948b94205aece051468e80ab1a0e09cc0ca961719fe148c688873d018e0b341638d0d1a120c9c15b84950912346468a85c5225a13a489241458156341cb908337018e148c68880ab1a0e17f41398cff0e7a0aec15f8d091a1a0814ba0832721e6142c28781451a32345cbb28618866f148c68880ab1a0e17f41398cff066e0c94082433784e633fc0558d07064a05162918d11092e09cc67f81d9013a01b402687130e8e02ac68385fd01d6441c119824b0406342c682805d066d04162918d1104e633fc0758019003e1cf406597650192345424f849b1a32478c68940ab804a02ac08297672722342a082c195015604141398cff028a0b0c16482bd1a1234346858323056d051605585b4820b)) (q (ReplayFast.packedGroup 6 0x45be142933ea2d70b8c14e51678302597a899c5712d5144be3669596a25301acb3841af83c606ba23fc0e108fd44960119286a243014cb24511f892a57aa3bbc3072b8d0b5e32782d681af035c3bb42f58d5e0bd288bc397240944261c3950c99a7334cad950f38d561abc57750c7808a431a875c1d302da07fa86cc0cd2481427e0f29278a117079c07a81c703513fd635193a8856f0adc991842d084a107c66d42b7856e3fd421c843119c53fd67fa843f19ad0ade15b8ff6a0cf0b2411f50658b5a4cf282ac6c92af91e163178784a083066c95a503da54617b27c2c637100119de32a86769e83142c2dd4ed58c9a53da74cc237042d3a168e283d88f0b1b1420387849c971ab49084d1da5ba1b5a68dc19b2a9519ee376909f0cf5148e35685229a331b949da4d178732193c3fc4d1583ca06aa689c5732579344636a807a9a1f18bc1188f86856f0adc8084d0d8b561742685c63b26713426366853c9a0f57dc09490b885230e6403e905505211e3e3c7825704963cd2682c6512da9340e3248645058e199233bd5810ced334e2a995ba97a3334caa489db0aaa2f42680c06f225133fe8f38eb48bff19549f191df0bfd336614082169923011c282909702750c4e17b838906250aa618183a90552519a616c33d067e0b2403a4bf9862e1a948ff4be7ab560c5a541c5790dc5139635384e309ca41842f884ff0635210e32a884294431e740d992c0940f0becaae49f987520c0c911490582aa438c2c694e72bf123a6a2d91b68e3f15642e385652ade15345418567218a25da387c71f0e1d213e1a5956c908743ac37848318a9a16a484446978c125952300c6c10d2e18021b8c8050ed21eccac883708ffb1ff44fc838713ed1ff61c8838b14411fd61cc838d14dd1fc602c95da8fdf1ab448247d399b6118466c47cfa5ae3a123c7cf4104b632ea3c6c3e908251e0e00a8025026d1e0624a851308111df624d845a8ef303e4a1d477587d2105a147c225051e17c23b8c6210c3e194c31190508e932c0458847478b56498a3a1cbc10ca22a4a3a0c5d327ee163a39ec5ab253e1642395d6c715c11c9e32482a1094e4c3a38fc2531cf91c3e73e8251048a328a386c02905060b1c9cb470784fa0a8232fc2292471192e31f96092469186664985cd19f918362b1955f0a7e4c72301c65f234116fead7831a8b7b59748db45b58d3248422c6c0450076063a29ac2fb21a914be17d955d28b914b632694928a4b12d49544523821a484209ac027002e04d2248c10d021e281a247c35b15cd05de2478dd502ee31aa247c16902e2314a237cbe70b5a2fda228d57317f111360f385bc87bf0c0cb114337866e392c0b88c90866f05ec0b68c6e86670d744ca43278d461a9c19e42c3880e180a160c0c304750ade991843519c90ac6a1a963485531b2c865833d2a3a554a0bfd68902fd0a3e1fc83ff0a0e464a139c3990ca211ba12fc3990ca20a3a124d26d0701080e1c58ab083b709f4324408f81c2023a0ecc6ad2a99067e9bc86ea82fb03d47c240d1a66a0e7c1d089ac8007122c06884610b1a067c39587270f1e1c1c22680030101052e2c69174820b07940e640ab81b246d2054c0432a49027633284a70c91026e1bd83ba800b00146169725013a0014616809b1a1a0aac15c81d91a15026e0028c2d0296026cba9409d813a342c0028c2d049a341c04e8d0b020a001461680a92e0d027608280ab000a30b40738d152e4a02746888005185a122c2468d191a3a18540ed409d800a122424b84951a2a347404e8d188153082c05580b3000a30b411d80a91a16099468d93130c125da468840a9815602cc39e80e70fa6345468e84890c2a344204dc0ab0166082c11d86cf015e02b40028c2d01360cac93982611a1e02a46854105815602bc0568005185a026c08287791a0e052c195833304c2096c6858d05041609240548d0e829702ac0598005185a08fc8788d0504b2097c6858d1b01ce183c8328d14820b0014616814b1a1604146838255048e346c1018d04820b052c6858105000a30b48778d0501565d540738d1504be451468d82130c1a41020a5c105000a30b412c824d029634141058d0682d702cc11c414b815602cc0028c2d049a08e468341059a1a05f4683814b020a343c04d806f1a1208440388d13015602bc8bb8d05000a096c61641058156001461681051a16039c21a8d1482970c7c0a58cff03be02ac0658005185a012c385870f0e6e1c740b5814b19fe077c05580cb000a30b4025809b0e7a34540738d031a1640f41e587771a025cb4890416b800a30b40b597288493082c939416b8156032c0028c2d0096052c67f81df0e1e1c7418f809b0e7a5d5468186cf02d640f48208d0106065cac87a42038156039c68a8005049230b20bec14b045a0ce20a5c7f104060c7c139877102fa340c0028c2d06625cfc68683c902960dac1d382b903b1052e0028c2d02fa340c10183311a1a052c684928b2ea5080e39e809b02b6080c00282a901565cf40be42a9832614a4688427382fa080c0028c2d0ef2341cbaa86cd04e6345c29090d9228a02ac0be80e71a2a340c10182731a2e149468c85cd0ef2341c39b80cb000a30b4198817b2e7e4e2c686427381560014616817d01ce10fc68a4203800a30b41019728849317a415842038156080cb9e8d108407) (q (ReplayFast.packedGroup 6 0xec893820b02d60c7c8c28711014e0a9c48e82850a1a0ab470e9697030a3f8c1558fc0855b373c1568db1203a3c848f081871c5d373e7e08ef91b12061cacb450da30a029c153803b20de02cc94e8053015a082c0b5914b123a039405a80b10a8637640a096070c7608943228dcf0b8a178428682b9055a3eba286d0170a1a40826ecc03b20de02cc94e820b02d6452c31d8dd89c3b3a4c1568e6a9bb3150c053803b20de02cc94e8053015a082c0b586cf01ca02d405886451b9e37641978e93057239da6ecc5430d5255547d44dcf841600ec0b5906f01664a7436791272d2e0cacb2f818c9b0b4124a828d21ab361782053c0a70c8e247601d820b02d641bc059929d0d9e455417d9127219e02c47d1891d0d5241341c0491d807641bc105816b22aa0bec059929d0d9e373c48e40a7807641bc059929d224e082c0b5914b063e03948c28711050a029c6908d85055637647078e1d0bd2107478c4e1d8e22449c01d906f01ca082c0b5831f050a383c059929d0d9e02b40298e1d030e503c7f8832b24e610748064e1d863e17a470e91e1083a369a70ec41d1c4d383e8168f2b1b7e061c8f08e349bb3107c21285e9200d36167e884251c39348601d906f01664a74105816b229603948c282ad1a42109420f85e91f75348615680a7007641bc059929d224e082c0b582850d9e0c7c8c287111a420cac6c295eb1b9f597c3224d85807641bc056820b00a602cc94e816b22961b3cb6090490656555405a863b0b02166c7e686449a430ab415c8d851dea3ecc8f081871c1d029e8938285014e46146ec82b9055a393c6909697030a3eca690c03b20de02cc94e8053224e02b4105816b22961b3c0b291850e2239bc7338e3f1a42061c19596c11b9e5554824863b006206ec2c085c723a5393e6ec82ad007641bc14280e5230a393c2128e6c9c9f0ab415c80a7224e059401d906f01ca46143889697030236147d88ef51c1e173c01881bb23a5376601d906f224e03948c28dd91ce63f440c284251fad376601d906f224e0a1405380e5230a1c441558dd91e06393cb4b84251fd5393e781803b20de03942128e9c9bb305940c281871c9e34cc6ec803103760f3c03f4f039d465a5c7f84e1d9fae364c781818723c238727d4c5c520923e7e2f09504854f0a9c7e282b31f3d0a9e15382ad1f5159ae82996c09e13074c0ef8f089a8b01ac0388d44a22301b4888565f80f21aa41f59488acbb5924212900d08ce3712b24cffd08ce36c2b14c3df06fe0eea761c06f00da3b0a829d0531071588e51f85af14753b260cd8f4a816f02dc3f483bc82973f047de8fd31f8e3f2c764845f0295585e1e7966aac0f1b4429e86a72aa9172680886711f81143628685c915c20d745f8560185a20b6454b55f99b7238c48f08f24aaab5554b1455eb9b1a3bf48f08e16a23f01b488f55dbabb60d2c1a98b96abb72cfc1b18b10ab8f0d8c58755bfa912063211cc2cb047156ee36795b385f60cf2ad5c4db17094f1e0d893c69a0f01e474a8d06a2ff0e4c1c6917ea5af4b5c5088353145d4b5e1a58363143d045601881149d2b0facade47cfa5ae1f3c69484671d29565e8f08e12ab234ea450650d9ac0e2e02762cfc11df23b146c485cf21b156162128fc488cb1194194556d86a62c621e5d56d0a1e0f2c7df557d864e3422ab6ce790a1e3f82aaece6d23c2362a02fc18101e6017c0ae5415837643d283dd415018e35f227fc4ff20f5553675a94110be1552e1f79420aa931b2c971554589024792a9cc1db094e47ea189caf506262dcaa9ac38d07122832a8ec4c50d19316eb558c7503a6316aa86c27b0c8d53de13e829e80c75cc4307802900c602cc11d437983ca0de470254f39692101c59c54938b5e2b82970c32525c105ae0b5906e9cff0c9473f548980a600e4b5d49f7871227daa43c117039950ee85f90b9077119be816866f1f9550d601880cf050e0452a04c1e907aa454a9fbc1e902b5045607781b902294f260d781cca76b1aa418c80f924e535f607384ce8ad301bc0358d7c888b151c84c856908894ea61aa8a2ea723129c986538b8c9a1fca8c1c30723054e0613d8216a6ef19042f646ef8d7616ac377533f868e2c3a0dec1f50aba06f299ad3350ace158456b5335932215644c550b1a162486297fd2ff0fc94c8e25b867e820304040d581e524453cfe25c8f3ea5bb13c41f785f09bc7129c22d4de18f761ee43b7880b25b9376e6f18de10796376a98ec2cd077928b61b182d9148904f60138017027918ce3198a2ca61314fc7e6853ca1ef02e4a7390f6a2e345c41ce9308a61f425ca0850f78da243dcb7e53098742284297fc79d25814bce97996c5021a042c56e52f393ba25bc08989968d370e743f9911b0ece1a6c88452ddaa8a442295ecead0f861ab41f884b30ab21fbc2eb929f83764bca943c6ad0d5e2ae293bd44115f549be9378ac306b62712937c35506c22652931c3632c012dfe5678bcd06b22dfa920c5651545484607e975a9447288c5048a23071a2ac2080c1010359481626d85af0a29478e1d090c2a3bf1adc26d85a90dae561428a51c3968e0d1c57751b5897212d45de51a5823604ac01550d983a243628d0c64f2a71464e2a39408909f0d1c427416f82de5bda8c3c6bd290d45e621396f0a2eb0a54a79517381c652223fbc1870fed) (ReplayFast.packedGroup 6 0xec83780e50016405c02980b3253a02b4105816b2296014404085432c0e02d4058804d09321714809404d807641bc059929d224e082c0b5914b00a20204072800b1d1a3c6c0e987111b5601ac02680a70d9e059418f80cb230a442c385910722221cdc0768ed903fa33b471481b12cd60f2a005c03b20de02cc94e820b02d6452c02887110bd2002c2188d9e801700ec83780b3253a082c0b5914b00a202042f4800b08623a0a040c5430076082c0b5912720de02cc94e85e901ca02d405880ad00a606040a68155005618ec2e293171f3d002e028803b041605ac83780b3253a452c2f4800b08623c42005c04d00d601442a1803b0e22082c0b59127230a41bc059929d0d9e452c2f480a702ca0c7c06581d30b9e0f74005965d2b0a3ff47178035281e0f3cb0b8ced01e21ce439b8edd0e0602ac04093c72041002e388803b20de032c105816b063e449c0b280a701664a748a585e907ba01442e781d302820134035848d220e4444385871300161c0439b874b232233b40d881e1086238820f0c03b041605ac8c2906f01664a748a585e903c2247414291c9079e3ee20f0c03b0e22082c8c281e1053e08aa0f0d12700a2150c01d906f01664a74105816b0d9e05948c287112b7659ac75e8ec5050e09ba028c0a7007641bc89380e5019646143888051009a0a9c15681e1030e36b47e08f1d203a01ac0e983cf0b9212348828285050e24747d341e1855a0a9c028803b0e22082c0b59127230a41bc059929d229617a40538165063e0394065863b294607846ad8db11b1200140e9966f0ce203b43ed910712ae1c842b483630dee247414282da83c30ab41538051014e00ec8378053224e02b4105816b02ca0c7c065806b089a37dc79080ed091a441c0ef81e11e0e143478f444d855a0a9c028804d00761c44105816b224e461483780b3253a452c2f480a702ca0c7c06581d307ba38bc7108e13091a119c01a87ff050a0a1c48e8e0c87bb074c03580ed0fce441c2469648855b0a9c028803b20de449c105816b063e03948c287111f7e36ac8088f1b030e38a48f08285050e24747d242a7807641bc059929d224e082c0b5914b0e22461406580e5063e1b3c05385e900a20a9c25e85f502ca0ab46c58da11abe36fc00283dd03a6125c1e780ed0fb64444883916d0e46351c03885c70e5236cc20487810a1611346dd42ad807641bc059929d00a6449c056820b02d6452c38891850196039418f86cf014e17a402882a7097a059403582ad1bf23cac0768497220e07847848f270a1b0cacaaa959a855b01ac8938165041600ec0b5831f20de0394065918503a60ab47e88e15092e5bca156c06b224e0594105803b02d60c7c83780e5019602d40588711055a125c7078285050e24747d542ad83a60134885870b220e142c289873701da0ab471944bd809a05940c38fcb205a3c946dc940f092e0f3c0e9806b0e16444488587371dbe144c0fd93c720510a9e20e84bd04161c4401d816b224e461483780cb01664a740538051054e452c0b2831f016a02c46d18da71ab2061c338863b294614344ab835d2172224225ec20b0e2200ec0b59127230a41bc06580b3253a029c02882a7091202b43678165063e02d4058806b083a12f40c3850d1bea03b488381df03c23c1478b96c10a3a566a286c489009a074c885870b220e142c289873701da0ab471244bd891205040268165063e014cb038f1503a6442c38585130e6e4024156c5c30b8e0f3c87542a7854e061c20e8fbc854f059418f82a7083a361a153c48900d6107477b8e1103a65bca028c0a7007641bc059929d041605ac8a580e5230a0a9c15680511cda17a420e8e6880a300ec83780b3253a082c0b5914b014e0a9c15680e50bd2014474e841d1d150146029803b20de02cc94e9127015a082c0b5914b014e0a9c28681870c7617a415680510d9e059407280cb016a1c4424b84bd1c8e34ac6ea806b03760f3c87a8e7906565b04aaa90490b02171c2cd919b1f9a1f3a25ec2a7092e00ec83780b3253a449c105816b2296029c28681870bd20ab4028816501961c4433884bd083a34940358e431a4a39d4a0a8dd0897b014c01d906f01664a74056820b02d6452c2f494a30c76029c15382ad00a21b3c07280cb016a1c4419596c12aaa134c82485810b8e166c7e687cf179a2ebc5df8907097a2ee435b841d270616c496f450d855a014401d906f01664a74105816b0d9e039406580ad224e1c446968ea31d2e392403584970ce20634a4483cf0a1a0cac848841d1d111436add8e7b045607541429104855b014401d906f01664a74105816b224e059407280cb016a02c48c287112d2e06040c2967302aa2dec2f494a30b8a178415687571a4e1c246dc850d1b89349e2f08e3b0a1a38c23abc5e11e4a1434798470980d601440dd8709206a3fc4816848b21e91c262f08051092e143487a8fe68a1b19c45d1841d25250ab67eb8efd1b1a3f2c7d98e17091a01aca0a42a7a30a449c1538e6b030a3f02153c03b224e082c0b581650e220a9c1429155123a0c3c86782ad03020614a148e2b1b5a3e9ca1a8eda855b349c1438e64854f029c01d906f01ca032c8938711054e3a3c7498e451a4e3a340c386711ba647741e787570e110a9e8938165230a1c44b4b8181030a2dec7158dad1fc63c740dd95d6814f)))) (q (q (ReplayFast.packedGroup 6 0x230a1a4c34906ae014c02a8499112a4c9c0c8881486af0d54210434980aa015c24c834906720e6c21085432b3a5204181833f0d621b44288851d06ae0d6441f894f125e15ec20389190a1a18ae315879b0f4e481449c462b89aa55a228ec543112a223c440862b100216bc443450d80aa014c2fb449980ae015424c8ff5293e567224cc4990696108224cc0bf0932108406080af00ae014c31f8b7d05de143445b86650a3918ce2bc905902f1147632a934d19923dba286c34b1179126605f80bd077e016402b80550a3a143424c8633085e397c73b463380ae01540298ca7064a3192286c05900ae0154029850d06460c84630842f1cb51476210805700a60d543878cc710da0894a684421884221d4996835d068e23dc44f964b218a05e2210c42111e6030405f80af00b2015c02a805305de147431986750dee227c1a9835111ee207c2bb857f11be113c26784f509725184380c24b19591bde9ab89410c8119d628e80bf084202bc177805900ae09441308f652642108c2f48f628c6702fc21080af05de016402b863304a20984b438f648c67147405f8421015e0bbc479805900a618cc2f4822510ba0b54336ccbd268a330a319c053264209142e7c24b192d172602a80532df2319c2d8c16d191115261918e808a3b108405f80af00ae014c1778cc68a1b015c02a84bd86460c84730449980ae0154226ce7f1eed108621090ab089a02fc05e805700aa0cfc19c849786060ef2226c421089a23b436790aa889b108422688df0da242aa226c4210c56015c02a8553089a0ce41cd88010b5e2392226d0ab084302fc05e805900ae015447b8421259e237c22686c70d960efc476889f080e118672f8e770642396a226d1ff11ed108647b934f23fd104e2a4935884b30964657437d8d520df410a43df87160e344fe43dda0da191a137c26f19ea31cc80a4201825a0c7410083d521721f7c2b8921105b60f621e5c12d246d0b6e8c28188858f0b341e942ad8d4a1a9c30f95611d49080609690b9063a42dc4128201015a228c886818e840304b418e87df0d4e14240248301040259d2153c6450c920b1c10a42878d0e0f62137d36122f233a2100c2ff0fbd07f61aa8a5283c3193496c41b9841617b20b7ccef204a10a4807406380c637720b5c16b037206d46fc416b800a06cc6af414b947a16bc51b40a7a6f201441ac94d2810319b433a8fd680c7353c0dd81b31a6d0146a7c949315d101362cc84ea801701f4002400180a600ec105906f02d602b405a800100c617ac1f094e72aaa104a000c20b007605ac83780b3253a1b3c89380e5016202b48c2871100a6002c304805100020bec86795550d524134026959b256e029c85f93b51a0e061c241808104c6020a06ec4212ddd029e01d906f2b8656ea041d00b203610748154081829639ba026c03b041605ac000804d224d000601d906f001602cc94e8609041605ac99c918507b2014c01d820b02d641bc05680b3253a002c8c286090bd60204115871129ee0002040c3f91ffd00061058711230a00ec83780e501664a74005822b0c1217ac32d816b224e02b43678081050a014418f80010106029c6de8e9b23c23ca2053c285063e029c131955c814f098c77d4083807608ac1429127063e41bc06580b10166461438880a701ba39346b2803102de020c382871d260e0ef4787416f88ba11849238f22814f449c083818d007608ac142912702ca0c7c83780cb015a46143888053014e037621382631b9e39aa053c31f014e171c25c84b30b025554a7383f716fd029e05380ed23c2585c6c840a79ce234c41e781bb04024772000c20b0e22461401d906f01664a7400586090bd6196c0b59127015a1b3c0408051063e032c000819502de078406e81870b02029c2e38dff1bae386c078961681bb00ec105816b224e41bc05680b3253a1b3c00591850c1217ac04080510e2206340fe94891d423cbc6e1909101ba0cac7f741e1807641bc07280cb230a449c0f081871f96098c81541e182ca06346ea8df91c2a160407883cf0b8e45b20b7c20b007641bc059929d001618242f5805302d6449c05686cf016a020405896072aaa15d435385c11ea1029e0e684271be2384cac88a2d0c650006105803b20de0394059929d001618242f5816b224e02b436780b50102014405880a70d4e0cac000957d0aea170491840a780a6424493986a92912040c0b74001807608ac183803b20de570c8938165063e039406580b50162461438880a703c2063475a81b10002171c2e1950b07be07f476f4001850a00040fe82631f9507f621382631f8100067508fef1e5e370c8b681df000107860c385810b3a38140b7cde71bda109c6f440a796f6061c2c08ddb0b3a3812000c00100fd0146029803b041605ac83780ad0a86449c059929d0d9e002c30480510bd60204b0380a7212256fa053c54329ce0c1c83c818d2c163ad42ce95048103055445940518a861b3c07280ad00a60becaaa86a920f23612026c1812171002e105803b02d641bc059929d224e03948a580a70bd20144040800b084a013420f8f12809b17d40b2831f01960134287816f0e461ca40f084971d5e442a0f0c41f200d013620f8e868017014c01d820b02d641bc05680510a8602cc94e914b0102581c07280b50162002c78d804d0b8e172c2e19012809b) (ReplayFast.packedGroup 6 0x118e3d8859488bf04b485c40198032118c22f846718790a6e177829a90bb16a42ea485783d2150241fc29d0542037c17748378f060c6a416c0df0129003e00796069053003caaa4825801e341a40fc00f218d205600793b4901f003c8d247e7801e43da272c00f09c91f4e00789048f9f003c84f428f801e0a3a297c00f0a5d16fe00785be8ef3003c3bc4729801e5932301c00f0c0502a600780a88e47003c8bb4719801e5bf2384c00f2bb91c1600794028df3003ca8446f7801e591a347c00f2bed069600781a48cf7003ca924675801e570231ec00f140d18ce00791a68c5b003cad744bf801e12fa315c00f2b4d15b600794e68a23003ca3a4309801e0c2227ac00f29dd113e00791248693003c93c42ed801e1c620bcc00f214905c600790608277003c83140c9801e0322015c00f005503060079048817f554c19e40bd8fd602be37d8d18812309846544059804a55aa02bc09725d201042f840559fda037c1764053820e42fa00ec2372b45006e079815c80331f4c61c400f817a05c400d8055001e4d5c84387570181003e02c801b259e016400d8019001e18ac02980570af2177409d8091003a1674407405780b2006c31590cb2661014e029801b0d960164315933080a7016400d862b00aa015c0298019001e1b7c2bc813b1b9a205441480af0e96315c1888ca0815f016400d862b0b5e20b2048d37300b3006c27a85a700aa05c402c83170e521f3c1ec4059803613d42d386f702f1015600d856d00aa024405792cf00b102be04880550ada006c057954120b20162057c349044a006c0b880bf015e18fc96943498ada4cc4048c01b21964d5c365863301221674316409180364d5c27a809102f1016645583511051015602a844f00a605fc288801b0af20d2402c844f8a1615b400d863d128e113a31ec5990a2318f428585108c7b006c33d863d02e202fc057822525a518f6285856d003605e42ce862d0d964cc2316c01b0dba17a436f800f0ada006409d880f0bbe00722e4c4231ef915b600d862b218a144649e801a86af19fc94186d6836f4b847288e5280b30154029817f1b9a14142e4805900a64ca40db841d086a5b821a4c59f2c4106de02c805500a64dbcad886751d1903061ec81708123169c1ab401d80b2014c72c8e291c46108c629401b82e20f6404880c100365884343847d0bd5006e02c8057036e006c12d825104ce10d42148f7b1e6e17a47c3401b8122113c00e81b7096624242d18857122e05c406082e3270e015c029801b18f230d40da8c8480370244227801d036e12cc484859f1232156402a8053048a006c64f8c5f0b020c943f388c280370074048844f036e12cc484859f02e20304171805900ae014c007801b045614443e6863d0b02162c19283488a23024400e805900ae014c2f48639056e253c2c0858b04620d2629a88c2836f030400e805900ae014c0db8cad19c6094c67a86830d1e33dc2fe894e836f016402b825b04a2099c1a440c18122113c00e80c1015e016402b84cf12aa12e431a81b704b609441a4cf391f223e0421185e91ef906de00e89550122113c25c80bf015e0bac06084cf00ae01540298c6b195a09141928c9d118608943f381788123007404889550c6a167442b80c1017a02bc00c96a30b324dcc2cd80eb1232242435684b507e21934382924f1e2606dc76b4091803a167442b8171015e003c2cc93730b3624e448c890901220d24901886886930fc435680530732194403e92f5292a10fc61c401d86ce006400783490ada0074384835d102a42e42ce8136803b15b400e857510e500760b8856d06920154029851106a621cc0c486f907b20f541cd801d115646dc4a083a9251618b200ec34906a6014c02a8189020e144435b801d115218dc731401d82e215b4439805300aa062437c83d507b2030400e91b707524a2c2cd93aa8df3167437c456d8ada0d2402a80530e4616040c847238ada0d2422783530e4618dc1a1881f0b5622ba40fd2f90fc6413c0b8914121a11c8e1ae805900ae015449085351fea48cc1cd95110b4e3e122b6c349103e20a42c58836869320941a4856d10521c241ae8723102915b62b6817906a604b485c88aa8adb15c49e243498ada209402c805510520d2438448258b32207c285805500a605e40968188903f113c2a786b700ae015431b87090dae0ce446887e28c5b24943168819a1ca1ffe32986468fcf030405e85c106ad1f7e7ad8cf9048e3e523e7c171017a05e48db90870eaf49941ea474b84b6094479e47399d2232c2394c05900aa4da2391c05700aa3fd497d47219d3e33e2384c35311860d9c40c470580ae014c380c2610e011c0e2118f1a8def43141ab93308cf718fc9b985ea8ceb10d4634462b8afe21ca2b6c57b10e5147677481bb1ad914361cd86ee8933023415144218c9a19ea1abc05900ae01547fa923086931b442b6417188420d5c28683490932108402c805700aa014c7fa92fb1282567485f8363125e253c203851d0b0e20fc098885703e6322c0b88e448a3b108424c8349265e1434ace83631282253c02a80571fea4bec4978407217e041c3588543216e18ac48c450d86921264210805700aa14347fa92fb128221cc1b1805900aa014c41f892f129e15542038ce502e23a3a288c55f0aa62432286c42106af0d8c24c84210696)) (q (ReplayFast.packedGroup 6 0x18ecaf94ea79cee32ca6d1c38d1b453a9618a81191d053a8e87790f107a53a8620084c72c1d3a7e0138017026d3a767bf84231f053a2e95b831d02523a2a744c31d02520c5c17f9087236e3a2205dc4c70176385a73fca491cfe0f4274dd75b07a93a4e6e982fb1c853a46acd939e9d1b0c7401c8e8bacda41ba743d1b71d0e3682744c5f107ee387c3474e878bbe1602741c60b1d030fa4842878c9cff0644a0493a49cf3089487c82bf07a91c8e11087229cef099c1288f8708523e4273ac2511f3939ce130825b04a23cca735ce6b195939b612d82511e6e10a479c4e6b9952107465542af996e30ec6568c6b18fa338c1578cf28e530c6439481889c7f38fc1ec4c3f987e432c5244c3f844208a411282bf05d602b43478027016243e43cc8e4f0bd230fa71fc7991c9e08a411082250bd20f5415f82eb21f202b405880b50d1e39a40138c3f8db238fc0b18189062a1aa42d283eb090530ee12885c98b9210d42148f7a8b9317247c04c39987230fc20e8c3a9cd3393420c82b699af32f420e8cbe84df335c13745b18b6256c2733c43508463a32732c0cd03fd31d602380490639317662e8c85232a31d2731c4b91c8939869b193549cbf039c8e34e5b9cb6159c2a689e49cb727b42aa8bf09cb344ac893831c8103020481b8fd50ce240aa729c0c7016a4b4a728d0ef228a0c5c982831c88a355cc2284e4f87b2592c2bf8be7230a3682726cd7d07b111465f785af08a1392625c9572855f0abc88f4e47818e4472722d53b0cfd390e18b8319008a41d271fd1b721720bec110818307aa57cc19f4e3b88463b6271ac5e91ab20c5a719d333044a37566ea831c99930f641ea9265057e3322222c4b507e21112717c56d25f937e635a86b7172516d62da91429bdf1adc2a791428cf30f1c33c4dd786a6157cae34dcd9bf2375c54c4a0f941e37326e7cdef1b9d38a61d093e28b7f4b9411285bf02524ccc1fb8e108b7f0894a8f822525ca4fac2df4e278abe450a712c55f0aa62b4a710c711239e0a8a6d5d5a11b5538761c293371071385e88081710bd90e3e1c7839112e138561c9839112b1384e1a9836706c6266a145d08723e608641454e118c5a0c5a547c2d1151d383e2c591b09c1b0b545394e05896a2b2a6ffc3f90c5937f6878966123e537e61c78391148d27ee1c9839113f5283e1c98387141d37be1c9839113e937b635e92049bcf153c8ef4ddf8a9e427269bc38b1a6d13fe1f284fe9a8b01b46a24729865a4842393c7270c8d1a4e36887288b6b1a4c2da409b83ca026a6eec2fb2d3118c635586308157075c05541dd856a5d0a001c1dd0005376e17d95f4950b2a14ab74dd9a89a44a2272d2c909c90a3e972828e8df353b437c46758cea35926ebc39514b52a162af85651509375602391a29ba7595cb1b815e9ba325841cc89749b9f28441cc8a5a9b9b2bf41c68a109b8729c41cc8a269b7b1b346de862c9b830bf4b7340b7817202da6dec40f0c4136aead58b8289c7138c0994ab386a636aa337c38b072a2aca040c0810cdd243648694bb295936e632995829b570d745534da783da49926d1c4db0b5e346a6d0c3d514934e940f4819094030d8cab649f3949227cc1c58a009b3f07d42eb4d89832603cc0c8472581e21c926c2d31126c9354614991f288df377cb4d8d511d4d0de623785ab27f904fe1bc81e5027e0c626b6d40907aa07b42a04d65862e0c74097862c9abf07b40f485389ab75bec8b795b7149525ce4b9899c906f0bfc41b4a4987320e345244a7b94f60e441c78a5694f729ec1ca8ac29ab30fe417f813299af37bc8538cd70866338a6a7c62d02660c6230ec689273a187269bc399072a2802698c3ad0a2134b6156840f0c5934ae96486232c1617aca6782371911322e9528c8a9a4f503c09b4d258dee0f5a68cc0ff0679187e30f83e1299d253e274894e99130fe464443fb87f617aa683c3e1001d33de04e864699df16bc8544ced8186332605882ea991708ec15e829c86670d9c199418f865e063a644c3ff11a131ce26284c1236531965bb865114e1315e6e08ee3036a3cb261ed2a5286e191a616c65d26192dfe0ab8c2c96fb08eca1b94b694d708eca1b92f6876b05441da8338945b0ec445e4a0787620f5208bc1171bf92556a07818e929f1b44b17494783ca4c724a0d1b7217204840b8493da0fa0f5249cc03d031d24be28085ea8be7449c98c85f2924b188c2f64921a5460f4a48ec1b921a924669878188922f0fc432892aa921b0e3ca564909872e044c725490789aa16b4ac98935020e05040c4490586b22b8a459c3c90ba51ff63fe88b3071a0e6453548f7aaa60ce2479c4e10a8123b60c68191007241aa1afc9e106be0142472c0b1016a170246fc0b129d1234606087089187489c40248bd82a20ce245bc3b3076a0322227c017089d221e17d815d01e60c62099c133110d02fe18180bf070122ce1c987fc915f4e7c2628690915746cc0c848a983da0322451c0f50359227e18183a92856519a44ac1412d49223eb4c878302ae003a148c6510521221e090802a910316bc26d833b067e0e6c0a0959290eb0c1cb1346698b5a1aac7c786690e7d19ce3bb8efe8cd319cc33494d490e715b4354486da17e03d409b4371871a0e84b1985ab03360dc2434c8050ed2200a3d8d6612761119e33086630191) (q (ReplayFast.packedGroup 6 0xc2d1872518ea000c32d85a108020f8424e85e90b3a131c1d587811dd20fa412d8cf08f03000c39285e90b42425c24e91b702be05fa392c7b10e4a196c00185a1093a334c2ce90b9023a1e023d8c7250006168424e8cd30cb616749bd8675004e1e0605d84328e4b000c32d87250f0246dc85c85bd05f6088408e86411d060ada3c0c00326664dec33a8725056e005c01380290cb61904741873985fa3322392c0030b3a000c32d85a3098d1276092819288771274726443399ba10ec219843519f510ee678843b2055196e00186110cb618fc2d0859d2a81196e03d80028c23049430845078c7e01ea27dc65b0ac61ec4aaf44e58cb658c2123c063048e11ba143cccd083a333a001c0030402396414343e987d227ac25a89ce850f0a1c2f6831d00064b2471a85f0850f000c14380490a0e42e485f83191c3e37fa143c5eb09ca000c14384fb040216642c494a3056e1816840928d0c8913ee31f84e5800613ec27280490c0913962f585e90006080427d937b0e4a19042728221045202746a783ed08ae1664320809d0b12131c15b4697acc21a5c3234725844a000c31d85991ca639a400184fb044a18ec10085991ca610642cf80571d46374c28184c71b961a1634285c918760c944b98c3889f7000c27d92c907f2250227dc00309f617ac17d864109ca49c227dc2fb2172432c36584fb0d511a16ad88e67187d18169bd86048c3b43b4490460b8f320f622d8d3710c1616c2309d0871991182e0b68c3e8c0b08841fc8d4e8ab702b405c82ea87d717241258c3b197e577c20e8cbc87d312cc25c89d2875753ac72d42af88a246d425c957884b332ac20f8ca882df17c433d8648812f025c65684391ef9025e21f84311951000e0018e591d16000e12c85ed07b2000c16f82e304b2025c157865b0d0a4a340b785870f9905be0b795412512166c30242af8006096404b8689055e191c94590bf298e37f430e86d31dea17aa157d5410bbe1b8a12cc09704b220dc001920307b2421c0784259812e000c1ec868304b242fc564425985ca011409b863f0c72209407a940f2516519c3694097812e17b400180970c2204641ec83d504b2197415786490e4617aa157c0771a624a2a12cc64700ee385c2ad413f99fa09447cd40978006025c18b908705fe480c1ec80f18d06130c32340978c220f641ea80450d06191c03b820d25161a3c69884590c89000e04b80031baa17c2001c0970bda025c18b8301236e000c74d8190800703c49648097062e1a94353908705fe0c7409483010be219ec15386410c8a19841ec86f7039e3a24b6d8285013a3a1c2c083d50bb204fc18e81830c82182400140f1812e0c74094831705fe0c0484391b71c9e387c2f8802b07ee1692001c1651cda000c39c4033848a32c2001c033048a326c62f8c77190630cc0018c9c806732546428c3518f200cc65640ab8b5e25a204bc0ab055e025c0b7858705fa42fc022813701ea0e142f583d92c8a08cc23c864501ce03c43e6416fa17e55042cd96450bd502ae04b82af0fd242fc08c80ab0bd60f840b840f187d24a32055c3d9055e42fc08c80970bd61c8c322864904fe08843f482fd102a089470b83ab06d609641758e5f0bea02ac30980b10f9a467c2c083d506f6176476f816e800703c40da800282df407c0b78e7718e233a43928c8087570abc85f8119012e42cc1ea83d90756096611285eb05d61c8c0ffc0b51a05027684086070c89025e2f48229055e42fc04e8641012e349c305858707b239e415b4097855e027432080ab044a025c73f40aba17e56f48299466812f027432082af05fa08a43f482210d1e0fac1ed90bf1d4a05942fa85e9044a0f0c2c081830b8e166c1ec83d50bbe176404b94c704b208cc1bd80cb0b92323461d8c5b18724dc41ee806b03fe1cec39b877f0e3a02ac3c08c67187f4db463447818f0243f463d40ab864a08bc0558c6a813b0abc85f85e90452089431d809d04fe30fc09b8d27004e1b6420b83d921f20ada61fc63b1c7d02768f98647075602721eeccdf270a339a157c2af07ba5acc1ec82af25163fb432482eb2102039c3e643dd855e0f742c0859b07b24a2c302d2470c910f76859933907aa0f64723928b07b90fae324864707d61812412c225235a191a157c3d9104a4a2c15785871cf217a43249081056d0abe15790cb044a3322157c3d5057e04fc4128e930daa4a2c3cc83c3061e160c36c85c7044a0bac87c8eaf016a3a8c11485e90c76191c69384192332372c76d8c5b191a44a42e48edb18724dc40668c5d03fe0abc1b48737064a08bc0558c6e904b0f649458c3f0c8219241108225104a332261fc3d50c7630fa66ed00b2002110466e4259a28a5a541eb424d84b24d2c64f824d1e9109667b482591e753bd60238d269dd3327c7ac84291ead1876342861d0bd51ca6b578fca8c231ca41ea43e9a99a18441f44edf9cee3b7a771c4751e193b7e1298cab084e32b2732ce65195d3b761288245193d39967bf84351f191d16066874498bb316c3b087630e361cec7328c5c9db709442e44ed99db232b42128caa9db310b421f8f809d8b3b14125825119853b1665782611ed13a7674e8cae9cf73b1419283211cf53b1692d8f729d7b32bc7c184291f193a367b184231ec939ae95b8e8c8b9317247354eafa1720bec19f833d0f06) (ReplayFast.packedGroup 6 0x138435441318032000c09892c90a5d04c600c82fb0b7a46dc00189210243156c1ec401980320f6200fc3df0fea289200cc121026200649bd801f24aa0ab418e83190f321fc42048482855b007c09082e3003204c4a5882ad05fe1026343910123790bfe92a84830bd2110a156c13126f60ab200fc12105c64dec098801f000610440bc940905fe0c7418c84a507a90bfe090937b00061b3417f80030d9a0b8c16f9087062e1a9c10a955e824304c400c81210876102492a850507c210541128e528a0b182c24144098c824dec18b87f10bd504869bd81310006103c619813100060484156c3170fe217c2098c3d926f604c400182ad217e0c6435386a511d20b8c6b68178855b007c098801926f60b8c156840902320b8c156804504421a3c70b8683272d102618a80030b16274c1ea8d5f2d5a05e217fc31502761aa2156c003210e0c7418b86a70d4a0c04707815307aa35b41564131a6f604c4320801908120bfc18c4409803e4dec0988409275a190400c8e17044a04642c587cd198e11be21e8d7c88134dec098864100320c5c17fc3011c2d0ab672385c08263000c00f801902620ab418c8121808a088409042ad8032007c098800306020ab42f4817108ae587a098c0030d9a0c5c35383011d12383a090c3150ef2528200fc59f0033000c09090b90b7a1b4400c90c521b6349a00cc00302421b442de90b9236e30fc00c945b1a4d00660018019098e048485c85bd003e30fc17d86d11a4e14d430b851f0c1e10ca00fc019098e04848db8003003e516c85c86410261007e09080030b7a42e4564801f05f65b9a00fc137003e223a15ecc4f04b6094479c41218242000c86d85a482df1a1461d85b082a731742a0413184de1c843e6412187b200640a98121063a42fc18c928b060204c492a864882634a2c15e87230c9104861ec81530032190409084c7000604c4022831502de149c219416f82de0464112843d20da0af43918644857b1904263826e82df131c2c59645056d04c6320813082a704841ec801900061b340a9831d06321a9c18082ff18be05bc1568193000614a40c4416f863a0c6435380030d9a0c0417f8c5f02ca1e6487785f5098e142c1e1830f0bd208a4112855b1b7a1a3c30391ad07b602c406591d10312472c0b7428f90760944237416f8f0230ec9b887b107ba30e40eb81fb092a00c439d87170efe03bc2048c7a82a70f6400c800302a6011418a8221044a156c3f0415380061b341ec83170d4e0af4843812100320a3c0948153081e387c316415387b2000c00c81210d9a0c5c35382bd051e04a417f9087281e131c310816f2c7219ec011850505c2119c0a985410a7a169c2a187711cda313c633d03b179a12cc6024c4f993a091465645ef8c9a398a282c4c30c9105be094831705fe1a9c84386cd281e4ccc0b783d4851f131c2c5856b2c8a3b7404b4131862e1c3c17f914482430064098864102420c7485f83191c3e0c046274121803204c432083d902425acc2ad828f062a35642f7428f8c825acc2ad8c4f062d04c61ec82011ca200642828319063a000c100828f0452156c09883d48a0b000c6e08505062a5b9a282c31705fe000c282840f1c3e04ca282c12100061b3410084e1236214142f84c5f8006162c8d8840f04524dec015416f8d9a59f40b74c5d830614da098c62d06024fdc0984c5ba2ca0f42629c40f0559313eb05817080330064625d47b000523a672383d480430b8c0bc84151ad900660018019217216f417d86d1187e46fc0108d270a5e23a2447c2fb0b16223a010c021003e3774a518dda987f0bec97e4c33863a0c64180817093a7162c7218538894b07b416d858b27110f9e7e683e718664234b3e40198b4a0f64001937b05be080400c80c507aa499430890bf008a4454252840b1a9e20e484a44a5894a274c2568644894b12944e9401987b2000c27082e505c64dec16f80c900320c7485f831925161a946b68c33186b4a2c32447f198ea1fc2619d55f24a9006600c83d493a7140c29c401987b20b8c16f82e526f60324a0482011ca2000c27089d3105a07b461a8c330a064e240bf853b294242341f08097187e094400c4c3f933a08c44e84c339866000a61ac53f1867140c6af49d387b20b945eb800307aa499485f89d3159308042d249d397ae44544e985030b15025e04b8e6493a7463ca71853892e71ca412580968e531ca44b98439087e3eea4b9ccc1086232f2394c729198525a693a81cc8e431414b2242bd857a4c2a221c3e122c21054344843d818e02d4175443781de1c5a123c247107510ce3e6918d0e4210cc2218437087a336a4a0d5c926c64d9c730428792820a1c21184351fc125067ee8ccb08523f6a28ec51d1895248611087e08f0337c441d84231a8200143c081b51bc91f863f09589005523ce92a91b90c8920de9868d02904b2f5c8344495892a122c6714815886a10a47dc47b1989e314a3c0cdf5084637da390c4330e4210e42188cf48e43338421f90048cb710d471d41318d4a36f420793a111e5000e00192b90261000e0988003024a44aa308d1b7210e0f02098c0030b3a000c3088131093b16842c141318006127432d8be721961b7c2ce8dd30d4a0c640988bd11d4641fc0bf89e10e411c9674b927f18d9196e00185a30e4a000c2d087810cb6167463a8ea08f03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9de1a98d1d0a6a18dc2f8827706ba2a6c4ff8a470abe0e64328941684ef0b8c38392a122d609dc62d91e4817b14d4559835d0c6e14d468e8d6d06a62a6c3268a9d096a157c35986d7017a505a6e0c64f0c9a29724fac397072a27d26b6cd1d1ada480c29a85991ada131c2f883ff053a59841a9835d154e2a6c25a8e210579140628085f09adb166429a8d6d1afb0d741a992409adb0d7429a8d6d06a6291a6b6c5350c6e35b41a989ff0732505a6b6c6512a6135661f79038949b19343278a4c9a9f0d9c4c44d419a8228224accd4f072e0e544ac4d4f92e20e644ad4d4187320e5c5294d318aca565268ec5352a35345613e872699fb55941ac8e2499f709eca8686490cc2116a383d39300861c1a674c3e30c891f263e48ed5107f112c0d0473ba54a08d441f45b18c0e14fc32245358a6a4b9418b82fb0be21cec67485b107ee18b2674c0031bad16c618b82fb0a6a4b942f8873b00060fbc17e8637063a041ca8986450ca61b542d890e499b30afc1774535a10e14d2474c23719b114d62f888e90a69339e11b8e9928fe3dd40a8920c99c74a9467b4ce1a50a1a3229ad1b70a691d5634196d688e71a0423986448a6b421c00186d525921d542f883ef0b7a18b49128637195a0c6c359855f020e14d23aac0030d561ff42f883ef25ae0d4c1b18b0d14b601f432882730dce112c3aa864904d2097c12b828c99bb1544a644cd7976201f45454ccb8aa64daa664c6470c8a0a0c063930c995b0d8c1a98b0e9953250434082b6993b0fc4854429b8d6e3472039c07700e602b405c829a8ce708dc3394c9ba59205c42f84c8d83ee307a121d1d51956090c65f4c859c26518a641c65109aa54aa637d601175658046374c7b823204a40154c79a21e020a53fca7f175e19445444a7f8c9e193453f4c7786962d42639c4b929bd31be16a8a7c98db299c3288b2698d708f49d696b498d308f434b81b898bf116c3224c5d80fa2f024efc4071a1d104e4ef841313b127ee4fd8a810c9a2a5a627c9a3069626fa543ca87145e0e345b04c4b98720f3c3814c3f8af2432a3ecc64f0fb130e6aef8815902a335a61ac27d1c391cc639892da986723dc2f8462d8c5a0ff42f84be197aa101c5f14b57818a06aa57fc16f018e20da564cd412d1a0012543c393070e28924fdc6510c9e2f324e9c02b0ef203cc29d4921a7062eba47bd09126f923a69648675062e0f8c1f286a5054d22f668a8338911f23dc1c048578c06191a3fcc5bd00551fd6acd85c505da22f23f8d113245d0d968a186b50d6e37e41b289e2895b12b468144438ca21fe206ec44314fa110c06e443b938e10ec5174703a6e24d0c21a87028fb30e443ec47c7aa2a422c92b43bf86fe4cdc1df4685a4aa45843224241818e090230bc6850c2d1dfe94696930d111d5e92a88f30e7300a4aec42e58eae1ce417247579fb6332c2168fde8e93551c9d2473b87fe37fa39cc439083e3332391d4550e463f742128fda8e47107c2188fe08e1b39041928eea8d0b0e2c1c88b6089a3031c268467789ce523230bca6f070e29f2309c6a52271184635183ec8c171a9c1f645bd8e1a04c2220c0b3016a1992215c74907422c045ac4427add211049ae8ce681bb0e4c4fe4083810610ac2de9005084a3fea041c08301ba40042138ff68b7b10c420f90148b63408c282851f0d6614d694b86d68a6715fc5f3429dadba0a72297c19b1d9d147e811855f0a0b2d5c1ce839f15fd12964fd8dc288a72f8454387c71711110e1cc8391145d10ee0fa81f3174905a60b480d088133f9c66884291fc509be17e862d0e1a09ba1f3ce151ba10bfe33d95d885cb33442118fe285bf182432342dda93a392a137c1310c59067e5f9819e83db4a2c67b416f850633da09dc6a50d4e07b442b41378d7619da090cbcb04be290a05dc45307d9000e735800280433e5c1258fd480333f3c1258f908007008400c800311de01ea001c021236e08940108003236e048431e40218032167400c80030176089499992e502763ed4843831d062e35941f086a5004102ee00c8003017651ec03d40bba6f6006433a8017004e000c09d85a11992430417e95890d521b242c586410176385c219402187aa448c2a081ed07bd006601080190006166409b85752ca104de368840880430f64137937b05ca0b7c00c800307aa00842ba819118e646cc2db85e0804300641378021045243bc00182e326f616641ea859b105a0b7c16e82ff0632248409b9645004e0f9c932862b11e605ba1f3c319045200642cc8137004e0f5406283ad08b630d217fc2e300064dec09d83d50d4a0bf4b3e92651c8e35b41f3864885bb390ca04830102b50086001801904de0b8c9bd859907aa0b7c843831d062e184472386a70d4a50242dc93890aea468c00b945d004109be16e822507b209bc85f8cc884df0b749bd801900060c54022843d07aa0afc17580e70b32166c09d892104de15d40c8939f0a661aa2137d645259e19042cc826f231604da16ec3d90032184c18b800305ba0f542cc8e3326664b942ba87f11abe184200cc0030032431436490db05fe102685c85bd1a4d0bfe00c8c4b05fd0f7e3ab83d885ff006400190c521b638cc9bd813b0d921ce4354413188ae192200cc019236e089409842ada5921f82098c003003216f485c91b702621b4417d945b1a4e) (ReplayFast.packedGroup 6 0x16b485448b38b5a22cc89a46798caa19e2734c6bd0b5a553ca2b4e679e7e28ca732c4b3243d2f062ac84d50b5a433233cc67927c522f60a688bd23052d965dd8bc716ca28c44898bc097972eec2038bca9cc32b9ca5c8aee9a833504a0b4e5f86ce263a72dc35d06ce25c2728c0512845393ea3f80f31dfd39361828563846e435214dc637226a16b41cd958f053513962b1908109c937761b3835d132508b628c822d2b1d24161b189048953486c89984a90ae24c0c9e580012ca103e636782fb1bba390c07c947f067a182430796c09c9743b419f4e41a58237acaf34e3f8ca6181c896948b21c902fe1d480be9c7704c414983d89c6b1b3ca3f833b0c42054498e47f182ae1fc49fc4e2f86be16ec80c8f891f2938960a88190895b12b43224e1f88ae00aa70acced07a1384e2e0912d2d91144605a85109c1f0eb496486330c065b226cfc4b91b3d37fe32991fa986330c441f92ec811309f48fb9539011218ca331c27d23f6198c1df4a358b5a28d26fec35306c62c326fcc2fd04fa48843839337004e06a26fbc44b04d219226fac7bf079a175a6f2c3632ab5376e97f92f89baf37bcae74dd586c60d9c4b04d2586ba54c24afc35d15e117de2fb895e85630ac41ec4a6d86ba0d9c9eb420394da080a4a7c027129d221e0f488868cd31af433440a7814e44da68dc64d25a91a6e1c3869a9a0f02b46924cfd871a346a443c8872ca533ee93190d897fb1af48324a7ba5925ab437b495f92b60e344c2493985aa0a42383c1db2a72116a2fbc3970712257a14ac27d23f64cdc2338cf6817b19540f04073852a1c1ca2e87c900e617c405e88e9017a0a543e485350daa57c42f883ef0c6e57342af95d125f205543f28e210f3a17dc27b447fa3ca11fc69048e987f233ec644487982aa5a9c918857511c91f2629a8295017a1c1c3e488790daa57c447485f107fe0fe4644856d19ce1c22474c0bd052a1c1c3e4853510f20c0c2f888e919111f2614a85350daa57c405e82950e0e517429a86370be22ff41f795cd24c609dcae8893925f2341c53d87c929552ff667e8bfd1a0f548c2ba81552ca2063401e96390046341a383c6d50e0e01ec9bb473b8e76322a6e9c1e1107e558a383c2950a6a1b5438395f0920b0d7456047078a6a0a5438380bd1ada374c482863706b21b5489b86d70fc6413c3f287b32b9e029c89a9187069e0f24329864508964114af44359a07e0d64698487986c60d7443c4dd38b321c1a6e1d2c91b8217c2616c649185a191a526c35d158524e6355873f0fca548436b47078daa4ddc2f883ef12721c1c9648295017a14d431b86d52bfa57c43428a4d027730f4afa93cb2b8604ec90688568e0f1c1c2f849058d6e1ad44828df897fb1b545fe4a4d99fa574249cc6d5052a14d4af88dc3127217c41f78295017a14d431b86852a464b2461e8a4d0da2055486a86a7060648c4b3e95c305da191a526c6d5149937461ae8a4a9b8724e42f883ef052a14d431b86d52bfa30f452693cb01792936a8295d09273370c5268939052a14d4af74a4d8be2548c2f690a3149a1924b668646927302f418185f12a4614d49878295127233f405e85f10a6a4c3ca9183031ba224e69648155105215d449c4dc3852a14d436a95f10be2548c2f686d51b8629343204dc38be2548c61e8dc29ba317c41f782950a6a18dcae84243a3aa090c64c4dc3817a0c0c2f8909707020ed4b514dc187fe0fe47174d6da43644ccaf683f90be134de1ae8e2499e333c412d8f589a3b44cc270840f0be20ffc38442b182aa0ac42ba9071032134461cd880093ef064cb45818893e727cc69b839713ed1f7e1828e98892313842b886d102aa559a158c57502aa063214ac0bd052a17c41fc92c907fe15b497e82b1092214d4280c35d1a6113f603d86408923124405e85f1052a0fe496483ff09fa1c22248c2950a0214d415880bd0bda1b542f882950c820fe496483ff0ada4bf424891cf0d065b5c1ae85bb00a21f7a248c5ed0daa17c432084730d1a194c31b90e907a10a5615885f1017a1b5414a8491239e1c9e2a1856b2ca25412248c6d5092201ec39380bc927b41f40c847278be217b432083d11b820ea468e45b1a4ce519c9529429067108d611a8cf6852b0ac42f885ed017a14d436a8d11050a38849018641092251446e08727052a16c484b9523259224f42c0858b02aa062402387790cf63d4432296ad260618249e5493da12e0c7c49e9625279235b249ec1930322594427f893c9b834fc42f892c90546492c32292b108cd35b62638dcb07d257e474b44918b4a0ac62cc82b10a8616742f8853507b2473c98781930abe58d213bc35d04ed0ac62cc82b0882758d497c87e50f3a4e0c27b849108250ac668885f10b3a0f6417085ed239e02f496492030e0e0fbc29a86370daa4c3c32086cf0b620f541d884670c425b048b484d303120ac2688c0bd0daa3444a6385f11a3a17b2688c5ed2bfa344268ec6412a4633243308663261a0a0c3244d1187b2531c0784a4d81e25814aec40bd817a16841a980bd0a6a18dc2f88a4d0b3a0fbca87835d0b3a2a9c97c8a9b0f922a8a636cdc118d92bfea918afe949b344405e492192422efa101c20314a51f263f586fb0fca1e2c3e44277949a295c3288ace817b14d46b68353017a0d7454e40bd84ee02f262dc637282d)) (q (ReplayFast.packedGroup 6 0x18d4478864f05aa555c33f48f191e22942486c59f00e523c62d5909a913f27541ad8ad0906318d402c889f27ca20c457a8a9504360e5416a864f20ae1cfc13487d70ffe5562418c059113e20c425c866711e2193c4fd8a5915162a1454984d70b5617443e1879d09e6168c55648f189724f9431a866711e231bca59924e91e312e49f2863511e20b54639867f1cf20e543ee89f915ce464c56e48f194b22a2c5428a9309ae16ac484953d13fa168c5404831897218d4333856b114a193c16a8e45106216ac57748a594b20d6c4c0489f8c6a227c02c8af50d5e2a5416a8395152a193c333924f0b3e319a44fc6350cce016425c889f05d231bca5985b10c9e243461445b18b62296244fc66711e23b7c24880590c6a12e43338edf26f216ec4ec86cf0b42227c0d58e79114a1abc8798c1d156a066c50648a5897218d4537854d114a2a42537c5d121121f0c32787b313fa2a44549891314dd2766320902f121b167c26348f180b218d4333859f13f620c452c8aef132e0b542d585671cc520c635789d88f0705040c6467d8d6e1ad45f6465786be426a1f3c4b907ce2e5c4188b9e87cf12e4743924e83fb4be43f586fb0c4a19541cd93bb0cf9016602c81fd07ce23bc77543e780b207f41f3878311de342c47890c514f22b6c1aa8ef70cae2bda478c05907ce07f43c188ef1a1605945d38b8b158623d447885d3218a2e522e9c5590ba5195e8c98aff1781174e2d6919317824c7c40587a90f2612ec2589187226a1e743e2865724b2174c08990f483fb01644868d0b0f0639a435694ab1c9207f4327873f0c6a0d5433c8af09c932e8453b863514e7195452ac64f255a5562486c3e7218a1e0c25c80591a1629e4486864f14e60d547248a5494f315642a68ef4921b243425c863506aa0b640288e44921b4a1c4864a7394e229cc53c85ad263d394e2d6893e9c932a3449f4d5bab5217aa49fc5d1127e5062486c4b91c92189c4868d5a9c93392448695772d3939267368d5b86f24222671c65523012bfe40587930f8a22ca3c1d54907cf016436583e721b6452455f8c210f0522963278c728f0723bc93784b91496193c3658aff114a26fc37085ab0c461e0a57fca4b0606356c57f926f0972193c8448ca18b5626fa452c6cb1e2e14ac19f82c919c50f9e74988ef0b420f9a3c1c2d51c89082e1058c3c87cf1b2c8a48059157e0164a34878324de292c32788a521b62bfc6108f3f283e07d41f34c21a66a0d547524aff8d5a275a452c05924de280c3c19469137e22942d581f714963abc31782d51cc522964df85bb0b56308496840599a160162031c21b00c50b7e7d182de80b323bc02c94c707aa0ebc9448cf6899b0f4467692a3099901664778058829757cc1988015004a229202cc6cb00b2281c0a590c525c60f641ea843d075e170cb9785a308de0abcafe95f2855f0af40198451096a0aba0a5c0590552052c2d18aff0be1052e2d0805880eb3c4c2f84059a1961b2c03a90c525c63b7ca6383d9087a11bc1ea83af05d65cbc06f85c3035601640c18331057a091c0198e4902950856a91816e80b31b2c67b80591fea085203ac2a91ca60f541d780748e970b54a9b40758be2340c23c8e8a806732843a5803280b308ec02c80749e3312d415e4f178d9614ac19e4f1587ee0ff42b64f13a19621ce36583ff09f20fe44394f1193ba0d845c641ed9fda07b2787c24b1fb13c364ea836117013c2653e8a95152224d45454f0786c22e945cb843b0aa2515a782ca7d06c22602727c6cf1c9d3beeb5b81929dbf33b49584de1873a16ac820819b1bc1368e0cd913f1226194c3dd876f23e116c61aa8a7c87530ea42d886cf113d2b566b094b4955b2a2c08989fc8c371b3caaf8fa30c35139636784e4817f0c0c05f926707521b3c952888e93e32bec1ad89f0940b2bd41ad89ec93b30d6c4f895191301275e76f835b06aa26ea4d8c9b113b20d6c56a49b193620d6c5028aad1b462b4a4d8c9b112ca368c4eb49bf9df60d6c1aa89be93730d6c1aa89b89e070d844c44efb957a0d844c746ff8dfe1e6a77cc6df0306392a49ac93507924322725c2fb1c9656ca1e2c54507893bde5ca835515c93bd6569835517053bae5d1835515e539a656b8355170d2b6e56d835517150f1673483c5241d3b7e55c836113153b761c487ee9db73abc1b089929dab26341b08aba9d9f44ec5b34a03a9f60d6c1aa8a0293d727ac1ad8af29d5f270c1ad8ac082bb3bfc876929d067a030c0ae43e7938a25d41f3863518e5292e525836106aa25c2525d47714953a962b3855913752afe55f836106aa264255fcabf06b62702501c54d13791e0e3c1836106aa256a3c1c96106b6280a160c7830037006caf993fb1dfd006e19e833b0582006a739c6bb0d7a2f4a3bbc6cb004a08ec3bb4ca58762056419c4ca18e9632822e7cca51ce6173c64a4ca584ae091412d8ca48a43148483e4ea3a98e39e2750c3072c593a664ee8bdf03ea28ca74bd3791c6d3a4e2c190ca9d171994322845b005205ba744c5bb26f2131c63383ab0b1240a2266c4cd2a0519e63eb88050cf13a1e1e7941e9d071984b694e7fab024682512d535156a0e5c5124b6b95ba0e245b54e799cf229641c58ab49cf30e541c48a6e9cef12e45fe48c39186461a736c6552551399e5c68e6717bd39ae2ac86bb080e) (q (ReplayFast.packedGroup 6 0x4ec00a80290e32570c9e9418f8212016403d83a9003a042402c800d0aca063c0de8757033e1f24871826b250217a4af2858b224e1df415b41bd8c72186a0cfc63725f21f8c82787e50f661d5c236945f09a61a9c618819f244643541cd92a51031067e1ae8e5e831f1b442708dc31b82420c15390e30bd603c42cf960282130034101810902230d8c52641098406003400e833313f2063c76f81090aca18dc35592f902221f9413b873e831f19bc1ae8a568223055431b859f02020b7c86a8ff527960c141cd90a31c7e191a084c203001a007419980590c8223c4080c5ed16c617ac1f99246803b00342b28637003a018c35986d70fd61f8c3de904f0f4e0404ae78905226a101c2d6839b045a1802080c01d001a1594080800d0c6e0074031805900f604242c0856502220d7402c807b075216ec2c0805104d904462dd856508260d7c32b841d0c0a4062084c00d0aca00742cf810180c600343e490e3082e016403d83a913b2082c2c48e2f1bb90076006820300b20d8c526801d0202160431b85650d661b5c3f687bf0fc6413c3f2879d0b761144a6d90330ba2027480c8109083a2482084c6cf20321074214900919f243443b88f15239e0e6cb39833c8203080c00686370aca1acc36b87ed0f7e1144a6d859f06ba2b3a00ec203001a18dc02c86410aca1acc36b87ed0f7e1f8c3d385bb08a2536c819801d0b3e160200ecbc917722d9c5df400d80b200741018c05001a040402c94a30c725174024820f04562474502410180b22fec03d8a41152a2bd489b83a9140a086c4788bdf0926044c96092b30625003600e805904063014031801d00b22fc45fd84db26f2080c602807b0d7a290457a86af152a25244a28c03080e44dc1d4821b16e60bdc0cd85910f6a1eec3ad87930d421dbc189851b0bc6179441981090222003498340638d9e528c31c945d0c3e0124b20401d80b2063c03d806314b22bbc50685ab003a2b74a8884d72a7a2b440cf81012be22b1426e8de103ee2ad41088740820301645778add09ae54442d5807b141a0c7c1e183a9156a41040cd81bd0f6a1cf44cb83690f3e055426f81010ec24b0471e871b0fb5067ea888aef0b5628342dd8581033e511c562401d80f628341cc8aef0b56007441895f1132e0ea42b381f521ae2ad43e1819b0e5e06fc03e859f15a10076577807b141a2b9c2a686bd033e2b140fb87af0e8e2be432994a30c720074644419f95de2b9c26d854d141a224c44b831f07860ea455a819b227e53fc730873d057212ec25883a503ea1c4c3b2836880c7063c02c807b06aa067c169849300c657c4a4893a916d25bfc5c686fd0922484c26e8b610423112c181961d0c920844afa44938a8615ac3e9815528ba11ee4a7954d0319018e0c7805900f60ea40cf82d306b6124c031826b8c1a276413595fd0be25a0caec426b93b21d5cafe94ae80c701640c7819f05a601ec1ad83a90926137426f826b00f6137c0aa84dd0752040404285bd11e65534a2f86a7064e3fd4afa821121da17c4324847b0b562a4c0318a3e89bf11b426ed4a307e65172249c9e913ba25bc24889b688db384c9588ca50eaa40f21f9c3fd1e2a17a448e822a84d70b4c02c807b07e605541d485bd04d623cc7a884d30d4e0c9c7fa95f50736084487685f10c8e19241f78653089611b440286f088db1e743d984f10b1e2f621f9c58b25e604e471b42d386aa016403d93790b761604a8282d30b625bfc10d8e3719fe3d6a169c3f305a61b3ca51863928ba425c10788f685a70fcc02c807b0b761604a8281f107524de416989d91eb50fce02c807b0b761604a8281f107524de413642d38b764de412b825b048a3f4c67c917d1f2909b6272826b84d6082caf28a2d1f2a115412581791fa509ae2f68f5b04ae09147e987551f2907c697981391d2d067e0c7805900f6067c41895f10752167c56a835b0d5e22944f4896f107a21044db89d5043616ac0cd86510966097c14887f319fa175497a826d04d60b4c856957509ba137c0f883f32432124c379419f831e016403d8ad50d5e067c2d895d314a2167c67d419f80b2063c9bc807b15aa1abc2cf83a9033e15345f58a91125a24c45dd8a3b16da086c32884b304be01f41488cfd03364ef43f985d525ea09b413582d309ba137c3ca957503e20fcc379849308d9067e0c7805900f60ea42cf819f0c1b1b3c31c860c833f063c02c807b26f216ec4a9859f033e276687195e50416116c51680c7016a4a2442b419f97e617c42f68c2d08e64a9401991cf0d1a0f44329839b033e4cf440284b30f662d924a9c07b15aa0d6c35788a513ca29442cf89d48923044c4a9418f80b2080c57d89f117fe51042d5849117ca1564a9e8bcd031e27e45ba85a317ca29149f38953a42a41020c7c20300b22ffc2d589f115f651042488be50ab22a5c10d835b12ae254c2dd8bf50b02464c2e98f5b1016301c87191e7230e1b3c27591210ca649c440f818f2da5124676f8afb152e0e54357849117ea15342cf89d894df194495e4a518a9a1944259961293b3319c4fd961291e315c43e98d6c906312a4a2e8d6c884f109c80f47af96ce1ebc57f420380b218d4418835d11e244dc9f98ae914a6193c4ec8ad72a22505c97c8203060627e472849d994a6193c3338edf092234c42d08d4091e320c42b284b906ba) (ReplayFast.packedGroup 6 0x87c1828c32864f002c00e80751a16160408481f127d600ac1fb8e3b0be107c6367814d10ea25540008e210be1042668585812a0a002c9f586cf00ca04242b68673064d042608491010c4616ec1af83dd03e233e421a8656864f342c2c0950500164fac384802b01fe0c9c2dd835f07363e140f8401d80ea00742d244138c3a322a00ec01d07ee17c4a63840d83da0f621d7ca3d110228da080c5ab1469007600e8075001604041d742778c8209da1d7c6410b020ccc0a685ed256e0642199cb6f005609de11385ec8203007403a85a500164fac365800b0ada040425881fd8056053443a95f30679040699c85e90d9630cc13b83af0eed007603a858317a20ccc8658641220207f4084938f0b0a4f9409c80bf003a289497985ad020238dc3cd87a32536413c3e58e31230e19ac4f843dda71e16142dd81f10c6e104a199c1390b062f4420b90cb0c8217cc0fe92f31c7238ac2178c5483fb432c08486370666377425c81fc80eb002c03a83dd27d2138438483dd07f2103cb0f845909210f7686d815685b71b442b68b7f0055055e3208b6f2c164fa40158157066a1f9c11d413587ba10a421a8ff880eb04d4005807505b610342f884b101820f5495b893c881b167c47442db801601d436782db060a12c427c86a885b704d403a800b0a060b6a05dc40d01750b6e06093e911a20fe42f883d507b241f416d449187aa0f641d886f680eb01d400581350922124a258c21f0be103069f480c0892719045b7960b101e582c5b7859f0bd620dc9f490ff0319124603a800b075204d43208b6f2c16167c407960b16de17ac535883727d213e445e9084826b01d400585bb06be12443678589075634ac8198135244a01cc7444135a7d217a410f88d1026a4c5a248c07506be12442dd86410756167c81986371d1104260848a04892301d42c4435f86be4de203ac00b07b20f541d78d0b00ea0a4c67b448f8b5642f4960446d9bde532c2a7866b21350d9e1b3924287e74f9492783f324f60f3cb7f43f38fde399c5f24367a1764b0219ac6d11d410b7e1f8950685a71aec2ff42b98a9a1eba13bcd190d51018e2d6800d897224fa005c00d00161b5416980630aea05543e980730626167c4a793770be201ec16f406380161b5413b807b00c504ee2038c9c80c7018c00582b928d204ec93186512b9e18dc2a9941684ef002c031813b0222193cae786b70c6e154ca1687eb0df609dc93184b505aa19fa13bc5a304ed0bde1b195e884ef018ca34800b0222573c2a9813b0c9e316a031c2d3001a0ac413b80630572002c3e482d3298e276213bc00d0b3a0034a6389f3001618dc2cc8d37057209dca0b42d3801a167400582b905ee396c31b82d30d66450c1ae86511a9d0bde1b3895885a7002c006855f0b3258d2005c00d0b3a002a04ac09513723c0a10aced506b60d544de409593722ada005c00b28d2003404a964b0b62564417b82d30aea1f4ca2e82e918de49dc10a831382aa17c42f683fd1e2a435411b860f001d085667d807d0c9e12d418993a304290c4e6c58c2925d251cc9ec42f7801a002c04a82d30aea0554478847a85bf50440c642d38016003404a964b2baa16c4a34859b0b3233eca80865109aa0fc42a392aa842b303c92782910c4608642f64095a8d257c452586cb0dba30fc47786230c76275c937864f1d5a1f5c3a580599d5e0d5476d400b801a167400680590562003402c800b0b320ae41ec80950be20f5487191e7230a33fc0268211a0fa062204ac6cf212e4c3c8e7818907aa0cb447b4059801600342cc805928ba528c871804926bd01660068599042a4f94751805907b20b3c2cd89f10c6a493c25a889e8017003400582b1001a0ae42cc809519fe4c3c2f8409584220034005809505720a9ca63859907aa06240a68335065a276461942a7a21a47342f8422babfa51942f8802705fd025604a8211801a002c2cc8215057208ac1ec821105d508ae32083d901c608ac67f83d502961c3a115cea3298e27ec32082a707b2038c9f2822b0312475c81e828e854f20b41ec4211875e0f52005c00d0b3208442cd94c7042a002c04ac0b10a21002e09c80670016372c8eb809506b6017441d8a0c842300342cc8139042a4bcc9f28ea30b36084210ac00d2c960aa44778d0b259e1b2c15c8215099a0a9c1d7830502dd0856b258c3f11de342c15483d5075e08542f842c986b62b3a15cc59b00190a9e8f3815c84db151c484426b9bda08b689d9418842327ec108822b9486291451886270caa1492108c21100ae0012108ccd70422135c62e8a92842327ec115807d04222752115c98104231584291400b80162602101ca912262410c54941bd8c4e02f2005c9d502724bcc04a800b12dd067e38a8efa831f09a482b41018b0a4e3c09c92f324b23a646fd405993e2193c452401d891e2792006c203001a00740808059226e042403d818f1062124c4fc81550c6e06f43ab895f0d6a09ac36b84df0fca517c3ce8ff5041617c41f7835d2c35063e006801d0a02080c080806312be018c33e86370dae1f8c3d3835d15c22d9c574410986ba4fca080c35d15e50076084801d001a159431b92f90fca1e740c7810082770d8c6e8410180b2003403d95f10da204ec181961d294e488c35482c92b9a04042698639253a4b7209dc08502aa06f447887572a9a)))) (q (q (ReplayFast.packedGroup 6 0x12c474082b6842f009409d8581003a002c03d85a3098e085c2f685f3044e10ca10bc01d004a04ec2d195050c4601ec1ea835f1a223a2209dc5a10039027600e8025001601ec32085a10b02168c26383d90bd6473c03d86410b4609dc2194081898e10ca012c00b003a342c47793392196188c2a180250b420f641ea94c70b460b3c170839b054e020404e86ad042e2f142288c0117de1aec09d4217842e193413a84b5026d09d65f68af116e22fdc1c493ee842f2f0c5da8bbd1d9e4f8a04ecbdb13ce2eb45ee864d108502060408907013a11445f4953d1771027604e83790b56195435d84b908422eca04ec5ef001a2eda040cbcf1ce64cf425984b9175d009624e90ca803b002c00e808111de57c404e8155004a5174a518639044e0fe434980011232009404e80810016517410f83e72945009600e808111de57c404e800b1062009425885f12bea089c18383031d6a27dc83780012b864f2a012c01d010223bc04e95f1106205540058217004a087ca088e210311085e36895f509f20c0c98789f70e2247348e780b32b860a8c94e93ca813b007404088ef02b244dc1ac809d0212085c36794a30c720fbc2d686bd118636e48544217810223bc04e801d06b205640a5810909aa44dc5e091930f521e4c3f6880b0f3a1f1486988b32dfe13ca04ec08100160274a2e94a3043e089c16d409d803a0204477814b06b244dc0058217043e5b6404e4217803a0204477913702b216b40a586c1080e0d64005859f19f612cca54933d0f8a0e6c3c98519028229ac19c4159ab9e575204ec92519f601ccaea85ad29521f143c38d590be10206040830500162dbc00e809d02b257c42b1864082b31b441828b6f043e18ec39d8217067e0cec13c827502b20ef204ec00b01020c1410f8025003a027436782370fbe3bfc19f833b04f209d40a883bc813b02040058b6f0c821b2c36f800b01022dbc32084b1013a21cca91409d801602045b78305043e0094b6c86410d9630ca040c0810d9e124c00e800b013a05541f694d7226e0fcc26383f919f60bdc22bd30f03190fe62548d1c87e705542cf818d027a12021f6c01d013a124c2bb83ed19f644dc08884b90ae24f942a1815501021b3c00583f30be217ac113845709ce0fe222bc705005615b43f3833526261fc21f9c64d27ca0fcc2f69229044e10041fcc40f28b248cc6c285a71a350fce1f786230bd201cca1283f287db0204005809d07ce1204273840f08ae0fb21f3c00b27d60fdc05d42f7a80a0426ae6950081830bdcaff40a787ee00ac0a6940f0319027606080810d9e0f9ca6b801d06b244dc249809d19f6131c0848017014e188c2f685eb0c3e000421940a78222193425c84e507f20fc49ea409d803a020436783e729ae0304249800b013a17b42f5861f22020004199814d12a9027689b811109720d6431184e507de17c404e85bb014e40648148423221e33e2272d5d12baa487ca8043e7818202046858580818302043678493003a002c0609549226e044425c84e50b3e33ec263864d06b230ac69594591b0a375c1f34359a26e0d642a695d489cb002c040849327d20b6c2f586230a860074aa49137022212e42cf8cfb0c9a0fe4a1280a721350fe608884b90c6257542d696131cc61abcae242db87f223420a5c90528162ea2040c493003a002c27280810da20554afa86a7060e0c0caa68d85010644dc32093e5022217b42f5818d0972089c27c854305b633ec1f0864d2466169c844408382aa15dc0c640818016007424984e5029654142c081110c82356c0418501264a020463c85f08103473487084410101044608892768a031f3471294f5014e58aa041c0b3018e133c04191cd0f9905ae5648df1083a05ac2808eb28a47196c63e451b89724c7a280c16b255e37a2269d2a52be60dfa1d7c41907d5052e249800b09ca169486584930d9613e4005801d09ca4fac2f881fd027a052c0c48001221a0cfc19c83032b85052e00e84930d96002c27293eb03fa04f401384f90be2150c0a08151030a1404181949f1d0251bc269904d07020e141cd814b052e120c257851b0f020eba28dc51b17fa3bda28dc28f0202564c49f8a388a031b2c0a885f10262082c280920d0675140630284570c1504d609a94be83fb15b40fe44f987ee3c541fe81fc89cb552432093e92c1600ac407814d125e063226fd5c30671124e249801d1a1657c2249c01d157e124c26ecc2124de12e402c8ca1127d133655f8c210972394c10a4493803a01649378abf097257c486d82151406394a00ec00b2406007203ac58b0ad61b44005909703e2089c2f491bf005648a4207912f065e14f200ec01d00ea16921eec4c707d20af205dc56d1051007600e807500160f7468580bb1c9a0f749f58d0b0902139c207813d10f241bc4fb4481a7d615b415640bb80164fac2c580bb043e0c1411b9380817702143f0802b0d4e3c5420780bb1a1250cc0ac85c087bb0f7486293eb0c822dbc880856d2be90f761ee86410b1644044a7833287bb1b448658327043e0c14258848105464f6ca428521067d0c9e9f58413066a00ac1fb84572c3e102c681401d80ea00742d241f1898e01cc71081f082130424a07954c8213131c0058109044e17c4039803d03e3319c6784109805605340c6401d803a1b3c68580750016160408481f1064e) (ReplayFast.packedGroup 6 0x1b3c2cf93eb0626087c0c6813d13a61c143f391130e31016600e808100b218e42cd859909dd016600e800f2c9600940ac80810222016408484d50a8e02140458cfb245214b4a2c8d8481170074007964b004a002c2f583ef0d7a1b3c8808f1506660534060833d0b5e4e0c1cd86fe810b0074007964b004a05640888059021213542a38623010a33ec1f8852d2ba25092042c59b0039020600e800f010215d40aa859908f5020600e800f2c9600940ac80590212052c36084070a8e166c67d80c107e233ba02cc5990039009600e859d0016007400783d5004a166c1ec84910b320ac402c85f10526198432340598d9e473c987818906623a0a012c3d905c20f5490185992c96190413b85eb20de166c914930f0421003e00e80590016009404085ed044e2dbc05d84e7081e44bc042800f065e0ab2040c01d0b3a009400e8059259e18e4af8800b075216642cd8081096217c411380bb09ce103c04292f10b6e1242042d2cf2be217641ea8521246102069f2862307de17a403989f1113e289432687cb0e7e01d63cb87d71ba5016600e805926720094367800b0bd6187c2f682272be216642cd91bf06560f5202cc01d0b3a009431d95f10016007405f86390d9e166466985870272166c02c85f1044e01d4741849080eb17c489395f107aa0f641d883312db606ac0b98c452d0901669f283ef0bd201cc4f8889f2936289432692ab1361009600e800b004a4b3caf8805916de480c2098277066a00ac2f584e707c21b441ea907d0a82176429e4059a59e0162012c00b003a00945b793392be2480c05f84130b3217cc2f6933919a6161c0f68ec4804b002c01295f100b3480c3204025803a16740128215003a30fc4eb805911de49bc36586df0a86188c03a83f10b36025203ac655080e1b049ac87a10f121ef422382510585009600e88ef00160aa4012840d0be100961548c3f02721b2c47786232632166ca919097082606b41ea8eff07360cb46e583d905c24794147896d12c625ac25a864d026d007604280250016020403a801d0116026c00e85a10116029a04dc5ed044e1a4c0008b6f0b4227dc05d8779081e517c50382ad14f60cac1e840858016020401280750bd62dbc00e808b0da213e40428cfb0b42026c0844085804a01d4005808116de57d4353808b003a16842f586d10bda089c0fe83e128be13e492392030959020604080850be2022c005801d004a01d4258822701aa168405340d582aa1b4405d840f140e0672042c081004a007403a85a10116002c2f48e21010a029e08485a319f6026e89b953f018102162f483ef0c7217d42d086d113ee27e439381070246168c94c840100e6103c63381530b4e02145e38b73180a2f7c57a864d1db902169f285d10f861e7427b955116d6346c5d84081803a022c27e4075801602145b7808b2be2480c012801d010217ac2d18dc100e90206042800b0be62dbc04595f12406009413b81570b16253c015910101010216005808b004a007403d8641013612c42f88227224e168c263813b0b160214015840f056d026e045801d00f6190401285a31b82548c03a408b804a1b4436e8025218a18ec01290db11de022c26e8abe8117002c04d84b10c76007401290db11de06c486582a9140e104c1938335077617c4113802b09ce022c19a927d2d9e131c05380d520fa05dc4e789db07e2045a045c025001612c42098335003a0aa42f882270056139c86d927d2d9e281c1dd88ef21960c9c26386d10362022c06a907d033a102c248419d89ce587c9cc8540822f336c1288f7c81ab0f0c18f833907a614a41498287196e0354291819d18761ec206ace23033a3b5a04dc01d004a436c04d8abf13ae168c04a953f137d026e012801d21b6002c2f485a30c76548c8658c91263223bc04d83d4814f0fa41ad8e0513d5026e64585211b960f72045c3e9097212cc16440258116002c06a85eb07de17b41138b6f004a026c0ac91370d9e085c00e80a719f616847328108814f167c2c080a681ab009404d91370116007431c80d5022e33ec26385a102121604a0241178b46007206ac0250136022c31c8359042e002c00e85e901aa07c42d0858081ab17a4710922507ee0ff42c08709022e13aa04dcd0b0117009400e808b0136168c0a581591ab6101c03d913719f612cc08884c70c4e405204dd3390117007427e86cb0dbe23bc06a80250016007404582bf05de5144ae1408b8016007410b86cb0116035425895f310ea072c3888187053e026c0e641cb801600742d188ef098e12c4af9860507d5022e005801d042e15f447786cb01aa00942f4873b1c4221d404582bf05de02c424b88f681171b2c24c82a32a46022c0fe83e520fa072c0c440d5803a13f410b8025001600743658279096217c411381fd0dbe009c2f886cb02ca035419c93b7030645649e440d58be212c447781b1254a08eca1b965900024bac06180c7054a17142639629083230e409a8c4b0e060a1c06a837903ae07ec39b86e904c23b0c2028cea84f323bc3658217004a002c2f4873b1c420cec78a90cb11de131c39d96ed055d085e01295f10d96452410b427587f6160a10bc02500b257c4477926f003a16842664025804a0f648e7809da30a17c2012c01d004a002c03d809d0276160410b85a3098e1b3c4fb81170322048c1ea832d237e)) (q (ReplayFast.packedGroup 6 0x261a108c00b03fd080e34182930c8d07fe0d5863f07aa514a0fecb4d068e2bd20fdcad1068e2ca20f8c45b0e0e2d5a0f6c00b28a5072e1298267194d04ee5518a9d153e04ec4c141ab833a1a24253930d0bd50606945868a81370f5c04d8180833b17ac24d930c830351e40c0826504aa3d820c0ccbb049e329a0bbc1730be243848e7868c82e7443c8c2868c82df002c642415d80ce0194058801302b50566ada8cc882af002c36941558016495a0a9c07b0c7e05442d1859d0b4217ac32584012a86438a0a8c20d05064a2c99d414d89aa151c296414b8732295209dc5450b5a13548c3959f100a202c3ce87bf254e4afa099c6352d61048e3f287e30f66413c61841218c0e4a32088d2a5046a30f2084c111024225d2061c0c30211048616c82d112fd045e08b82d905aa29c208bca8905a22e2a088c2d505a22712084c0b105dd04066668425199d017e02f8e0d172903e6063916281ab166c05340c1a4d25a4c2f040bf877e0afc8f940bba256439c0339239063602c44b440a7a8de116a04dc51d22e1025605991aa80bf0b6454740258832105c05a9776803b1284332401b872e0402005d2c90015003e2cc94648017002c007863d236d003e00d800b05f6003ca51927109fe0c62007c01b00160bec012801d001e49c404a8c7b025a017c8809228812b0bec110908719cd017e311800f0016006c367801d004a046409682fb229204a4867805905d231ec7408e95236e086404d947f067638d431081510306017c1cd83b30ca6119cacd80a7012a3b12053c2e91d8a541478585e1097e01d45ea8be515161af473f409b8c121912012c01b0d9e002c17d801d1c9e08dc04d91b7008a00948959271281e3a0427f89408137002c17d801b003a393c304823724e2138c07c86751d2a1912012c00b00360bec00e8e4f046e342c2c39427089e04ca00dc00b05f6006c86791b7217204740ae86cb00f6026c005801b219e46dc17d90b9023a05743659427001e19d401283630aad009617d90cf284e42e48db811d02ba1ac436580590c6e009408382190416029c447839b076633dc13486d70fca1e743a78e4114fe450c22986252095029e8db820b0442016485c811d02de030c1a090a3059a191a04dc00b0036433c8db82fb217204740ae86cb00f6002c00d90cf236e0bec85c811d02ba1b2ca138cd30016006c86791b705f642e408e815d0d96003c02c942718de0ba42c391270c8202fc6618fd52b5210bc7e040258c82440200dc00b00b2026c00e81070006029c00d86370d66025401286d70fca1e747204025894a0d8c63294168037029c005800300b2009404d94730432006c06a80bf011602ec785807515160b4408840bb8016016400d80030136029c060802501aa02fc00e80bb0bd6088417d820b0212045c1da948f107209fc9d3862b02423a448dd4121a7ea17142f0411781e23b140c084df22190426105949b00b2000c04585eb044231ec06e94730432041c0c381830bbe392c19c861108961164084948f116e09a407482cf02221ab427982dd0f361d0c85687a7040619440908b67177504465d88a3315162f8466b8c130521042607883ea81ab030400580250452007402c801b0136000c05380bb023208842f4924701aa2df40848543022104260058025044217a402c801b003a08a404d80a7000602ec08c80d501822df492395a90212044617f83b50c8a197430187f5115d0426001949b0176041c0c38183198e392c19c9153250a46ec07386b1073617143448653021213cc966879a82132f545ec85af084d0356923800305d230f466381ff20dd030604d80a70b4902eea398e9f19a6161c8938f05082e02ec78640a78016000c02c8025013651cc00e8221003604b40538de50b32000c0968637224e0bec1d585890182134c447839b110e20040bf89e0818316ec6ea87fd11460d9462b8651151a0d8c53b40a780b2166405340bf8c8217aa053c00301ba04b4053409b8b36002c0128221003a016400d82290b3e026c05f811900061acc31b810705f6541436b87e50fc61e7482787f909a639041b18b87170636ac14d40bf8c6e000c08382fb1c86334c2c3912725f21f943ce836302fe26ec6f589bc8137002c00d801d004a08842cf8003020e016404d811918f6385c320859b1e121604a8280bf01820b449cb85bb26f21a0c7e940c1974a2ea45cb9347178102fe2cd950500062f8c5c68bd517be1ebc5ec409b8006041c17d8e430b0e449c2cd809a817702ec1b089e513de25bc203807d1b5902ee4e38ba92c862e5a053cf05075616247868651014e0d844f689e512de323452840a7938e10ec60f8f0681373c440bf89ed13ca24d44e3409586c6559203ac6ad012a151c51d8075152102562a38bba81175a4c20c928d19c102165c68a331762572c5458cd705a20a446089615181d020626a891680eb0b441484059844a46da00dc00b003a1b2c00d82fb05823be48db401b8d960bec22f90b9003608848db4025a36e002a00ed0b90015003e001800b803a167402c8081001600740078025010a022c31c800f003a01642ba800b004a592c040808502aa022c2cc81090c4633ec060811100ea50942af8ddb020e0632045c1550aea166422b85ea80eb193400e800f2c960094311859927ca04243e5873f07e201d2042c1550aea) (q (ReplayFast.packedGroup 6 0x269482a89a10b5a067425994a905ee1f0c329878b0bd619141f7844b08d10676055800b006e41544d08037001602ac00089a50a9a0fec4ce84b30c9a0bdc4d4865328da067432240ab806e0096aa080018016009410280011356525c3718a830dba1b1c4d08543133e1ac44d3840723d642a42d789a2800300942ce8205000225bc36e85eb07de1b1c4b5949712ce101c3588a8312ca1b8c2a180ab21510006012800104ea525c3718a830dba1b1c2a186b10b3627444e591eb004a101c4e490a90b5e2732000c00104eb009401bc16f00060752000c0010dba1b1c3719497004a5acc2f691271ab6177c2ec8427068e047a000c205004a00044c094970dc62a0c36e86c712f2150c4bb86b112fa101c1f890a90b5e25ea000c399000208643288025068e00dca4b86e315061b74154854326820b7c4c54037840a00940b78003132d000603e845d00021674005803704ea20b460c8c0d04a6099c8779093181109d66079473184900de1318261183200dc605400180fa11742ce8291059e098c130824b04ea000401b9473194500066b48001188109d666390e71aed081636a816f00061b540ea8025804a525c1028215801629b4b084205804a525c001816e804b0d44012800b040a29b4afd420580060812012c2050b3a002c0018351004a0d6c4ff402580162a0c102800306a20824859859d02720d6c5528a9f0c5e101c02e8e2d004a3162104c10d02162a72102c59d02de1b8c54186dd0d8e150c1a8800b06c22c445878a11162e4b6c203879b0f4e37b458941df953e16bc55041d5801629b44cb83471355033e06680cf1e0105fe1188aa682f7135c091416d80162aca06dc59b01b603d20a4d6c3198d03d60058a6d132d036e31f86dd0dc61b2413a40d7880e28ea01ac215047e3dcc06b81d5048a46147a74021847e008401a80f481b316fc112829c806b08fc10a802101ae052401a80d9024a04740b780d102fe49240af40d99d8a45c406c8caf04b605ec79d80d10f3206446b991d7036a3ae206cc2450642094457e8c9f251632e41b68c7f23ae05fc0c8899a804300e48398149042a08fc8b38e7b1142227401a8afd0072041c18783ab004241ac0ea83a3074a03647b48f8d1dda397406d816d133604b458781df090e12242468f8b040a3e0a06cc3ab0042228444e8107061e092c77e8e6f1f9605b406c899b025a2c3c0ef8487091212347e38fc1040b5dd41ac41df82da442c38593ed0ec20da20eacf7304963eca0a4c21516f641c410a823f01ae0f2407aceed04a2323a06bcf7304a2334201ac21523e6421c85f93a701ea00d4102829301620ba40a981a8806b085401a8fb3047e3da415a8321217e041c1b5830f1d8a0eac8b38b7b1dfa39bc0ea816d074e266c3b990b70e3a1d8c587814927da0da201ad0bf06d60c3c10a823f006a08240ef8ec50756092c8b380e51dda39ec72e8f8d23b605b4450889d0ee6035c3b1848d091641441b441df847e08540ef4209878e077e1258f72806b092c85f9087008a08549d3836b061e08fc7b983c70556077c01a82631f2d077e36a8209042a08fc7b98e7b1cba077c76283a721f61dcc0b2876306d108260f19249233d00d685f8215047e00d458d8ec522ce39ea01ac7e9217e421c10a91f3041a01149d381070c4605bc85b82fd22720ec4285816501ea00ac1ed821904d208fc65692f9044a1f943f594c10bd21e746b98f7f09e601ac01a869d0d3e136410494291ee639ec72e889d03be051a1d8c215047e49b4aed8e7b16364fb45874215847e56b41dc8215210e0e248868ec48757098c1298f688753287432a8a1a8713081405f4215ab5a07b410a8365a49241bc033801300720d7ebad818c86b33e641258fd6842b08fc10a82bf1d8908569ca8191042908fe11f945306b243bcb5a914486b3598411f945306b247cc1af838904ae0d9446a82cb0c8d0d96a2983651e9d0e26b30945306b247cc6618fb300020d9629a902286bf098413386971fa908fe1b2823f04c2096c1af8f4886cb53649d7423f86ca536411e823f002a02cc83743659986095c64f835fa9b24eb21acc3b921e2421a10ac17f29ca08521a0c00b06820d64597434186822e1a1acc003068e2b5a1a0c34b165d0cfe0f393e10c06191219ec59d006d0cee352959884730c5475a41b9837208e219cd397051d0cd60058cac866705c429a43318a8e252a197c4b929b90cb6a288088864f01ecb1f91e526650c4e193831317510cae13e8cf6838719440e1432780062be4005834716a10c7e49396328627002c63b42a98016268416e834b000626f2080c00305fa0bec1dc902308120aa408040bf85fa02fa183ca1f02262cd2182c02f0062316217fc55521990bde2d69077230d0b761a3835113190b6e1ae8a9e85930d1c1a98ae68583127c45442b1804a56a420b9693004e057c39242af8a9615144c842ad897a1132154c43f085a3f82152ced91d790a6e56a8d611419008e0118c530fc10a3e32386450a7e5b7a143c6ad078909e67b08251197509de3279558826317b42f58049044234b41564089a7d609f48fd81db02621be418496cd2442022499b8663209a1c22132cd150be109561128534849f002c1dc423b8c9a423a11bc6472cc25b4a11ad6d12825087ead68cd8842f3ba47aa843f084a326210ac9830696) (ReplayFast.packedGroup 6 0x17a404080030442566c2f08543030e1a3c85f90b90e7204f48b890e4810304040394075801e013431f817300ae41ac032906f013601d4acd85e1030e42fa03ac00f00ae0134032906f20d6166406b85e9043218fc03d800301ba0cf4965809b27ea1064af28085027a28bc51d8a3113fa01d4040413d827a009c22d413d8162069cacd816b030e178206bd087045502a61a5813080af013431f800f2596026c9fa84190152150c2ce85990bbe1a34329813d00e617c4afe8313185a30f4134805704ca0f6412180d7080e2fcc5f58b971d922db202bd2cb2bfa30f42f883ef00e6526c34693f508324b2402b822b01d2180ca06815181ba090c5e58be1080e1ab42788a910f3e110a09ec00f0152177c026809b25964fd420c85e904160faa080d0e322b64eaa078d3f5000650340ac40d581ae090a054c04d0c7e003c965809b27ea10642ce8599020202a432386452a3a4a94b028fcd01aa0b94078827f0016147c76240d58c7e003c965809b27ea4b2412788b706ee1b4c06a40f1ac0a17c4952951d0c7e08441939289274e50a49e7837c815316642ce804d0c7e003c965809b27ea1064964868119524e442f085e9185a11fc200959b0b8a079c0f592a505da09340548cd301e2062a080c00f07b103c6987813d1952317a026c00f07b20132054d63f274e1ce2026c00b001e17ac348859d0bbe1b8c2cc84010bda4b2c04d86d30ff605bc8708192801f02a4080809b02aa0b8c9bf81510c7e18e4341800f0c8e005400984c30016013410883770eb1003e08080a905c64dfc078800e82ab02a40d6815081e31a0c323820322b502a6080809b259216740a8863f0c721a0cb6b80032102055400a8013002e0ccc64d83130152011c32f80f103e248ecb75930d05f6391c8118fe51d56588a0aac1510d06191c04d8101000618fc31c815504fa0bf4942815701a905560a886830c8e040494585f107c616642004151820216649234101a5921924322865d0d0617b42f5928b052604040bc8b6305fa166484b96a302a9040632286830bda19241498fed01622d8c00182e68137040404d81ff02a219140ed868316c505460ff809b0b3a040468992c904f602d406284c12a7219742db8857042216640bb837702a21784295954d0aea372c0ea427b88b64c349bf915f040617c20ffc1011a2605ce1ec81ec82a3004c01391e728c9051694293f48137002c689810103da026c15585eb0202054426084c50d02191c322814503fe0d242ef8d5e82a356e404d85f102020544062920302b35794871845a82a3026c2f8810125920f040ff86452bca1974683860281371664616809b2bfa05640808d1302a20b8c0f64151985a026cafe81590bda0404689807b08e656e41519545001602c41e091fd03d9026e2f481810cba4d6c15586851a2601ec08092c9185a054413d928b14d60a5c34896e50b32131487085db261e48a406492f11abe026a080c2b502020894af282ab259218f468980030eae06ac31185e90b320bcc167910f02e6178432985a705be408c28f905085bf000c1dc8722859f344c15a8101044a4b2431e82ab041657940018757035617a411080f105e616641dc8ec50a3e0b92080cd1300060bcc2f885ed08e60ad415585f10d0a344c0398599062e30b4afe81591c42040215ac003210e0bf411092c904521f8431e82b505be0b3c9d38385058a0d62167c2b505be08a42cc859d28520b3c29c853f0c8a1a042f04359a72a0d6429c85e10d0205121accd1305e715d40b742b584424b2417e82290fc218f42ce8df90bd60ad434293a724ae56b48dd96e51abd0b7e96482fd0c7a000c3e390be859f15d443642b580061674a148df90b3217ac84b86850352454c0f396e50a7106060c0864685572d54965429d807e010491c41ad8c7e07b2098c00b042a26ac554829d14d204c417e9087217e42dc89c8219020e2cd450f86ad00062c6c168829116522d1c2cd8b4d2a2e07dc1b3413180160a74463813106320c5c89c8129025a046410c822102e22cd435688c7143e2c2c53487f9165224e45a995d907c6000c5a381ad20460ee41f8852e8263000c0058b0b053a231c58d9023077204c42de830102e218b2098c00b053a29a41688b2902622cd42d0964f143e0864a39807d18220a42098c00b053a29a459486510d4a0bcc353838b118e1ab492987f30df6413c3b38e1904d2191c329905b251e1bc47e483130b4e04c431c8607285e188c5a98c671fe50a7600583cb2d6616fc9998225166a2ca463a8e21062e421c7da80032a46425c356829d05e62c2c5079023077219ec134966106de1e3c32287670d064e2c5a9421582ca05bc0018214815700941a38037000200941a88990806f009400080370696000c4e0403786a20096000800b006e0094055827586c22c52102c00b06c22c3a0cec46723f5009601280ab800602ac0009541125e1b8a055c215006d009605585a1004a05ba055c03706c205bc0ce9055015600dc0058b0d14222c440fa8cdd0aa216b435e84b30f861f143c5879303862a64b598a5b0ca2341423886952b1a308a0e1c00b29c906760558037001606745868b0f14221ab408681f503865acca728a98838728446e781c314b506761b08036815705bc1fd8024806f00dc00580ab033a0fec4ce419d801602ac37185430002))))) (q (q (q (ReplayFast.packedGroup 6 0x9ee13d835106c22c6213dc9a906962712132c26504960944631426598c2098472b4205840a267a048c09104ca32f2048c24b012109ce005826f868e2c9211ec35b134906ae1c98397162a0804088408f871a023c2d681690742002c25c80630a9a17443e187b312262d0ca0d8b4682d3153473b408f8b5a06ac23640638a9a018a01bd2cf006e1ca436f86c72d26476433640378b8e15fc01b857f259e1b640b4808f047a3d0c7a384231e8a44642e7423d847a30e4005826f04a23d9a137c60f275908f6967800b04a20884a0d823d2d263a32047c57f0db205a42bc85c71982325c65e85dd190e33140eb82290b3a349c0478c4d186e05d48ce81bb07e225920b4d2cf102a09bc64b863b0016000c3ba8419062a0c0417e84d1189a057c65d816918c509be00584351e8618ec9d6826584a23d8a126c00b05b62cfa0acc63f02b1082e1328003041616742fb420b8b3626bc137820b049a003c4da864d096a1bd473687950df626ccaa58dd284df1abc03a800304cb26b4005834b1331082e10586351369082e126862f041509364db800b06a62662123c2d90315082e85a89b2822f002c99f40579716015c25c84b50682166c5bb4057822e0ba4126863b1712082c02b8f670462002c5874057971629c432781170c6a093431d820b171208a411082e911ba443c1238b7704de166c1a0867f0faa413c12f8057080e2e0c31e86c90cee2c3c38285052c662e1212fc6050cee23ca02bc057197d091e2f4811714e20ba422e924d048e131a126c3351719091e887859d144e01f461b8d870872177c6c642438ace15841a0423988560b9211bc00300e908b68f590a88457002c8bf40a986aa02a20aec18502b9089e1f88e64842b002c6fe418187220602108c0f31d35081e0058a008407002caed41ff80164b5a0f8c0f7047107560059462839705b457d41b980d61d120d6c54312e506ae2a786688317193499141818c9e48220bcc5f11c4236820bbc1cb19aa09447bb4159830217b209ec9df1721044608080bd15e6480c08840bd82b205dc55186bf022204f405e88090f6e47ec13e81db0ca6112c37686eb0736169c8fb8383032a2ba402891e9218a0d04b06856f271105660bb8aa30d7e0564578813d0d8e02f4404876b010a0e8437686530c8e191419c823704d25984a2496a108223eb4511417782b22bc4685813c82b3002c0aa8af515460d444c890c515c208c42fa8c69017a1eb4302840702b2167c1a08051066105663338acb098e12d47c040bd817a04f60aa8af4817b02f409e85a315d20564a0d8af082b3199c5048111111a0cb40428a23033621a471440bd959618d432686fb0f2a374c1f79421017a2bc20abc19b258e48f2088c1770bda055c0ac817902221a5a0bcc17702f205642f8868514a6055c57982d515e2055457a818b0016096c55183511322431457084071eca473c655418b82ee09140bc417782ae2bcc0ac8af10c52438c479820b031611bc8c28177034f17242f48ea68317056487188f314a6055c57982d515e2055457a800b154608c47b28351080e50fc4c8417982ae2bcc0ac8af10c52294c16a818b1e9a05e400586968317002c0ab846f02b24ebc0c591cf0be1062e0ac8af10be21a1400582bd154608c479b8429192905e6529815715e60b540ac8af11e6605de118813c82df0d4403a415982aa506c57a415780162a8c0aa8af506a242d44c88af1218a2b84203863f2d86356c6874155801650020a8c25f1bee09ca09ec00b1545047e0dc861e8203002cb328b1506aa2a8a01fc03f0b3e5b6a07ac3870dce1dbc34d9109247a16cc1038d0081e31abc1ca864f0f9503a6005834716a5036e3278c2881af4434843409b81f259ea042c09b010a2d7204dc00b06962c12042c00b00062ac41a38b04810353941b08351153101d600a807380ea436c040807500e6265425c8599132102064c6807500e626542cc941b1322264ca7d8e5280eb00540408085131201cc03a8994810b026c2cd808481ab08b45b3409b81ea026c9679334813703d44c5969f00e6265440b80d5065a25c4327898f0136168c4ac40d5931601cc4ca89850b46256c2cd89910972263c82085ab2439026ea4a83ef284217ac4c9862314e501ce0398015001e18fcaa0407381b6262404d807301aa53ea039c45d096601cc4cb863f20aa263417b86530356191206ac0d5283a265a06ac5650137003c4c84085810a262c4c682af2cce26442c191930fda026ca7889968137464c40591870ca61b6c4c9931f095e51b2042c98b131a0abc35e96671322265425c90dd127e265c040d41b132501d625a864d0d76338c03a92cf023d01d64c885ab131d01ce36a801480af09447b2404d87e24d42024c30f03d9011eb0485ec80830c1c554403d82de000c00ac21503a9003e2cd804d002a01242f58017001e4fd422d86450d02015c325803b008208a496480e90c0603c40f640158136003c96593f5083201343258073002a30f418985f1007a01d403d80d507fe1a34021804707de015c00b92c901d2091c30181e5067e17842a183d72936054203ac5f108e617b202bc00f009a089c2f880430c964a84b1f81ec809b003c0268057067a01d4b1f863f02e501d602b800f009a41bc83580650c7e01ec0bb8653067a188c965809b27ea1064964807500e6) (ReplayFast.packedGroup 6 0x4eeb2983d48273059400a80810036140c09c408180160594040402b80560c24b5c407980f2387a09ac6471bc61922078cd2f0a1e36ba05ec5671b3d0226b6582091426043c4ff403389d214ec07e86a880371b8c31f8003026a03c401992492196006c54f8063017a0224a0c88070f260cc409bc5991539022607892492196077a00dc0f1026a00cc37186df0d62492400d8137155e450444286550c461bb440486fb037a2b1c13b85a30112293a09bd249003603c409a80331c52202437d81bd158e167c569859b0275006e09a80330caa03c400d807500c602f415a85a72832201c3d58784803700cc00d94d92492432c0b282dd02ca050a09ac003026e04d407880330036536492490cb154e01d40a1c143080e15541588e8f2cae38aa09bc0f100661b7c35294d90dc6432c001825f18d204dc0bf85e9256e054209bcbe701e200cc36f86a529b2432c12f8c690be205fc0b7825905560a9209ac0f12492000c57240f1868e04dc90090cb1182085c36f86a501e209b415a83d507b2038c6d382bf052a0baa078c0f1026e432c9008b3324922cf400d925d169503c69008179026e1b7c35194d92492432c2cc85bb08a2167c12084c7026a03c404b823d04a233e211ec23d087210c4679423da00610fc66f4217a196480409b834706b626a20bcc6e30c7e04dc187803300365364371924921960d1c59e85e92b5205bc0bc859d04b2166409c826e82f34924a6c95a90066432c59e840716960aac2a6821704b6339209bc3472196492400d8033026e05e4a6c95a9047a1b8c2f493190b321674187813904de0d6c4d0426f880e314412d8e00847b05e401990cb04de018c11e426fa49200cc86589a11672159c00685ab166d05e609b86670dc605bc2f49249219629249d281791c2909b692490cb0e920ad212cd24921960ad40b78748826f00cc1a386af219604dc031826d055e00cc32a86e30c461b7c35890cb04de0962157c39513ea1674531426f8cce193c636859b14c509b633394d90be209b497b8fed058d09b61958cf725160f6212cd05b0e7e4b9a09bc3470d5e00cc37186232492432c1ad82a904da2ce425c82590dca450409b426da492432c15a83d9013a1d2212cd24921961b8c019801b0c4612e4736864d163e167c5958b370ab2123a120c3d9238a14241ec812b20e508ee2a3947082a33a7412c8439085a3dea078c417083200a41204033a9b2432c0a8823b055e432c37194d902a218fc13790cb249253640a8826d0972432ca6c8151006616b40b4854d05ee17441cd86530f7e03c41a38a650be24f7c32342af868e2d22155c47d098d00ce371816f2196536405a823b249217a42dd8379006508ee2cc823b02a2536437190cb0c7e09be1a38b4e84770544a6c90cb047619342cd826e847716740a894d92492432c11d8347166108ee11d826d868e2cea11dc4d5068e09b450d4151800608ec0a894d90b322b6211dc23b0dc6188ca6c8003022216b41558acd0c7e2bdc2a684b31cee19348d48e448557000ca6c81510b3e2b6211dc15129b249248658b3b15c62f4c100835113c50546a6c924902a2000c57141518006006c11d90cb2492536415582af056a1d2492490cb02a10ad692490cb0bc236840b7910f0be10abe5058aa500ea4aec2d78aea8557006c2ce823ba4ba04420d5c18d032649b4167416fa39e0f62085d26d1889006e00d86df0d4a041c18c810b068e05ba05ad067016905461ea83d91d220d9209dd24915ca0444276872b1b3653e449f410ba492432c1ea8da107b2038c1b240b5a75e0f4a00dd2012196054409d801b0226492450a84d5021e2574a6c83a9020e06340a085472b3e16bc50b401b82a202d400d813b020e1b7c35294d92492432c509810b055e267c936819316561c44203825f188d054605a801b24024924865859d02a22cac5998063068105462ce810724020aac05a813b2492432c08789a1056a269205ac01b0276041ca6c90cb1662044c0878a1b0556269a00dc13b0d5e480408386df0d46536492490cb0b4216642cf850907de006c59d8a1b164a2d3c5a48b43072e193425b929f10b9006e36f86a3020e432c2cf85990a12168409d86af24021ac435294d90dc6492400d8b3916822d2c591823d143206ac2d786550475006e1f786af00362cf450e88c1164e2d1441b8da3018e02d4584829514ce0c440a8401b8c46006c0318b1e80371954357864d096e39b400d90a08277480436f86a5020e0c6437186230d62536492490cb154a2a9c32a813b0b32167c0888a9b00a2497a09dd0cb0dbe1a94083831924922a7409d810d055e01d493690cb0dbe1a9418c9249153e151c0c982cf8e223112155c6df0d4a492486583d507b2063415582bf24da07a400994870b464a449cd42b5821e041c865806313520f541cd8895031904ee36f86a506325364371924921962a7454f89ff154a13542ce81110b5a151431f8aa70caa567c3c1813a855f1b7c35281070632432c10482af031a01d2157d0cb0dbe1a9408383190412044c0c6899e8557432c1af83d485470fac2e783150f1909fe2f4831c82bb506c00182e90aee057413f840706962e5213fd41b000609fa0aec00302ba08c413fc34b174d05760018f6504ae098479b8cab221a05740c380b30162118485f83b680bf017c16a814314b5)) (q (ReplayFast.packedGroup 6 0x1b4035806f11d602144338f4b247a1aec3b5846b0ea242d40c08942800b028404380891a8a01ac038806f1afe51440028d972b861f3a002c071011201ac04380051b6e05bc07a40058b460284a288087011235140d7816f00e201ac6da89471b2e027c36490db000a150427483bb17ae35746d985cd01190016285807100d635140d78d291b6a02640e38415000a3574013867702ce0eec9c48bd70aee36cc2e6883481330264052807100d617d430a81dd1ae1027e043806b00e20224a288d45128e365c05081af1a5205bc6da809f0a2636a48cb942125190286a288087011205bc0358071018e351406283bb020649d40d78d291b6a510c6cb8645095636a435485130d92027a044c16f28a2021c03580a1018e031425384a3077a043c07881af24ea4d4c22a86a901121b2c36381d908d6411c0f3804c814305bca2880870142043c894806b00de251c6bd85a300de01ac89481af1a3e360429f80890ad2144c04f410f810e44a4a28810f229e0a7a087c06b010e01bc6c1816f021d03c60b7808700da01ac6a58d4d0dd234fa050c6430b4605bca28808700d614fc986845b004e05e40d7958b0112076404f81e71b5e369407881eb014223aa0f5c0a70f82501a0f3c09f00d61ba46d885131a6507660358d9d1b2a348c28989230b56247a0bcc0871bb105be043806d00d641fc0b780b1018a079c0f58d450b46073429f8d430b764c243fb8ee3185e10a46a3416fa8a2021c9cc907f1a8a49d49a486a8821f36043748d7a81eb1ba46da40a391ea0e7446940a1873a021204fc8e1073a2332043c08703de0a5c91a408d80da01c403788eb126602141a094312479021e0e4808d050a026404f80a1014601b4038806f02de021c08788eb120624cc042864d247a03d43b6869523f1043e036807100d601bc05387912416043c46c40878392021c0bc88eb24420c0c17e88b5068a04420bcc06900da01bc0ed827d24a2191c75f838305da3aa42e68ec082df01b4038894311ea24dc0a192190b561ee440593c3117e0c0c98d838507360a5c377966308d5043e465810f1201050e036807100de23d44698937021f42c491e40a780da01bc3b380a711ce48f446740a7a15a01b40389218811306bc29f86c926d2150405380c526a501366ba8dc70bfa36ba004c8c90696226a003c0070b3a001c004801b000615fc2a18089009a01d4422810d242e2222026c01b0ae615fc2a1859b02860134408944f105d0136036806b021e485c02688550f4a1cd488b414380da01ac426882311fe1cc488b4089800e002400d857f0af2000c00988268013022443580070b36242c328800910b20e6403680710b3224ec48d91e90d5a4172044c009000e166448d80890eda050c46b859b10b201b4038806b127647a43dd8735222e37e444b414380122164036806b00de0dac1c693c106e60dd444b839b05f223148db90b911460f4c3cc82931a75022603680710f7247a449d40098b3a001e0bc81430112235c10b807100da24ec0b7891b23d21ee4405813b108208ec49889f9118a58cc1cd8007112e430417e91f3274e42fcb30942910725454445400780e201b40bc8143127605bc48d91e90f72202c10b813b1082022446b823b126227e446286bf0dd6194c3da84d705ea09648fd8009000e21ac0ec85e70fa1076605280a300da0e5432c81d884b305e40a1806b00da01c449d816f123647a43dd8735222e21643dc880b042e506403d8956847705e40a1821700e201b449d816f123647a43da87930f3e15149ac94fd083a37b2044c07100da05e40a1893b02de246c8f487bb0ede4f04044421782f2050c2d5893a82df05e40a1813b1082080444b800b068e23120a1c003003601b40a1821702de08ec00988270ade20ac8a887bb0ede4f0440e94c7068e206a11dc01b0a8601b4038807510fe15bc44184db0b5245443da879305fe11ac85a832f112105be00d8543242e05bc03a810d108a08ec2d1887a8477006c2a1807100da52620b7c07100da47a43da879f0036150c85792172586044c40885a302dd085e0a18013105d050e0a1801b0afa2444862891f2326202c4a64143803615f486281650a8601b4038806b02fe1eec39a8209042e243c85791170286168c429421780da55fc1ea420982fe1ed43c9888310fe16a4198941b08d505fe036807123d241144874179929224cc0bf892309b601b403880030b2a04443dd876f278205e4042417f8036150c001856f218a05fc08841798036150ca638003116a04440bc89230ade43140bfc341106a043c90b41798d7e006c2a1806d00e2136c2d7923f29861ed441a879f0f2615f428a8341080e4264aa5846a8287050c862816f87e2208a0a1c3f111fd04ee001801282730d4445a40c980d617e42fd8db10c8615a2044c003112d0206005884680bb1e7c11d401382ca0204742808101120d44005835b10e20f641ea801302ca020404483d907aa002c891805d01ce02040448165002a0f641a880250d0e006c1ea82bf00160d6c43882c1066e168c0ef8573098d017602e83d502ca002c891835106b64cac064859d0221032625985a31535004e15f800b02ca372cb0681e9039a056c2d180df002603f40649291070a391a044c35106b6059400a80810036002c4ff81391b96017409d856f0ae6022408881f51891) (q (ReplayFast.packedGroup 6 0x23ac036806b0726070408390bf02221abc0298341215a167c481938b128609f4383863f22be1922029c933000e23ac1c9806d00e201ac27691e9011a1eec39a91170382014c0884029809a0024002800700da01c4035800f00f2239c47a805523d21eec3dc87351016445c43b80590b3600a46fc88a108d638a44644055801e001c47a88e7001201b446d80550af244fca6c865508d501e6004804d0132024c03c80090b324b3c487407981320e4c0078005000e01b4038806b00de1ab48f484d70f7642b40ab87350ede445c0e0859b020e02049c580791bf2224204cc393001e0014036806b00de24dc2cc89110d5a166c480938b0c9a1d9c962923d111237e4467409380da01c491f87b9101616bc26d806b00de0e4c0ab93c3227e118c32981f323f6082cb25889a810301b4035859b0102232c88b90bf10f502062cd859911f90156004800711b6436c470404d80aa1ee4005804c80ab0024002885500da01c48f4923f10a2436c429404d800a211c003884b0eda202c0268dff2871010e00280070086212c42a80930101010e002800701320e341c983971192239c43b82fd23ea30d41cd90b900aa2282015c0430055026604c806d00e2027c8f6872d215a48644448345001622c204fc009000e01b4038806b10ee239c90c87b70f761e5439a876f222e4f0446d88c904fa167c46c91ef11ea30b49224099800e01b4038806b0132239c90c87bb0e6a070408390b9217e22841b888c8813301b403891ed0e5a42b490c8059069622c204ad0c511c10226005834b108d01e6036806f11a648f447a404d800a001c036806f109248f44254029844a598a004c007001100160038005001302a447c4005800e16740058009005201e4026924900160024014800500e202240498dcd10b621bc45685ab0d5e136c82f86510b46229a049c39f00a902260368071116a55ec491404d8b42013203cc8b1068a222202ac06d00e2486489e9632809b150c005800900520014038804d00aa15dc2d1807901122194488891f19062402044c06d00e205fc10487b90d5e4efc3e580890ca252644304089868a229a03cc06d00e224cc1a0949912050156036807110260e3c417969f104e47a42d187b9104619443e5404d80260026005800905fa0c64004804d0346430417e8029025e05f403c809300aa07e4044409380d201c4035806f1aa63574140837b28de069203cc07100d601bc83f8055011207e46a98d631aba0dec3218d570dd2359a02ac34b1169013600490c105fa00a4002806d00e201ac9d3838524ae56b4140804d023a04bc04480551d6234d403c809281130d2c40d405583f204e2026c105053a4702014c8e7001622844758005001201b4038806b0052430441092190b561edc3dc87951016168486188db0736157490991f3020e48e42d1815311b2482c47a4029868e21da004c00b00120014036807100d60ee4014805511360e7c0264055800a002401483b900da01c4035839d009b3b440e48d96805301b4038885f119223ac450838b10061db43dc8027a432239a004c00500da009c2d3800b0012217c46488a10716200c8a691e28013002c01385a700da01c40378009247a4bbc3b686990d7e1ee42cb88b0804f01bc013802900aa01ac0e48d80804f009c2358029000a0134aaf8098809b00a4013846b009a01ac037800b216a0ee46bd92511de617347d04027809a01540448027038a00a4037800b07723bcc7058175218a206c1a58820811300a4035806f009a093c6bd404d810e002c0264087873e0e84464404d91420e7444d4027800a0134013806d00de16b435d88cd1e962382026c5f5083600a402a804d049e1ba4329806f1de6021c7d085cd01410136035806f0ad217f46b586e9228e35ea014c055039200143218089012a00a402a944500d636746e38dbb014619c41748d8e80533e8c03590b52b7202942358283009a00a44794095811200143218fa300aa01ac24d8087012a42d423592550099025600280b2811301540448005013e168c04a943c813f168c5eb4089800a0224adc8283005205147d64089813e0224002805505d2001404c944500d6029c2e680c700d6028c6ab40c78ce23552053c06b0dd2366204fc1c900a9022602a81c9000a009c321806b014e015404f806b000a009c04486431ace126c321806b0b9637142bb80c70167133cbb780b32879031e03590b508d649540648dc90d0e59a46c982611885027e0358005004e022432181c91836031c25780e1013e42d4235841b01923724343824b1b2503862d6886305ae2382063c64300d6029e6df85cd1acd027e2d6892a8113190c7d18d79010e3bc42e68f9280ab0224321800500da01ac04f8d4b1dca02840438ee1014a015476586710285027e04480051f46027c05382bb28d5029e036806b010e34e41258d3c810f126c043409f800a01b4035809f1a8e029402a8ec71d6601b400583cf0772228446483a11da5029634695b922ad028600280a0813f001404f80a182b2026204fc06d00d6173404f81430d1a56e48ab8d34813f028404f85ab11cd02862d58864813f01ac0378181014e1d3204cc06d00d601bc04c40898112191a04cc8eb010a219c4a1923d240e0602044c06d00de3b04253865322520014036806f1d52009c2e68ebf010f11dc07084c8804f) (ReplayFast.packedGroup 6 0x5b0c1188089041e14ac25e831e811339f48399690810f002c0fe81cb23d612e401680070f3a1f0c686402b8262002c0fe804d096617ac2f68047248e1004a918b630c92076c1869589240629ac945802b098e0062040c15506a6002c1ae8637153a0f0c01685ab02ca1acc36b834f0fca1fb43ce87b30f7e4e0c96095270ba20fd40d980ef03a212ec38b4055805a015404080890c6e021c014800b0b020554046c59f1bbe12cc69240898112020402a8029010e0232049d533096a053405787a0811b002c2a18b4d0b0216ec2cf80771652598425987ff05ed022604080550052150c0058353011216040fe859f009a12cc2dd807705ee59843ff40898102021e04385d900ed021e00583d521e217b2041c00b0105020602a8080810705545a64081805216bc0164055805a002c2bf96ed00aa01dc028834700fb16ac2d78b3880ef01f4129824500ee3d7203ecf9b04ba099c1318f3d196246147b54055a166002c05a402d801600b4038834706a20d4c11b807d00aa006c862941b0afe2bac118862f01025bb40288c691f350206038834700fa00b41a88353046e01548628adf28362bac00d857f022218fc0318aec80fb000c016407985fa421c70e820d0fc101c60058079168e01c4016807d0276268a03ec00b28362d0c00d8b45218a15fc59b8063168101e60058079005901c6005802d00e22d1c03cc35d00062a82038c00b216a2d0c31f800f0dba0094a708b410d922cb42f58b3707de39aa036c0050ba500b6005802d16260d5455083630152020403e806d0d8e42d4a6c863b2d6656649718b450aee29845a08b2d0c9e0a1c59b406d805a002c589835515420d8c054808100fa01c40368225275a29840418b450c7e003c371947d16825bb403c862f00ed020e005802d16260b441c8835515421aec31486550c9e39fc33c839b073a1d3c1458b0280db00b40058b1306aa2a841b180a9010201f48438b03073a2fe45a286290d76002c9f18655101239fc37d8a61037a16fc590402d800a020403e834b068e0d4c5cf88e3157a1afc03690871f6a2d6c51482f907420e340418b9d0c6a506c03882311c520b4c32a8805100e20242f285e3004e1da43af87ab0df6065c0cc836f06520b0c13b8269028e29d401680d881070d2c0368347157a4d04044406d810201f41a9834b173e021cacc8347157a4b8c5c28b990ab202245ce8635044a29d4036864f0106398ca6c857729a5020e1a5808701122e741a38abd010201f41a98b9f2b322e649718b85044a01b4174855900164eb40388231010615dc7b4408986a60d2c8ff8b9e810f0d2c1a38abd06a62e7c00586a50d921b1c5c793ad00e222e420380830c7e1dfc68740838c5e08c45c78b9d05d2195403694831ede04847b6408180160d841a88b1280fb002c62740798016534c2d6834b166d01de09f8f9b230a3c3a038c00b17360d2c5a1406f815a02e4177406d85aa0b6453a406b863635948e84069a2f60b341958e4680b30b1403b88aa80ab002c8e1405380162c2c1a38ab4809b002c0fd403381d2072a015c353068e409a014c2c90499009e35f93cc802b005400181d480132b44506807d14b1001e56e938315dd001600383630009001e0038003000a0d4c002800b06ba21ba003c00500160d4c450400580da01c4035800700520134029885f07320014410800911ea003c47581f5037e1cb485680268013014c003800911b60014410804d00561d4c3df80bd0b3223aa015c00700a60134014885f073201ac037864f05aa0a32004c053000e0134014885f073201b40358005104204340e0872d00e242b401540058012014c0038877000a0d1c450400980a6001c00288a10052217c036807100121cb485687672bc6232485b88db005747a44734009809a001c014805310be0e64036806b006623aca52802b001100ce003805300120014450804d0052217c1cc806d00d601bc0e08107217e232404396a10ede203489a8094800b0134003802900a6217c1cc800900da01acb2588eb00b20704083808311c2001401990bf1192023c02a400580120134003802900a6217c1cc806d00d6592c47580590382041c04180050afa06340c985bb29a650a438a8d4a80b31cb4856800700a60024b2588eb00da01c4013405591de23d2029c02900a60d2c005885a80a7002c004806b00de014c10c805900aa06041a59235117d0166029821b0432002c026800903ee07cc1a588b510de14cc40d405385a201341c9806b00de0a2402a81f300a5015602687530e660e4c036806b037d014e02682d1072601ac03782890ea61ccc8f6800b00a60d2c45a800f117d014e02682d1072601ac03782890ea61ccc8f6874d209e002c004834b079222d440d93e32b321b1c235404d800e0014044884a808716a482284db0d82101c2a694c480670014003806d00d6212c43b911711b500ae19d83188053010c004800700da01c4026802911d624cc029834100561cb4856923f12461b2400588b5069a4b8c41a402b808600a40268053068224cc00388eb001201b40158085073a52e486d89228057010c014804d00a60d04004800711d601b40358393126606fc0f988350afa0704083800500d201c402a923f0b264ee449185a70b3e14243648537006614ec29f83e1285200ac6a240558012010c014804d000e)))) (q (q (ReplayFast.packedGroup 6 0xd540058001068e0c3c08092cf162200b42d781c32b321b1c58b857f0dc618fc58c9419100e20243c986fb066206f408b859f161900061a3835b061e002c0168007134a0d1c1ad800b003615fc96789a10b5e00042a1863f283626a406a89a68057002c1a3804906b626ac18780328023119c0ce91890c8d00262be801a800f00b4028801b00660d1c1a980070052004456e8009022216a48c9880b2282430a004c0510036001c0148033068e0d4c0088add0a8e00b40048a0d0d8a136c00581ab020e4b043cd87a70b5e145c0a0819107b200e4748906e802316640168051003600cc1a983470012001c01481110b52153400d8a0d00160044388802b02160632015c7110256046c83780b111be06a462b401180362834005874914924e940c8819307a2078c01f8c56801300cc028801b000e0d4c1a3859d0012168456e4009805200b400485a315a100267f48110800f014400d8033068e0d4c0058009141a16842ce8add022254442d1804d00560fc42598623000e1e8434b87890df6112402d826104a23b140c58f8d0d0e072a004c0090b3e00242cd8051003600cc1a39511022200240d8802d0022010c00d83472a2204441a98add0d7e16ac1b88ab500820e6cb19958712a228844024043a85217c42c693d1031901060d8800b07060e04b30830b0be217ac75a92b722ba3b146a489290642025a008c34706a62b7401683ef07fa0fdc003879b215a0dc418f92b5156a0e6c0ca84f480130144008803306a6014400d804d068e0444259802d03621afc2d58371156a010452c8009033e0a6c3288043182a209460b4043a28252f2020c3470082202437d9203039618d46ff81e0808316ac35f8dff0dd500ce028801b001601540198043026201041a1859f0b422ca450f806d240629a2036c6af04364ecc14840418086014400d800b005a01540418033240601b42cf8b3500820222036c01b0262002c53483950d5e00b459484b30ca216ac84440438066015400586ab06ba35f435986370dae1f9404092030b3e16845238d251a0a27fa019c0510036010c01480550106002c019835d1afa05b431b8871097201b4270859f121a131c81586410bd25b9c366922d048203dc15b840f103d01b602a8033001635f40404033805a014400d804300520154041800b026200cc31a84b9010e131c0368a1f0b420d0c050902a80db12e4357839700d9021e005859f06860252036cb290c9a4aa4736865306261b34147405580a2006c02180290023167400780550b7216dc008819303223624298806d2c76132c2cf954c80db1664a0882b680230f541ec82bf01c60044b9740558b3a16642f083d911da053caa6819321c20272021c051003600b4005850b00aa010c2ce806d143e06ac04385e1042223b2043c04300a20154285800b0b3a006c016806d143e06ac3a480392b3641ba036c59d09b6142c005835d0d7218dc4ff81ab020e32d409b404380a2006c016800b0106010c1ae86371bce377c046841d19962a72021c02d00a2006c04185a900aa002c0988f41008601b467c826104b609447e98f5b21de3e52036c0e520de443401c8f5b062238da021c5a90036002c81484b909662d4c594806d19f21c44021869122e601da021c5a90a1618e418984070086406422595a9090501b6005826704c209448198fd31f2a18e49d740558036002c02a85530a9a07f202ac01b0016154c2a3859916690146043857f00aa43142a1802d0c7e01b41a38111013e2b94028941b001a2b8a04fc3472836136c2d486c501262bdc25c85d10f8a1e4c28b832302d1024e2d484db0086433422587ad0f7a06843c2406d80aa021c31f941b0afe15f48628543005a002c0368a9d02222a7c5538aa50b52146a036d41b218a0594016800b00da53cc59c8b4b169201f4135406da836002c0368b3d167601f4006406da83616a426d800b00da12e42e887c50f264334598953f091e09cc08985a3143501b60058b33169e22ec036408780aa150c016800b010e0d1c1ae80930106028c014858109b616a404f8b530c720c4c866859f0f2654a4594409f89b612e404f40a38a8615c4050c34700160d7459a953f1652010401984b9012901060058b3509ae18e403d8313008213cc3cd904f0a1a0f52049c087068e002c1ae857b166a15d401480550c46003c01980930b362ca2043c0550c46002c043857b0aea00a40508353153a003c0b680930b363492050c0870aea00a42bd80550c462b7400780330126166c5684087805a01543118111010e00a42c0808d0a86167c01684db009a12cc04fc2f7107e54b2046c00b0119021e02a81110ae200b4005808706a62a7426b86230a86048c97c40878a8604442b8802d02622b7426b80870066026625c86bf0b5654b42e8844b0f8248ac3224087805a15c456e88990262150c02a81110c720c4c04383f115a201ec5068371156a0f5470783ad0a21021e56e8131005a001c3cd904f0d8604442d593ff107e1baa02ac543005a002c02a85770ae215d404081fd010e0d1c59a808916a612e404a953f165102560058b350b4601042474089a3d6480c9ff844b16c5021e02a85770a8615c42ba80810016021c3178635062613ec0e54087805a01542bb85710aea150c040802b15ba002c0fe80870bd60ff427d83ef240604c42a1800b0626) (q (ReplayFast.packedGroup 6 0x894b5993330b7e5174635831d1c42544cb0c85ce801f00041a98017069600ac00788fb174a00940058a7d0046188c2838639145e03741898231006608a411085e9275a00dc17e90bf216e1a3c5c6875d14de00845c08581030e149c0d384752c3d00de000834b06a628bc5b0803586e200b2019c00104620d4c00590870772408c34b85f11e6a096c12b8ca7239e3d82011c5ed00020d2c0158353002e29f447d802500160884019802306264eb4118803502e231ec0a790bf0772408c156817704c646147b04035801e2e94b0591010bd62e345c0807b07de1ab425992f5145d008e11082290016008c3474033844208a4000834b00560d4c00b88fb001e2e9401282030d1e582c8808b8d044e2e02015c025002e003c000834b001642d431f947d2d865acc015808b29a604f45d04025802e003c000835306a20d2c0058015109e270485a863f0dba5b0cb5986c90bd626f498c85ad02924a148a981612b4a170c445401780020d4400682370027000c003400d86ba00e2000c00b001a171c0128001002e4b3c54f801300e656643638aa5080e55c40ef859b0b322a6c54e85471939009600b803d006607b200bc00d061e005c09883630c6e1acc012859d0006002c507800f04aa081c52d85990c9e389c19a4025861e04c401e800300160bf485f90c1216e041c19a800f1172157c1038a5b1b9e193c2da4017804a00d400692cf0006002c3888067235e4c64032912b224e4e34b3480b1002e02ec035816b12ba0d845084025801a00d401f80250b360c742f8859d0e410096038800d006a01040128003259e010c2f48225043216bc00792cf0006002c174804d006e59dc125826119610136001800b04f64b3c174803704ca0b6402f81088083506c026403f801a166400686df0d4a000c96780350086002c01f806c806b00349678003001656642bf80510d8e015459d8b310082151c11f807d160e00d202ac00d0092566435286c70afe49849678003001601542018407009a01f41dc82390bd20c5a03ec0490afe4984001800b217e421c03e80212b5a107c1c485e90121015600680492b321b1c2bf92cf0006002c020804d00aa292403ed5990d4a15fc967800b070249b40c84055801600349678b112b321b1c1dc8b010c0a33341288f70809b002c6354041801a0124acc86c7001631ac02040498a66443c2bf92cf17ce34848864041801a566436386a50afe4b3c001800b008249a4ad49693063200b401085af04790106006857f24c2010412d82511e6e17a40a84041801a01442bf92cf0006002c6728cab0a8e092c1228cbf19320104748838880830ee42828ccc807f151c01083188057002c85a863f0dc65b0cb768076801b00fc015800d00160104012863f04f5010e00582a906c22c42020c02d005600340058041169642d431f86dd28fa5b0c83f807d00ed0106015941b001600fc006804316320104016802b00a22ccca9f8b270b7e299c16882e90ab216ac5a782b9167a15dc63480211d8a3f4c18e88e52219010e01685ab0056002c85a863f0dba5b0c83f8076808300fc01586d5007200340058101154e002c85a8aa50d76004c039863f28fa1b8c54f85430afa16b4203822d153900fe01586d50072000c009800700e500ae01e802b000600ca015c02b026218dc00583630d56003458c81ed162a01ec12a856503fe296c97c87e51a0a08542cf833502f601c2015c35d00550036006803f000600cc01e403f801a18d4005804903da04c41b182550d662c5452d84b90aca193c16a8356801b002c36a803900aa00fc006857d00a253640808aa500c6436c54f400d80aa002c01280430c7601041b08567162e5784006404180aa010c012863b007e002c4d3806321b60aa201fc055001600fc01280430c7612e40268081134e010449f408180aa00fc0058043009a12e4012863b06c22c5caf0893e80db002c102404d8486013201fc00b007e150c03685590a8e492459c406d807e150c00583410a9a4924595403f80aa199c04086d5007218d4005803f098e01b41a08b0f163a12e412382d90c9a1f7473187bf0b5a175c59583cd0aee30ac927406d8cce1b5401c8635007e131c02a800b00da2c8c58684b905b2020c1f7933305d231b452e83911851020e0058083243e2c7a036c6670daa00e431a803f098e015400584b50c9a0fc4041808705b201b40998b392c7a1f5a043cb15243e2c42041c00b0aee51f4010827f2001020602a86d5007218d40058a9902022a7425c8559007e2a6c036c2470c9a1f5c3ee8df51d59015636a80390c6a002ca0d800300362a94009854300ea43140048a9f153a101c01f844515350146971812d122901362ac899e8087002c13a89a4807f167c862941b001600fc54f8b2b1676000c2df86ad0caa2c443ec8a5e807f002c01f834100c62cc201fc03f00162a945a480030b7e12e48c98b1714ca1f747f9403f8d5a002c01f8111000616fc32a8b150fb2298a01fc4b9263e16a40384039805600e41878007007e0d1c31f8024807f506c000835b00160d1c01f89a90072006c2a189a7001a01062d58070807f00e4187800680730004005834706aa070c01c947d162216b401f8b19216a5b0c8188076807f2c440318b170d8e08d408f85ea8073002c1a38355038618fc31d8b19162e018c8628b108003) (ReplayFast.packedGroup 6 0x3c005801f018600cc0b1401f803e008a019c023030649240084023803248dc011402f805e384410e868e805f088c94a402b994e09847b040278e3e29da011c00f05d2006400f831d0032003c174801f00220c6435295990022006c00782e9000a18ec2f490c5001e002c0b180b1018a5dbc88683ae803f0044002863b0032014400d80010016459c0948183024a00842e781f10bd2088401181ad262a19dcb494011800a00440078640802300041a98019001e0d2c00880031755004600c8003000a006400e81410c4600041a9834b001623ec5c686ad003e2e9401390bf20460c7418c96a5172e089453e80110c2e295401d86531b79009e00083530696005400581830eba008200fc00106a6001400c801d06962e34356800f002a006c005801f22ce049401383170432089453e801118de0374327818f23e5009e000834b06a600540928a2f0252002c8b388fb001e0bf418a8b61150e173c06181631b7a194c016819b004d007e2ce8019063a0894000834b06a628bc00c90bf23ae002c81180110e2a3aaa00ec59900020d4c00a8201216e188c007834b174a12e41e5859f0b42007c1748a7d18de131c06d401980561a940a08005001e00041a5800d001600743648249003100ae0008351001a01d4003800d000200141a9834b158a18ec012c001069600341a88075004a04440078ac306a62b145608063218a2aea012d599003b0f540f6401b81e603ec07f80fd028200141c083190d5200041a8800d00ea003c1a58019000e07b200cc6b10db21b1c00d8ac315822aac11880139c520be41d084648023003c174800106a6002c8118c6f04f100160078001000a094c12582450642004400e801302ee46147db4013801e0014129824500020c84008801d064a092c0058013198e39c48b39103000a094c0008013001e09141908011003a331c8868013000a094c66380e5003202b41258001064a39c40f4800f048a0c84008801d04620d4c005815b2eb60614a3e8fd506261094366912f1f864c048904013801e0014129800100220c94128800b057e0ba4676843d0ab60bacb9780cb01be039c6388c41004a004c88a4025800a09441298c9300020d441a5800d18b20c140dd80251902074421b4025800a094c1288cf5192600041928c71045e013c1a8834b001649b407d960d2396064c09f86190a52075c24a81b8803b5a443878f53057e437a008c001000a0c94190824504a6003c1a98351001a002c14280112d221c3c7a98e55057e459c992831d00ea061400d801d0e220a8200ece031dce45d46b480cd037604545068eb706f64f22008c2850002001419283210496094c1a8800d001600441498297198e3edc7388d9122ce033c70d81151d9a0f64178401180020014192832104620d441a5800d002e004403a81ed158251f49309079157604442be96a51571004600b8001000a0c94125825300160044012943b198e459c7384011802e000400283210496094c00781771f6e2de49924005800a0f5401c4005807200ac02d8cc71cfa099c007800106a20d2c00682bf1dde004436e8033007a3e4407382eb050a001414c8d77005e00fa002c0050056099c007805b198e0afc01c80112166002c73e86dd001a00cc01e8f91003a39d407382331ebe0acc17582850b8e1b243528eef01a6012c1ef94f506d654bc3198f9b090a075c138403d8b8e3bbc2e6907f1f3500ce055926100060442008c039000600ac133805b198e00e47778e7d00020d4c1a8834b001a002c44c803d050a0b8414c80331aee00bc008803f839e079403f81b51d7500f6015805b1cfa438c5b185eb008e456c23c8134807300ac02d8cc7001e002c06195a50056016c73e8cc7001e0ba414980c300de099c000835306a20d2c006800b055a05dc01f803d007201d201fcac5017e408a01cc02b00b605dc0008267055a331c00780f901860ba40378e7d06a20d2c006947d24c200f455d85c3022216b47cd402b80020d441a5800d0056005c01c807503da51f49308abb022216b42dd8f9a8073005c0158cb30002002c01c803f002e00ac659800106a6002c8b3960d24da42fca3e83b920463dda01fc017005632cc000835306a2002c75d803f22ce3bbc85f8e09077206cc7bb80d1204645c40c286130dc100fe00b802b196600040058039855a0ee4ad680d68063074c07680cd037600c438b403780020d44006800700e900ce00083530626003c00681cb001619540348f9c8057003c0068033005600e4015800300020d4c007834b0c6a2eaa015c00f00020d2c006802b007e00ac12e8001001600dc84396910772038c0db8061063900de015800f00020d2c893947d24c2443431a88df172a2e8c2d680768067000473e8cc7006605dc1918c61006e00ac964800f00020d441a5800d05d2030c01e803f8c6a2b0a01ec2930016087411180bf01a251f49ba868e806f00cc0bb8cc71cfa003c000835306960034005803705d22b146a89022806f000c007800d007100ce007800d006600dc01cc635039500de663800b001a00041a583531cfa00cc0018025158900ce663800f0016087c015c00f001a42cc001862f0c6a2bda012c3b92b5a0e22011c15106420b92007c00106a60d2c006800b002e00940078ac5216a18fca3e8ac12d862aec6ad89de801f0094005800f0796))) (q (ReplayFast.packedGroup 5 0x66009801100160ee485f80210032005c009800b002256b41dc908707121344002800f0bd2166c26581ac8033004c008800b077242fc01080172b5a421c1c484d1000a003c2f484cf0359004e00980178022002cad682a680270034000834b06a62b141a8807500262b0400b85430aee15fc55d8111012600b200bc001001a004c007835100ea004400584d12b5a01648bd864680270034000834b06a62b1431d80048023005c002800f00020d4c1a5801b002600540f68bab0022007400c82e90b7e08945c0809b1e310076000834b06a628bc0f6800f175600745c686ad002a002c3888187217e408c5b0822b1d5637ccb3c80230ede4ccc373864f14f9004600d801700020d2c1a98013000a07b40078bab003a2e3435686bf002a0044005818d032239ec476812902321c44837875d0162038c2f0963f0b4e29f406e81a90c9e446c9d390228027003c00b8011000a00041a5800d003e004c2be8051031a0644561812b20de18ec5608441046219542a48f788027005c008800500020d2c006863b00262ae401286d90d9239ec2a38aba8027001431d801f001e005c00880010696002c01580190e220124b1f801317462e2c2ac8e7b0aee2e540ae85ad24d6222a009c00f002e007c002863b0056006400880010696009c009402b85d201bcb2d802f19d24cca013c1290c761c440c3804920de39ec07184412c7e009c16a802b046219547b7402b971215645d04013803e006c00b801100020d2c0c4818d217e1c440248577002628ac5af8ba1011e2e4a009d0bf00021afc00b801106a20d2c006823100560e84009870d1c0e00c46b7402b810a018c5ac4023a39a17a4058887c803f006c00b80050c46003c00083510696002c427827b12c218ec4e18655003e26ec356814b1c6625d200fc00106960d4400b80050c76270c007800b04f6007c4e0806321b626f200fc0050c76005c008800106a20d2c967857901824f74230401b8002005c00d884f1cb20064000884f1cb2167400782e9001609ec000884f06a20d2c4e0907b0972089415e401b8022000400b801b0696003400f8191031215dc2be857f024a168c55c8abb0222089c55b401f8022000400b834b001a007c0938125030e2ae473d859d0ab2044200fc0110002005c00d8711069600340c681cd0aee15fc15388df1116007c55d85ad0221007e0589139218249d200dc00106a600540f681251f6a44e4860818906021c443bd910c803300440008265064a0c8c01540118032000c00880190036003c00083510696002c00f827b2c1a056c0af93a701864b3c06889c10162003c033976f09721c047d8401f8036) (q (ReplayFast.packedGroup 4 0x440078053001a001c08880050b4200d4506400f8006002c8a28213001a002400781cb000e0444002966106fe5b9c1cd81690051004e0048172802300240f6800b016a000a004c00d000e0444002800106a201d4001834b001600242be823f2492153455d40078b32001601b800b0006598400296550c8d0016006800f00020d2c5618ab9005a135c1a98ac506a201d436395990222156404c400380020d44006800300ea001c002400380060016002800106a6005c008863b0029004600b80130022002c1dc9087217e011408382fd2b5a02dc002800f00020d4c1a590b72182006c16682950c76006402b401b802e004c00880b700160ee484390bf008a430417e84d100361b1ca2580790f19006e00b8013002202dc00583b9210e42fc02290c1216e041c17e800106a60d2c5c68019945e1ab400083530696003c5d58225044229f43f08d1700ba080a00bc0130022002c1dc8005001e006486080170c810066009801100161344007917b2b5a0ee4843838900020d441a5827b13860894118865502123dba00bc01300160044ad683b9210e0e240028623001e00041a8834b002e014413d89c312c20894118865512ea0424613814a802f005c009801100160ee484390bf008a56b41c484d1000a003c00c86d90bd2349c2bb80eb0545) (ReplayFast.packedGroup 1 0x2000c165800b2cc2191a000c0010006002c46a96be8003004c004800106a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36196 : (runProg 6 (evenMask 217) (s36196,get4 s36196 0) p36196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s36196 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7808,(R u1 Z5 1)⟩,⟨Z784,Z4938,Z784,Z784⟩,⟨(R Z1760 u100 100),Z5844,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2637,Z7088,Z2637,Z2637⟩⟩,⟨⟨Z269,Z4278,Z269,Z269⟩,⟨(R u117 Z1067 117),Z5266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1968 110),Z6777,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2910,Z7264,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),(R Z4523 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2173 110),Z6885,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3372,(R Z7442 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z574,Z4782,Z574,Z574⟩,⟨(R (R Z1496 u94 94) u125 125),Z5606,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2289 u100 100),Z6979,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3647,Z7613,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3999,Z7831,(R u65 Z29 65)⟩,⟨(R u114 Z899 114),Z4966,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1821 36),(R Z6337 u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2665 u113 113),Z7145,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u7 Z308 7),Z4319,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5319 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z6803,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7288,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z476,Z4594,Z476,Z476⟩,⟨(R u28 Z1346 28),(R Z5456 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2219,Z6906,Z2219,Z2219⟩,⟨Z3428,(R Z7473 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z625,Z4804,Z625,Z625⟩,⟨(R u63 Z1566 63),Z5633,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7011,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3712,Z7655,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5040,Z969,Z969⟩,⟨(R u36 Z1837 36),Z6729,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7193 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z329 71),Z4360,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z5347,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z6834,Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z7340,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4662,Z493,Z493⟩,⟨(R Z1392 u92 92),(R Z5481 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z6924,Z2241,Z2241⟩,⟨Z3500,Z7513,Z3500,Z3500⟩⟩,⟨⟨(R Z677 u46 46),Z4831,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1605 u127 127),(R Z5730 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7031,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3758,Z7714,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4215,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5214 u109 109),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1928,Z6751,Z1928,Z1928⟩,⟨(R u117 Z2863 117),Z7225,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4435,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z5383,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z6861,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7389,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z544,Z4738,Z544,Z544⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5519,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u36 Z2257 36),(R Z6942 u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3581,Z7579,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z723 7),Z4869,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7057,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3854,Z7777,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,Z7812,(R u1 Z14 1)⟩,⟨Z833,Z4945,Z833,Z833⟩,⟨Z1791,Z5977,Z1791,Z1791⟩,⟨Z2646,Z7105,Z2646,Z2646⟩⟩,⟨⟨Z289,(R Z4283 u109 109),Z289,Z289⟩,⟨Z1097,Z5274,Z1097,Z1097⟩,⟨(R u7 Z1984 7),(R Z6785 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7268,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z446,Z4546,Z446,Z446⟩,⟨(R u121 Z1279 121),Z5428,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u122 122),Z6889,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3378,(R Z7456 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4788,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u62 Z1507 62),Z5612,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2293 u100 100),Z6985,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3656,Z7617,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4014,Z7843,(R u65 Z33 65)⟩,⟨(R u114 Z910 114),(R Z4983 u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1825 36),Z6513,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u20 Z2673 20),Z7153,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4330,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5325,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6810,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7295 u80 80),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z480,Z4610,Z480,Z480⟩,⟨Z1367,Z5462,Z1367,Z1367⟩,⟨Z2224,Z6911,Z2224,Z2224⟩,⟨Z3447,(R Z7481 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u109 109),Z4810,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1580,Z5645,Z1580,Z1580⟩,⟨Z2402,Z7016,Z2402,Z2402⟩,⟨Z3718,Z7672,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z974 20),Z5194,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u36 Z1844 36),(R Z6733 u80 80),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7198 u80 80),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4371,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z5365 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),Z6838,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3047 121),Z7349,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,Z4667,Z518,Z518⟩,⟨(R u28 Z1398 28),Z5489,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2245,Z6928,Z2245,Z2245⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩,⟨⟨(R u110 Z687 110),Z4849,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u28 Z1612 28),Z5744,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2459,Z7036,Z2459,Z2459⟩,⟨Z3763,Z7721,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R Z1945 u46 46),Z6757,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨(R Z386 u80 80),Z4441,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1230 u84 84),(R Z5390 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2125 121),Z6867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3231 63),(R Z7412 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4743 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1417 28),(R Z5543 u109 109),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2261,Z6957,Z2261,Z2261⟩,⟨Z3591,Z7584,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),(R Z4881 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5793 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2602 114),Z7063,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3861,Z7788,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3975,Z7823,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4953,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6065,Z1808,Z1808⟩,⟨Z2656,Z7120,Z2656,Z2656⟩⟩,⟨⟨Z295,Z4303,Z295,Z295⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨(R u7 Z1992 7),(R Z6790 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7275,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z457,(R Z4559 u109 109),Z457,Z457⟩,⟨(R u28 Z1302 28),Z5434,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2204,Z6894,Z2204,Z2204⟩,⟨Z3386,(R Z7461 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4792,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u62 Z1515 62),Z5618,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6990,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3671,Z7625,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,Z7847,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),Z5010,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u36 Z1829 36),(R Z6716 u80 80),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2683 36),Z7163,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4339 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5333,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2035 36),Z6815,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3018,(R Z7301 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z485,Z4615,Z485,Z485⟩,⟨Z1384,Z5468,Z1384,Z1384⟩,⟨Z2233,Z6915,Z2233,Z2233⟩,⟨Z3454,(R Z7485 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z652,Z4816,Z652,Z652⟩,⟨Z1585,Z5715,Z1585,Z1585⟩,⟨Z2414,Z7021,Z2414,Z2414⟩,⟨Z3733,Z7700,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5200 u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1897 u53 53),Z6741,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2792 62),Z7202,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4403,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1193 20),Z5371,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2082 u100 100),Z6852,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3060 121),Z7364,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z525,Z4703,Z525,Z525⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5501,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2249,(R Z6933 u80 80),Z2249,Z2249⟩,⟨Z3531,Z7536,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),Z4854,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5754,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7045,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3821,Z7726,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4256,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),Z5237,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1950 u46 46),Z6762,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2888,Z7246,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),Z4457,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1234 u84 84),Z5398,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2157 u46 46),Z6874,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7422 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),Z4768,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1470 u61 61),Z5567,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2272,Z6965,Z2272,Z2272⟩,⟨Z3606,Z7598,Z3606,Z3606⟩⟩,⟨⟨Z762,Z4901,Z762,Z762⟩,⟨(R u36 Z1723 36),Z5800,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7069 u80 80),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3868,Z7793,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,Z7827,(R u65 Z25 65)⟩,⟨Z864,Z4959,Z864,Z864⟩,⟨(R Z1816 u100 100),Z6093,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2660 u113 113),Z7125,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u7 Z302 7),Z4308,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,Z5314,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z7284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z469,Z4582,Z469,Z469⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5440,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2214,Z6898,Z2214,Z2214⟩,⟨Z3415,(R Z7467 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z605,Z4799,Z605,Z605⟩,⟨(R u62 Z1520 62),(R Z5625 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7004,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3696,Z7629,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4031,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z5024,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1833 36),Z6723,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u114 Z2693 114),Z7168,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z325 71),Z4351,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5342,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2047 36),Z6825,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3022 57),Z7328,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,(R Z4642 u109 109),Z489,Z489⟩,⟨(R Z1388 u92 92),Z5474,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z6919,Z2237,Z2237⟩,⟨Z3470,Z7496,Z3470,Z3470⟩⟩,⟨⟨Z657,Z4827,Z657,Z657⟩,⟨(R Z1601 u127 127),Z5722,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2434,Z7027,Z2434,Z2434⟩,⟨Z3739,Z7705,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),Z5206,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1909 117),Z6746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2848 u53 53),Z7219,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z343 7),Z4427,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1200 20),Z5377,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2093 57),Z6857,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3105,Z7378,Z3105,Z3105⟩⟩,⟨⟨Z538,Z4734,Z538,Z538⟩,⟨(R u28 Z1407 28),Z5512,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2253 36),(R Z6938 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3563,Z7557,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R Z4860 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5766 u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u110 Z2481 110),Z7052,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3829,Z7730,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4264,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5242,Z1054,Z1054⟩,⟨(R u110 Z1955 110),Z6766,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2900 u64 64),Z7260,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6878,Z2164,Z2164⟩,⟨Z3328,(R Z7437 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u28 Z562 28),Z4775,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1485,Z5599,Z1485,Z1485⟩,⟨Z2280,Z6970,Z2280,Z2280⟩,⟨Z3613,Z7604,Z3613,Z3613⟩⟩,⟨⟨Z777,Z4924,Z777,Z777⟩,⟨(R u114 Z1746 114),(R Z5820 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2620,(R Z7077 u80 80),Z2620,Z2620⟩,⟨Z3876,Z7800,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7809,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4939,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5845,Z1765,Z1765⟩,⟨Z2638,Z7093,Z2638,Z2638⟩⟩,⟨⟨Z270,Z4279,Z270,Z270⟩,⟨Z1070,Z5268,Z1070,Z1070⟩,⟨(R Z1973 u118 118),(R Z6779 u80 80),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2911,Z7265,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),Z4527,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5423 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2175 110),(R Z6886 u80 80),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3373,(R Z7443 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z576,Z4784,Z576,Z576⟩,⟨(R (R Z1497 u94 94) u125 125),Z5608,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2290 u100 100),Z6981,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4007,Z7834,(R u65 Z30 65)⟩,⟨Z907,Z4972,Z907,Z907⟩,⟨(R u36 Z1822 36),(R Z6341 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z7147,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),Z4320,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5320,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6804,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7289,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,Z4595,Z477,Z477⟩,⟨(R u28 Z1347 28),Z5457,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2220,Z6908,Z2220,Z2220⟩,⟨Z3430,(R Z7477 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z628,(R Z4805 u109 109),Z628,Z628⟩,⟨(R u63 Z1568 63),Z5635,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7012,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3713,Z7662,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z971 20),Z5049,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u36 Z1838 36),Z6730,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u117 Z2761 117),(R Z7194 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5349,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z6835,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7342,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4663,Z503,Z503⟩,⟨Z1393,(R Z5483 u109 109),Z1393,Z1393⟩,⟨Z2242,Z6925,Z2242,Z2242⟩,⟨Z3501,Z7514,Z3501,Z3501⟩⟩,⟨⟨(R Z678 u46 46),Z4833,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨(R Z2452 u127 127),Z7032,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3759,Z7716,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4219,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5215,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1931,Z6753,Z1931,Z1931⟩,⟨(R u117 Z2864 117),Z7226,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4437 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,Z5385,Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7392,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z545,Z4740,Z545,Z545⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5535,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2258,(R Z6943 u80 80),Z2258,Z2258⟩,⟨Z3583,Z7580,Z3583,Z3583⟩⟩,⟨⟨(R u71 Z742 71),Z4871,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z7059,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3858,Z7778,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,Z7813,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4947,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,Z6021,Z1802,Z1802⟩,⟨Z2647,Z7109,Z2647,Z2647⟩⟩,⟨⟨Z290,Z4286,Z290,Z290⟩,⟨Z1098,Z5275,Z1098,Z1098⟩,⟨(R u7 Z1986 7),(R Z6786 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7271,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z452,Z4547,Z452,Z452⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6890,Z2189,Z2189⟩,⟨Z3382,(R Z7457 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z594 u80 80),Z4789,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u62 Z1509 62),Z5614,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2294 u100 100),Z6987,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3661,Z7619,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4015,Z7844,(R u65 Z34 65)⟩,⟨(R Z911 u84 84),Z4986,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u36 Z1826 36),Z6673,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2674 36),Z7154,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z317 7),Z4334,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5327,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z6811,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7298 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z481,Z4611,Z481,Z481⟩,⟨Z1378,Z5464,Z1378,Z1378⟩,⟨Z2225,Z6912,Z2225,Z2225⟩,⟨Z3449,(R Z7482 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R Z649 u109 109),Z4811,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1581,Z5650,Z1581,Z1581⟩,⟨(R u63 Z2404 63),Z7017,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3719,Z7681,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5195,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1871,Z6735,Z1871,Z1871⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7199 u80 80),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z334,Z4379,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5366,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),Z6848,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3048 121),Z7350,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4698,Z519,Z519⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5491,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2246,Z6929,Z2246,Z2246⟩,⟨Z3524,Z7519,Z3524,Z3524⟩⟩,⟨⟨(R u110 Z696 110),Z4850,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1614,Z5745,Z1614,Z1614⟩,⟨Z2461,(R Z7038 u80 80),Z2461,Z2461⟩,⟨Z3769,Z7723,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4247,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z5222,Z1025,Z1025⟩,⟨(R Z1946 u46 46),Z6759,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2881,Z7241,Z2881,Z2881⟩⟩,⟨⟨Z387,Z4443,Z387,Z387⟩,⟨(R Z1231 u84 84),(R Z5392 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2131 u109 109),Z6868,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7414 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,Z4746,Z551,Z551⟩,⟨Z1447,Z5549,Z1447,Z1447⟩,⟨(R u36 Z2262 36),Z6959,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3594,Z7585,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z749 71),Z4886,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5794 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7064,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3862,Z7790,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,Z7824,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u100 100),Z6073,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2657,Z7121,Z2657,Z2657⟩⟩,⟨⟨Z296,Z4305,Z296,Z296⟩,⟨Z1103,(R Z5290 u109 109),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z6791 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2933 57),Z7277,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1313,(R Z5435 u109 109),Z1313,Z1313⟩,⟨Z2207,Z6895,Z2207,Z2207⟩,⟨Z3388,(R Z7463 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4794,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u62 Z1516 62),Z5620,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6991,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3672,Z7626,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,Z7849,(R u1 Z41 1)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨(R u36 Z1830 36),Z6717,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u20 Z2684 20),Z7164,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5337,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2041 36),Z6816,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7302 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z486,(R Z4623 u109 109),Z486,Z486⟩,⟨Z1385,Z5470,Z1385,Z1385⟩,⟨Z2234,Z6916,Z2234,Z2234⟩,⟨Z3456,Z7490,Z3456,Z3456⟩⟩,⟨⟨Z653,Z4821,Z653,Z653⟩,⟨Z1590,(R Z5717 u109 109),Z1590,Z1590⟩,⟨(R u63 Z2415 63),Z7022,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3735,Z7701,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4087,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5201,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1898,Z6743,Z1898,Z1898⟩,⟨Z2825,Z7206,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),Z4411,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1194 20),Z5373,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2083,Z6853,Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z7365,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z526,Z4721,Z526,Z526⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5506,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u36 Z2250 36),(R Z6934 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3533,Z7537,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z710 7),Z4856,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5756,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7046,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3823,Z7727,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4258,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),Z5238,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,Z6763,Z1951,Z1951⟩,⟨Z2890,Z7247,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z415 65),Z4458,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z6875,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3319,(R Z7425 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u28 Z556 28),Z4769,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1471 u61 61),Z5570,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2274,Z6967,Z2274,Z2274⟩,⟨Z3609,Z7601,Z3609,Z3609⟩⟩,⟨⟨Z770,Z4921,Z770,Z770⟩,⟨(R u36 Z1725 36),Z5809,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7073 u80 80),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3873,Z7795,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,Z7828,(R u65 Z26 65)⟩,⟨(R u20 Z875 20),Z4961,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1817,Z6097,Z1817,Z1817⟩,⟨(R Z2661 u113 113),Z7126,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 Z304 7),Z4315,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),Z5316,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z6800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7285,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,Z4583,Z470,Z470⟩,⟨(R (R Z1339 u94 94) u122 122),Z5441,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2215,Z6899,Z2215,Z2215⟩,⟨Z3422,(R Z7469 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z609,Z4800,Z609,Z609⟩,⟨Z1553,(R Z5627 u109 109),Z1553,Z1553⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7005,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3707,Z7630,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5027,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1834 36),Z6724,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u114 Z2694 114),Z7169,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z326 71),Z4357,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5343,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2048 36),Z6830,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7330,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z490,(R Z4643 u109 109),Z490,Z490⟩,⟨(R Z1389 u92 92),Z5476,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z6920,Z2238,Z2238⟩,⟨Z3471,Z7497,Z3471,Z3471⟩⟩,⟨⟨Z663,Z4828,Z663,Z663⟩,⟨(R Z1602 u127 127),Z5723,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7028,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3741,Z7707,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4195,Z141,Z141⟩,⟨(R u28 (R u20 Z984 20) 28),Z5209,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z1919 u109 109),Z6748,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2852 117),Z7220,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4431,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1206,Z5379,Z1206,Z1206⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7379,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z540,Z4735,Z540,Z540⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5513 u109 109),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2254,(R Z6939 u80 80),Z2254,Z2254⟩,⟨Z3566,Z7561,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),Z4861,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5769,Z1659,Z1659⟩,⟨(R u110 Z2482 110),(R Z7053 u80 80),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3830,Z7769,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4271,Z247,Z247⟩,⟨(R u117 Z1056 117),Z5244,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z6772,Z1957,Z1957⟩,⟨(R Z2902 u64 64),Z7261,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5415,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,Z6879,Z2166,Z2166⟩,⟨Z3335,(R Z7439 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u28 Z563 28),(R Z4776 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1487,(R Z5600 u109 109),Z1487,Z1487⟩,⟨Z2281,Z6973,Z2281,Z2281⟩,⟨Z3620,Z7605,Z3620,Z3620⟩⟩,⟨⟨Z779,Z4927,Z779,Z779⟩,⟨(R u114 Z1755 114),(R Z5821 u109 109),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2623,(R Z7078 u80 80),Z2623,Z2623⟩,⟨Z3877,Z7801,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3882,Z7810,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1771 36),Z5850,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2644,Z7096,Z2644,Z2644⟩⟩,⟨⟨Z271,Z4280,Z271,Z271⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨Z1977,(R Z6780 u80 80),Z1977,Z1977⟩,⟨Z2914,Z7266,Z2914,Z2914⟩⟩,⟨⟨Z436,Z4535,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,⟨Z3375,(R Z7453 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z581,Z4785,Z581,Z581⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5609 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2291,Z6983,Z2291,Z2291⟩,⟨Z3653,Z7615,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4010,Z7835,(R u65 Z31 65)⟩,⟨(R u114 Z908 114),Z4977,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1823 36),Z6357,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2671,Z7149,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z310 7),Z4326,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,Z5322,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z7293 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨(R u28 Z1349 28),Z5459,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2222,Z6909,Z2222,Z2222⟩,⟨Z3443,(R Z7479 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z631,Z4806,Z631,Z631⟩,⟨(R u63 Z1569 63),Z5636,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u110 (R Z2396 u109 109) 110),Z7013,(R u110 (R Z2396 u109 109) 110),(R u110 (R Z2396 u109 109) 110)⟩,⟨Z3715,Z7668,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5054,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u36 Z1839 36),Z6731,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7195 u80 80),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4363,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z5350,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z6836,Z2076,Z2076⟩,⟨(R u57 Z3034 57),Z7346,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,Z4665,Z514,Z514⟩,⟨(R u28 Z1395 28),(R Z5485 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2243,Z6926,Z2243,Z2243⟩,⟨Z3503,Z7515,Z3503,Z3503⟩⟩,⟨⟨Z683,Z4835,Z683,Z683⟩,⟨(R u28 Z1607 28),Z5735,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7033,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3760,Z7717,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4223 u109 109),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z989 20),Z5217,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1934,Z6755,Z1934,Z1934⟩,⟨(R Z2876 u127 127),Z7231,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4438 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,Z5387,Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z6865,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),Z7396,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z546,Z4741,Z546,Z546⟩,⟨(R u28 Z1413 28),Z5540,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u36 Z2259 36),(R Z6944 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3586,Z7581,Z3586,Z3586⟩⟩,⟨⟨(R u71 Z745 71),Z4874,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5786,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z7060,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3859,Z7779,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z7814,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4950,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z6045,Z1803,Z1803⟩,⟨Z2648,Z7111,Z2648,Z2648⟩⟩,⟨⟨Z293,Z4288,Z293,Z293⟩,⟨Z1100,(R Z5277 u109 109),Z1100,Z1100⟩,⟨(R u7 Z1987 7),(R Z6788 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7273,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z453,Z4554,Z453,Z453⟩,⟨Z1282,Z5432,Z1282,Z1282⟩,⟨Z2196,Z6892,Z2196,Z2196⟩,⟨Z3384,(R Z7458 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4790,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 Z1510 62),Z5615,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,Z6988,Z2310,Z2310⟩,⟨Z3663,Z7623,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4018 u109 109),Z7845,Z35⟩,⟨Z917,Z4988,Z917,Z917⟩,⟨(R u36 Z1827 36),Z6713,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u20 Z2675 20),Z7156,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4335,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z5330,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6813,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7299 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z482,Z4613,Z482,Z482⟩,⟨Z1379,(R Z5465 u109 109),Z1379,Z1379⟩,⟨Z2226,Z6913,Z2226,Z2226⟩,⟨Z3451,(R Z7483 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z650 u109 109),Z4813,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1582,Z5710,Z1582,Z1582⟩,⟨(R u63 Z2407 63),Z7018,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3721,Z7697,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z976 20),Z5197,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1893,Z6737,Z1893,Z1893⟩,⟨(R u62 Z2786 62),(R Z7200 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4387,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5368,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2080,Z6849,Z2080,Z2080⟩,⟨(R u121 Z3058 121),Z7351,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z522,Z4699,Z522,Z522⟩,⟨(R u28 Z1400 28),Z5492,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u36 Z2247 36),Z6931,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3527,Z7520,Z3527,Z3527⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4851 u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u28 Z1618 28),Z5750,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2463,Z7040,Z2463,Z2463⟩,⟨Z3787,Z7724,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4254,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,Z5228,Z1028,Z1028⟩,⟨(R Z1948 u46 46),Z6760,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2884,Z7243,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,(R Z5394 u109 109),Z1232,Z1232⟩,⟨Z2136,Z6869,Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7419 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z552 28),Z4748,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1461,Z5557,Z1461,Z1461⟩,⟨Z2269,Z6960,Z2269,Z2269⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z751 71),Z4887,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1706 u113 113),Z5797,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7066,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3863,Z7791,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,Z7825,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4957,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),Z6081,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z7123,Z2658,Z2658⟩⟩,⟨⟨Z297,Z4306,Z297,Z297⟩,⟨Z1105,Z5296,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z7278,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z461,Z4571,Z461,Z461⟩,⟨Z1322,Z5436,Z1322,Z1322⟩,⟨Z2210,Z6896,Z2210,Z2210⟩,⟨Z3390,(R Z7464 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z599,Z4796,Z599,Z599⟩,⟨(R u62 Z1518 62),Z5622,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7002,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3675,Z7627,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,Z7850,(R u1 Z42 1)⟩,⟨Z954,(R Z5021 u109 109),Z954,Z954⟩,⟨(R u36 Z1831 36),Z6718,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z7166,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4343,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5338,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2042 36),Z6817,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3020 57),(R Z7303 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4631 u109 109),Z487,Z487⟩,⟨Z1386,Z5471,Z1386,Z1386⟩,⟨Z2235,(R Z6917 u80 80),Z2235,Z2235⟩,⟨Z3458,Z7492,Z3458,Z3458⟩⟩,⟨⟨Z654,Z4823,Z654,Z654⟩,⟨Z1591,Z5718,Z1591,Z1591⟩,⟨Z2423,Z7024,Z2423,Z2423⟩,⟨Z3737,Z7702,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4091 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z980 20),Z5203,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1900 117),Z6744,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u63 Z2830 63),Z7213,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4414,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1195 20),(R Z5374 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2086 57),Z6854,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z7366,Z3071,Z3071⟩⟩,⟨⟨Z529,Z4722,Z529,Z529⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5510,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u36 Z2251 36),(R Z6935 u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3534,Z7547,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),Z4857,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5759,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7048,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3826,Z7728,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4262,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,(R Z5239 u109 109),Z1050,Z1050⟩,⟨(R u110 Z1952 110),(R Z6764 u80 80),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2897,Z7257,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4459,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2160,Z6876,Z2160,Z2160⟩,⟨Z3323,(R Z7435 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u28 Z558 28),Z4771,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1472 u61 61),Z5584,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2275,Z6968,Z2275,Z2275⟩,⟨Z3610,Z7602,Z3610,Z3610⟩⟩,⟨⟨Z771,Z4922,Z771,Z771⟩,⟨(R u36 Z1727 36),Z5814,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2613,(R Z7074 u80 80),Z2613,Z2613⟩,⟨Z3874,Z7798,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,Z7829,(R u65 Z27 65)⟩,⟨Z895,Z4963,Z895,Z895⟩,⟨(R u36 Z1819 36),Z6281,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2662 u113 113),Z7127,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 Z305 7),Z4317,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5317,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z6801,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7286,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,(R Z4590 u109 109),Z472,Z472⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5454,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2216,Z6900,Z2216,Z2216⟩,⟨Z3425,(R Z7470 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z620,Z4802,Z620,Z620⟩,⟨(R u63 Z1557 63),(R Z5629 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7006,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3708,Z7632,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z5029 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1835 36),Z6725,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2697,Z7185,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5344 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,Z6831,Z2054,Z2054⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7336,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z491,Z4654,Z491,Z491⟩,⟨(R Z1390 u92 92),Z5478,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z6921,Z2239,Z2239⟩,⟨Z3472,Z7498,Z3472,Z3472⟩⟩,⟨⟨(R Z675 u46 46),Z4829,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1603 u127 127),(R Z5725 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2449 u109 109),Z7029,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3756,Z7708,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4202,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5211,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1924,(R Z6749 u80 80),Z1924,Z1924⟩,⟨(R u117 Z2854 117),Z7223,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4432,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z5380,Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z6859,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7382,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z541,Z4736,Z541,Z541⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5514,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2255,(R Z6940 u80 80),Z2255,Z2255⟩,⟨Z3570,Z7564,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5771,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z7054,Z2485,Z2485⟩,⟨Z3831,Z7771,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z267,Z4274,Z267,Z267⟩,⟨(R u117 Z1058 117),Z5245,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 Z1961 110),Z6774,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2903 u64 64),Z7262,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4515,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5418,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2167 110),Z6881,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3337,(R Z7440 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u28 Z565 28),Z4779,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1490,Z5601,Z1490,Z1490⟩,⟨Z2284,Z6975,Z2284,Z2284⟩,⟨Z3644,Z7607,Z3644,Z3644⟩⟩,⟨⟨Z780,Z4935,Z780,Z780⟩,⟨(R u114 Z1757 114),(R Z5830 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2632,(R Z7079 u80 80),Z2632,Z2632⟩,⟨Z3878,Z7802,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3883,Z7811,(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R Z4944 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1773 36),Z5866,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2645,Z7098,Z2645,Z2645⟩⟩,⟨⟨Z287,(R Z4282 u109 109),Z287,Z287⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z6782 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2923,Z7267,Z2923,Z2923⟩⟩,⟨⟨Z440,Z4543,Z440,Z440⟩,⟨(R u121 Z1277 121),Z5426,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z2180 110),Z6888,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3376,(R Z7454 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z587,Z4786,Z587,Z587⟩,⟨(R u62 Z1504 62),Z5610,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2292 u100 100),Z6984,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3654,Z7616,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4011,Z7838,(R u65 Z32 65)⟩,⟨(R u114 Z909 114),Z4981,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1824 36),Z6405,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2672 36),Z7151,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z314 7),Z4327,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5324,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z6809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7294 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z479,Z4603,Z479,Z479⟩,⟨Z1358,Z5461,Z1358,Z1358⟩,⟨Z2223,Z6910,Z2223,Z2223⟩,⟨Z3446,(R Z7480 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z646,Z4808,Z646,Z646⟩,⟨Z1574,Z5644,Z1574,Z1574⟩,⟨Z2401,Z7015,Z2401,Z2401⟩,⟨Z3716,Z7669,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),Z5193,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u36 Z1842 36),Z6732,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7197 u80 80),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5364,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),Z6837,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3046 121),Z7348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4666,Z515,Z515⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5486 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u36 Z2244 36),Z6927,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩,⟨⟨(R u110 Z685 110),Z4836,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u28 Z1611 28),Z5736,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2454,Z7035,Z2454,Z2454⟩,⟨Z3762,Z7719,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4227,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5219,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1937,Z6756,Z1937,Z1937⟩,⟨Z2878,Z7239,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),(R Z4439 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),Z5388,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2123 121),Z6866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z7409 u80 80),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,Z4742,Z547,Z547⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5542,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u36 Z2260 36),(R Z6945 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3589,Z7583,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),(R Z4876 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5791 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2530 u50 50) u53 53),Z7061,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3860,Z7787,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3974,Z7821,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4952,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6057,Z1805,Z1805⟩,⟨Z2649,Z7119,Z2649,Z2649⟩⟩,⟨⟨Z294,Z4294,Z294,Z294⟩,⟨Z1101,Z5282,Z1101,Z1101⟩,⟨(R u7 Z1990 7),(R Z6789 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2929 u128 128),Z7274,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z456,Z4555,Z456,Z456⟩,⟨Z1288,Z5433,Z1288,Z1288⟩,⟨Z2198,Z6893,Z2198,Z2198⟩,⟨Z3385,(R Z7459 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z596 u92 92),(R Z4791 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1513 62),(R Z5617 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6989,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3670,Z7624,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4019 u109 109),Z7846,(R u1 Z36 1)⟩,⟨(R u20 Z922 20),Z4989,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u36 Z1828 36),Z6715,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 (R u20 Z2676 20) 36),Z7157,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4338 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5331,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6814,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7300 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z483,Z4614,Z483,Z483⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨Z2230,Z6914,Z2230,Z2230⟩,⟨Z3452,(R Z7484 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z651 u109 109),Z4815,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1584,Z5714,Z1584,Z1584⟩,⟨(R u63 Z2413 63),Z7019,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3722,Z7698,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z977 20),Z5199,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1894 u53 53),Z6740,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 Z2787 62),(R Z7201 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4391 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5370,Z1182,Z1182⟩,⟨(R Z2081 u100 100),Z6851,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3059 121),Z7362,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z523,Z4702,Z523,Z523⟩,⟨(R u28 Z1401 28),Z5500,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2248,(R Z6932 u80 80),Z2248,Z2248⟩,⟨Z3528,Z7535,Z3528,Z3528⟩⟩,⟨⟨Z705,Z4852,Z705,Z705⟩,⟨(R u28 Z1623 28),(R Z5753 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2472,Z7042,Z2472,Z2472⟩,⟨Z3789,Z7725,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4255,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),Z5233,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1949 u46 46),Z6761,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2885,Z7244,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),Z4451,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),(R Z5395 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2151,Z6872,Z2151,Z2151⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7421 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z553,Z4749,Z553,Z553⟩,⟨(R Z1469 u61 61),(R Z5564 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2271,Z6962,Z2271,Z2271⟩,⟨Z3596,Z7587,Z3596,Z3596⟩⟩,⟨⟨(R Z754 u80 80),Z4896,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7068 u80 80),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3866,Z7792,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,Z7826,(R u65 Z23 65)⟩,⟨(R Z859 u113 113),(R Z4958 u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1815 u100 100),Z6089,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2659,Z7124,Z2659,Z2659⟩⟩,⟨⟨Z298,Z4307,Z298,Z298⟩,⟨Z1108,Z5310,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6795,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7283,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,Z4578,Z467,Z467⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5438,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2212,Z6897,Z2212,Z2212⟩,⟨Z3413,(R Z7465 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z602,Z4797,Z602,Z602⟩,⟨(R u62 Z1519 62),Z5623,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2321 u61 61),Z7003,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3677,Z7628,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,Z7851,(R u65 Z62 65)⟩,⟨Z958,Z5022,Z958,Z958⟩,⟨(R u36 Z1832 36),Z6720,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z7167,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5341,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z6824,Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z7318,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,(R Z4639 u109 109),Z488,Z488⟩,⟨Z1387,(R Z5473 u109 109),Z1387,Z1387⟩,⟨Z2236,Z6918,Z2236,Z2236⟩,⟨Z3469,Z7494,Z3469,Z3469⟩⟩,⟨⟨Z655,Z4824,Z655,Z655⟩,⟨Z1600,Z5720,Z1600,Z1600⟩,⟨Z2432,Z7026,Z2432,Z2432⟩,⟨Z3738,Z7703,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5205,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u117 Z1903 117),Z6745,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u63 Z2843 63),Z7216,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4415,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,Z5375,Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z6856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),Z7372,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z535,Z4723,Z535,Z535⟩,⟨(R u28 Z1406 28),Z5511,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2252,(R Z6937 u80 80),Z2252,Z2252⟩,⟨Z3550,Z7548,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),Z4859,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5761 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7051,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3827,Z7729,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4263,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),Z5240,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,Z6765,Z1954,Z1954⟩,⟨(R Z2899 u64 64),Z7258,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5409,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z6877,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3326,(R Z7436 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u28 Z560 28),Z4774,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1484,Z5598,Z1484,Z1484⟩,⟨Z2278,Z6969,Z2278,Z2278⟩,⟨Z3611,Z7603,Z3611,Z3611⟩⟩,⟨⟨Z774,Z4923,Z774,Z774⟩,⟨(R u114 Z1744 114),(R Z5818 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2619,(R Z7075 u80 80),Z2619,Z2619⟩,⟨Z3875,Z7799,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,Z7830,(R u65 Z28 65)⟩,⟨(R u114 Z897 114),Z4964,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1820 36),(R Z6333 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2663 u113 113),Z7141,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u7 Z307 7),Z4318,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5318,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z6802,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7287,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R Z4591 u109 109),Z473,Z473⟩,⟨Z1341,Z5455,Z1341,Z1341⟩,⟨Z2217,Z6905,Z2217,Z2217⟩,⟨Z3427,(R Z7471 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z621,Z4803,Z621,Z621⟩,⟨(R u63 Z1560 63),(R Z5630 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7009,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3710,Z7636,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z5034 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u36 Z1836 36),Z6726,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u114 Z2703 114),(R Z7191 u80 80),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z328 71),Z4359,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5345,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,Z6832,Z2058,Z2058⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7338,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z492,Z4655,Z492,Z492⟩,⟨(R Z1391 u92 92),Z5479,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z6923,Z2240,Z2240⟩,⟨Z3483,Z7499,Z3483,Z3483⟩⟩,⟨⟨(R Z676 u46 46),(R Z4830 u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1604 u127 127),(R Z5729 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7030,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3757,Z7713,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4203,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z986 20),Z5213,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1925,Z6750,Z1925,Z1925⟩,⟨(R u117 Z2855 117),Z7224,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,(R Z5382 u109 109),Z1217,Z1217⟩,⟨(R u57 Z2102 57),Z6860,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7388,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z543,Z4737,Z543,Z543⟩,⟨(R u28 Z1410 28),Z5516,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u36 Z2256 36),(R Z6941 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3575,Z7576,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z4868 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2491 110),Z7055,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3837,Z7772,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z268,Z4275,Z268,Z268⟩,⟨(R u117 Z1064 117),Z5258,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z6775,Z1963,Z1963⟩,⟨(R Z2904 u64 64),Z7263,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4519,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5421,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨Z3341,(R Z7441 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u28 Z566 28),Z4781,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5605,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2287,Z6976,Z2287,Z2287⟩,⟨Z3645,Z7608,Z3645,Z3645⟩⟩,⟨⟨Z783,Z4937,Z783,Z783⟩,⟨(R u114 Z1758 114),(R Z5835 u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2635,(R Z7080 u80 80),Z2635,Z2635⟩,⟨Z3879,Z7804,Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36196 ok36196)
