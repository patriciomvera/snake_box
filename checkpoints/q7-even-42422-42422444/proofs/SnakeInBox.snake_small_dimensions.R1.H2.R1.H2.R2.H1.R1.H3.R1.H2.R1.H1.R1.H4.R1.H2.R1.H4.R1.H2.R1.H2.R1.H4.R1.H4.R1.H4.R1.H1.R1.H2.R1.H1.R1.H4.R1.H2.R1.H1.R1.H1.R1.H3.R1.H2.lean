import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469639) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 7822257251347178405932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 128650914381920) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974935) (lf 7305793452179133595690) (lf 974935) (lf 974935))) (node (node (lf 918828892453732493) (lf 7822257240352062128152) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8560081976655523119240) (lf 98964100153396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449731143) (lf 7674584199774221926408) (lf 7449731143) (lf 7449731143)) (lf 3227943)) (node (node (lf 99516339658901) (lf 810733701276532764) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133398212635) (lf 972865489837752332) (lf 51133398212635) (lf 51133398212635)) (lf 3490135)) (node (node (lf 85837127663781805736230924) (lf 819747495990444072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12550758555) (lf 8053850184) (lf 12550758555) (lf 12550758555)) (node (lf 107598678076773038304034852) (lf 122060286967830) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 10201653272))) (node (node (node (lf 1597603) (lf 983047) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 7305541231908302716936) (lf 58829979623499) (lf 58829979623499)) (node (lf 3195139) (lf 999917876343980080) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 954846690329395224) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 963869284357554228) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750395921) (lf 972874285662470152) (lf 53331750395921) (lf 53331750395921)) (lf 3424565)) (node (node (lf 1253401) (lf 102265050841116) (lf 1253401) (lf 1253401)) (node (lf 1532085) (lf 918836583665827898) (lf 1532085) (lf 1532085)) (node (lf 6241869853) (lf 972862191839690772) (lf 6241869853) (lf 6241869853)) (lf 3424613)) (node (node (lf 6375596059) (lf 92365419773992) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 119860458373196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1908841) (lf 7305793446681575456800) (lf 1908841) (lf 1908841)) (lf 837761898727817256))) (node (node (node (lf 1122439) (lf 7895963151853741735960) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 8634103141776224976940) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228418) (lf 855758700152012808) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 3211535) (lf 7674755369545411149892) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 1053925883742339096) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 7822257256844736544822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132995510293) (lf 8191246156226359771144) (lf 51132995510293) (lf 51132995510293)) (lf 3309887)) (node (node (lf 118757994471572) (lf 116558702215196) (lf 118757994471572) (lf 118757994471572)) (node (lf 12148048020) (lf 954865383637680186) (lf 12148048020) (lf 12148048020)) (node (lf 105784551419033653416149022) (lf 999917874464931860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391859)) (node (node (lf 53328528744465) (lf 981877085797302312) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644359235) (lf 119860995244116) (lf 6644359235) (lf 6644359235)) (node (lf 13355938164705535475754) (lf 8560036937906308562980) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 963869285364187188))) (node (node (node (lf 92369178402950) (lf 6862999526919656341528) (lf 92369178402950) (lf 92369178402950)) (node (lf 3288670217) (lf 837768491569725492) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 7674539163777948139528) (lf 114912724082829) (lf 114912724082829)) (node (lf 3277083) (lf 8781650092559614853200) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 7896125297933001785398) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 6272559594774731063308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391821)) (node (node (lf 120409073885339) (lf 6862963506918730334248) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120606745) (lf 112158239719496) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401323032608) (lf 118760006991894) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473789)) (node (node (lf 2886000675) (lf 8633886968994110799916) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 125358687682646) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960495) (lf 8560081975002093977638) (lf 7449960495) (lf 7449960495)) (lf 1026922978682372154)))) (node (node (node (node (lf 155659) (lf 8053850119) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 8633913990591875072044) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874311) (lf 15301804132) (lf 57729796874311) (lf 57729796874311)) (node (lf 1693419988264583272) (lf 999917875941326890) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 918817891968155672) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 8633995059783214399540) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 7010510420318724866056) (lf 14966989007) (lf 14966989007)) (lf 3195179)) (node (node (lf 810733705035423890) (lf 810733702887145500) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1369121227842879504) (lf 119858981978166) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12765570287955625001034) (lf 7674611223571009454092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3473755)) (node (node (lf 88521223348365) (lf 8633895973994342301736) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 128650914381896) (lf 4094124061) (lf 4094124061)) (node (lf 127558718357668) (lf 972885281986871322) (lf 127558718357668) (lf 127558718357668)) (lf 774704906874748956))) (node (node (node (lf 2483101701) (lf 6641530511643681980440) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012546469894) (lf 8634031084182186917932) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 99740291233317385788735498) (lf 666607513118081032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3318163) (lf 7674737351848366751806) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 954846691940007960) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 119858847760436) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027440332) (lf 7674701293364533772296) (lf 14027440332) (lf 14027440332)) (lf 3211577)) (node (node (lf 2214797335) (lf 1026906483658915868) (lf 2214797335) (lf 2214797335)) (node (lf 1499299) (lf 102261024423994) (lf 1499299) (lf 1499299)) (node (lf 6241820749) (lf 972867689397911572) (lf 6241820749) (lf 6241820749)) (lf 3228009)) (node (node (lf 86441664369572614550798358) (lf 92367030386728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 13690994764) (lf 12819292335) (lf 12819292335)) (node (lf 66527500509225) (lf 972886381901168672) (lf 66527500509225) (lf 66527500509225)) (lf 11275395112))) (node (node (node (lf 40133852274697) (lf 6641602569237720039448) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670247) (lf 1053936878858616876) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 936823494652641288) (lf 1679437) (lf 1679437)) (node (lf 3326223) (lf 999917877686157380) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 756690504137375772) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 8633913996089433210934) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509764628) (lf 972891877848776712) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3227973)) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 981886979791339578) (lf 3691307031) (lf 3691307031)) (node (lf 1004422578034032798) (lf 999887084514967574) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375481)) (node (node (lf 10625756950164750401552) (lf 1026913082071089192) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 14227865684) (lf 13624729795) (lf 13624729795)) (node (lf 15973834922) (lf 972874287541518372) (lf 15973834922) (lf 15973834922)) (lf 12080701492))) (node (node (node (lf 614411) (lf 810731502253277208) (lf 614411) (lf 614411)) (node (lf 97318121824421) (lf 8043618184630142189620) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 6125039683181291503624) (lf 114362968260748) (lf 114362968260748)) (lf 3440925)) (node (node (lf 46732801122323) (lf 774704904257503260) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 14899937495) (lf 7305577262904345001996) (lf 14899937495) (lf 14899937495)) (lf 3539277)) (node (node (lf 981871590655615122) (lf 774711501327269928) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1405189058061565976) (lf 14227767368) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1876069) (lf 118760409694230) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 1351843) (lf 819749695013699628) (lf 1351843) (lf 1351843)) (node (lf 125358554259650) (lf 14362280022) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407344681134) (lf 972885282792177702) (lf 131407344681134) (lf 131407344681134)) (lf 128649974579207)))) (node (node (node (node (lf 548883) (lf 15301927012) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 94564443029548) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 936825696159399948) (lf 44535120437257) (lf 44535120437257)) (node (lf 761917) (lf 7674728336952530599984) (lf 761917) (lf 761917))) (node (node (lf 647199) (lf 10201137176) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 954862083492184116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 972868788104249352) (lf 16040714443) (lf 16040714443)) (lf 3522861)) (node (node (lf 954862087519273109) (lf 7896026204447548293148) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702701) (lf 12214599734) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287405265141786) (lf 972891878117212172) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3318163)) (node (node (lf 87971467526284) (lf 7527109343968265453608) (lf 87971467526284) (lf 87971467526284)) (node (lf 11658617006051033448476) (lf 8412670172889455689804) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16040927399) (lf 999917874867585050) (lf 16040927399) (lf 16040927399)) (lf 837755301658050588))) (node (node (node (lf 4630618117) (lf 8043483061248158040088) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 117659287601196) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221763) (lf 7674512142180183867400) (lf 120410282221763) (lf 120410282221763)) (node (lf 3227913) (lf 972891881472655422) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 981868288093667352) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350187) (lf 98964100350004) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027423888) (lf 7305793433487435923464) (lf 14027423888) (lf 14027423888)) (lf 3359035)) (node (node (lf 1677893641) (lf 918820092333621276) (lf 1677893641) (lf 1677893641)) (node (lf 837769598329962642) (lf 7896125300132025040954) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 53332690034775) (lf 972874286467776532) (lf 53332690034775) (lf 53332690034775)) (lf 3441003)) (node (node (lf 12819095707) (lf 112161460944936) (lf 12819095707) (lf 12819095707)) (node (lf 12819243169) (lf 1026932873280389196) (lf 12819243169) (lf 12819243169)) (node (lf 15638233256) (lf 8560226086891635212320) (lf 15638233256) (lf 15638233256)) (lf 11543830572))) (node (node (node (lf 79791760533807327459983364) (lf 7822194189957278826520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 7527091336166825705524) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1071931485487022088) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211543) (lf 8560226107782356140102) (lf 3211543) (lf 3211543))) (node (node (lf 11879587985) (lf 756690505747988508) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 963870381587365942) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551593620) (lf 999917873659625480) (lf 118761551593620) (lf 118761551593620)) (lf 3260743)) (node (node (lf 50031738740763) (lf 10469769244) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421737) (lf 125356808634426) (lf 3691421737) (lf 3691421737)) (node (lf 1004422578034032798) (lf 855774093314916374) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473785)) (node (node (lf 88521223381137) (lf 6715425585324827770924) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505183301) (lf 128657088397396) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742821) (lf 8560181053094384680996) (lf 7315742821) (lf 7315742821)) (lf 100064618414134))) (node (node (node (lf 81000833945388945089052676) (lf 6863008534118911098904) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289447) (lf 102266661453876) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465227) (lf 7674566185375712411656) (lf 5436465227) (lf 5436465227)) (lf 3244321)) (node (node (lf 46732801187861) (lf 774704905868115996) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 954863183003811894) (lf 12819243183) (lf 12819243183)) (node (lf 119311441764505) (lf 8191020978444014092300) (lf 119311441764505) (lf 119311441764505)) (lf 3391829)) (node (node (lf 1286173) (lf 6715425583125804515368) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 14362001480) (lf 33539064422427) (lf 33539064422427)) (node (lf 59930162520133) (lf 999907975236206614) (lf 59930162520133) (lf 59930162520133)) (lf 756688309341978648)) (node (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1666396741098553426) (lf 7674755353052736733222) (lf 1666396741098553426) (lf 1666396741098553426)) (lf 13690830855)))) (node (node (node (node (lf 1335431) (lf 125352379449355) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102818) (lf 7822338316140471222316) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12101532526851584983048) (lf 6051162634893771505672) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 210014640652350) (lf 972886382974910512) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302673) (lf 918817893310365720) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 8043744285419708792884) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 972870987127537672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 819740902141902876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 1026920778652483638) (lf 11879686289) (lf 11879686289)) (node (lf 14698496154) (lf 720657306387398676) (lf 14698496154) (lf 14698496154)) (lf 3490145)) (node (node (lf 4228128799) (lf 837761897721184296) (lf 4228128799) (lf 4228128799)) (node (lf 4228341807) (lf 117661435084876) (lf 4228341807) (lf 4228341807)) (node (lf 15973810342) (lf 8560027928508030550048) (lf 15973810342) (lf 15973810342)) (lf 10470088732))) (node (node (node (lf 73735) (lf 6641584554839210524696) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 981879284820557868) (lf 12282290339) (lf 12282290339)) (node (lf 129206509461699) (lf 720650709317632008) (lf 129206509461699) (lf 129206509461699)) (node (lf 3178765) (lf 1044953873557291070) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 83570937561112) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 128654940913716) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 8191237149027105013768) (lf 5839151123) (lf 5839151123)) (lf 3277117)) (node (node (lf 119307280490633) (lf 8043735265026314502172) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557072917) (lf 918836586618650682) (lf 3557072917) (lf 3557072917)) (node (lf 6510338127) (lf 972886381095862292) (lf 6510338127) (lf 6510338127)) (lf 3309935)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (node (lf 12752126112) (lf 8634040113371674230868) (lf 12752126112) (lf 12752126112)) (node (lf 61030076801099) (lf 7305658340891777351716) (lf 61030076801099) (lf 61030076801099)) (lf 837768490630152199))) (node (node (node (lf 92919001391241) (lf 8633850929201975492632) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128485) (lf 819754094670823476) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 6272586614173472079880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3326231) (lf 8191291228506517274698) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 6641602571436743295004) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 1053942375476953142) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 5682263784414951669772) (lf 47834326425623) (lf 47834326425623)) (lf 3457353)) (node (node (lf 102815008792731) (lf 128653330300956) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623145) (lf 12483231802) (lf 8120623145) (lf 8120623145)) (node (lf 53332555735073) (lf 118758396182550) (lf 53332555735073) (lf 53332555735073)) (lf 3375485)) (node (node (lf 725166411895472272) (lf 7822230229749414133804) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681079912863791333380) (lf 119861129461846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693613) (lf 8560226089090658467876) (lf 7315693613) (lf 7315693613)) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 8412535036313332006936) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447385737) (lf 981883680853655604) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 6125057697579801018376) (lf 5302214727) (lf 5302214727)) (lf 3195173)) (node (node (lf 99516071190675) (lf 7527082315773431414812) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 8043744286519220420662) (lf 16040452267) (lf 16040452267)) (node (lf 119311374647448) (lf 909804095509020684) (lf 119311374647448) (lf 119311374647448)) (lf 3539285)) (node (node (lf 15944730714125) (lf 7822230227550390878248) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414163272302936090) (lf 14630469704) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 107598678076773038304280644) (lf 118761215098902) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 83571943997464)) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 14630715482) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 958517) (lf 8560226090190170095654) (lf 958517) (lf 958517)) (lf 1053959967663112203))))) (node (node (node (node (node (lf 155653) (lf 14630469643) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 7896044227642150830124) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535120453701) (lf 983136) (lf 44535120453701) (lf 44535120453701)) (node (lf 974903) (lf 7674728333653995716650) (lf 974903) (lf 974903))) (node (node (lf 112161730035853) (lf 8412553050711841521688) (lf 112161730035853) (lf 112161730035853)) (node (lf 1044928033423917192) (lf 7822338320538517733428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449862223) (lf 972867688592605192) (lf 7449862223) (lf 7449862223)) (lf 3260711)) (node (node (lf 117108525703317) (lf 8412526031313100505116) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 963870383869182006) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 7674584201973245181964) (lf 52232909905947) (lf 52232909905947)) (lf 3359067)) (node (node (lf 88521223397525) (lf 7527091329569755938856) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 15301640264) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108474179749) (lf 127557845188630) (lf 128108474179749) (lf 128108474179749)) (lf 83571944390680))) (node (node (node (lf 106663500726406) (lf 1106040) (lf 106663500726406) (lf 106663500726406)) (node (lf 88858040197222780681601030) (lf 918828890037256236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 7453115184498247565320) (lf 58829979639883) (lf 58829979639883)) (node (lf 3227907) (lf 1044953872617766960) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 8412670144302153367576) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 981883681256456244) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750363153) (lf 8560081958509419560968) (lf 53331750363153) (lf 53331750363153)) (lf 3473717)) (node (node (lf 18143619768341) (lf 837755300651417628) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482915) (lf 954865381221662778) (lf 1482915) (lf 1482915)) (node (lf 6510321749) (lf 972865490374623252) (lf 6510321749) (lf 6510321749)) (lf 3457381)) (node (node (lf 4228112407) (lf 1026913080728682536) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 981896877006602316) (lf 12819325111) (lf 12819325111)) (node (lf 66527500738633) (lf 7674728328156437577760) (lf 66527500738633) (lf 66527500738633)) (lf 92368037019688))) (node (node (node (lf 1368199) (lf 756688306724732952) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 125355869110316) (lf 2751782949) (lf 2751782949)) (node (lf 1053962173398221003) (lf 882780298318888968) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 3244303) (lf 972891881875308612) (lf 3244303) (lf 3244303))) (node (node (lf 9731940489) (lf 10201530392) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307602444) (lf 7896044233139708969014) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262509879364) (lf 8560181037701221892104) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3350935)) (node (node (lf 118757524668552) (lf 954848890963263516) (lf 118757524668552) (lf 118757524668552)) (node (lf 1499191) (lf 8043744288718243676218) (lf 1499191) (lf 1499191)) (node (lf 122610245099727) (lf 882793492458504214) (lf 122610245099727) (lf 122610245099727)) (lf 3424627)) (node (node (lf 10625473221738958618640) (lf 11275075624) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6644392003) (lf 981901275053113428) (lf 6644392003) (lf 6644392003)) (node (lf 13355929156955920744490) (lf 7674611236765148987428) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 981883683873701940))) (node (node (node (lf 106507) (lf 810731500642664472) (lf 106507) (lf 106507)) (node (lf 7046832169) (lf 7527109350565335220276) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 8559982879317617229832) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293467) (lf 1044957173837004894) (lf 3293467) (lf 3293467))) (node (node (lf 1220755) (lf 7822194192156302082076) (lf 1220755) (lf 1220755)) (node (lf 4228243499) (lf 8043699250522946633782) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248573974) (lf 6493920523659648335884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3440973)) (node (node (lf 120409073901723) (lf 774711499716657192) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120508441) (lf 981901273039798344) (lf 8120508441) (lf 8120508441)) (node (lf 7181475939) (lf 891820483057057814) (lf 7181475939) (lf 7181475939)) (lf 3506557)) (node (node (lf 6644097059) (lf 98967589650476) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 1026938370838528086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1648378493627121710) (lf 972881984257245222) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 102263642062906)))) (node (node (node (node (lf 286731) (lf 9060679776) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 15704457322) (lf 44535120453641) (lf 44535120453641)) (node (lf 958573) (lf 1044953872215113770) (lf 958573) (lf 958573))) (node (node (lf 385035) (lf 954846689523990552) (lf 385035) (lf 385035)) (node (lf 32438613270563) (lf 112162266251316) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040730831) (lf 7231871349203642138632) (lf 16040730831) (lf 16040730831)) (lf 3244331)) (node (node (lf 954848893111279762) (lf 6863008536317934354460) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1369121227842846736) (lf 981884782378696758) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12765570287955625000986) (lf 972870987395973132) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3490139)) (node (node (lf 87971467575444) (lf 100066832859176) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094074925) (lf 983112) (lf 4094074925) (lf 4094074925)) (node (lf 15369535652) (lf 972886381498515482) (lf 15369535652) (lf 15369535652)) (lf 774704900767711243))) (node (node (node (lf 4630585349) (lf 6715317487938654404632) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 116559775957036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455107) (lf 5903624711100845686792) (lf 113813212455107) (lf 113813212455107)) (node (lf 3350935) (lf 972886383914434622) (lf 3350935) (lf 3350935))) (node (node (lf 927837191354318982) (lf 8043744270026546003992) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 981883682867068980) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912791199888) (lf 972881982243979272) (lf 114912791199888) (lf 114912791199888)) (lf 3227961)) (node (node (lf 1677910025) (lf 10469572636) (lf 1677910025) (lf 1677910025)) (node (lf 1499283) (lf 1026922976333332538) (lf 1499283) (lf 1499283)) (node (lf 6241820701) (lf 972868788909555732) (lf 6241820701) (lf 6241820701)) (lf 3309929)) (node (node (lf 10805829787) (lf 7822338313941447966760) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 112158239883340) (lf 12819292319) (lf 12819292319)) (node (lf 1621353596925313064) (lf 8560181050895361425440) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 11274616843))) (node (node (node (lf 40134926016521) (lf 6715389545532692463640) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 11543707692) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 118756382785544) (lf 44535388921925) (lf 44535388921925)) (node (lf 3195157) (lf 1044953873959944260) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 7527028272577902870556) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 8191291192222633558024) (lf 119311307415701) (lf 119311307415701)) (lf 3162439)) (node (node (lf 32437673631771) (lf 981870488727535644) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 1026922976333529146) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177982622) (lf 1044923081459761174) (lf 122610177982622) (lf 122610177982622)) (lf 3408249)) (node (node (lf 88521357631641) (lf 128654135607336) (lf 88521357631641) (lf 88521357631641)) (node (lf 111063963566275) (lf 116556286394452) (lf 111063963566275) (lf 111063963566275)) (node (lf 130857655943338) (lf 7305793448880598712356) (lf 130857655943338) (lf 130857655943338)) (lf 12080021515))) (node (node (node (lf 1155085) (lf 8412526029114077249560) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 837768493180338228) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 7010483398720960593928) (lf 112713499443340) (lf 112713499443340)) (lf 3522847)) (node (node (lf 29139004497941) (lf 8412490002516081475612) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 918834387595395126) (lf 7449600047) (lf 7449600047)) (node (lf 14497276102) (lf 7453151215494289850380) (lf 14497276102) (lf 14497276102)) (lf 3178833)) (node (node (lf 981886983952629915) (lf 8633850937998068514856) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1405189058061467672) (lf 116556286296136) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 59930430972003) (lf 1044942872669356054) (lf 59930430972003) (lf 59930430972003)) (lf 3408255)) (node (node (lf 11476983971) (lf 7527091331768779194412) (lf 11476983971) (lf 11476983971)) (node (lf 125358554316997) (lf 1053962166686449754) (lf 125358554316997) (lf 125358554316997)) (node (lf 974947) (lf 7674737338654227218470) (lf 974947) (lf 974947)) (lf 589831)))) (node (node (node (node (lf 548899) (lf 15301640203) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 1053936877918814252) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 936853183950094398) (lf 57729259970569) (lf 57729259970569)) (node (lf 1711431637323710524) (lf 972885283463266352) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 647215) (lf 83570937364504) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 8412670159695316156468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 8560036922513145774088) (lf 14966972615) (lf 14966972615)) (lf 3178801)) (node (node (lf 47830836387863) (lf 8043600157037493141532) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 100063611977782) (lf 11879702697) (lf 11879702697)) (node (lf 122610245001371) (lf 8560226075896518934540) (lf 122610245001371) (lf 122610245001371)) (lf 3375457)) (node (node (lf 1302559) (lf 8412553059507934543912) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8634031101774372962380) (lf 1564735) (lf 1564735)) (node (lf 15637995687) (lf 1044953871141371930) (lf 15637995687) (lf 15637995687)) (lf 954848891969896476))) (node (node (node (lf 2483200005) (lf 702645111196188696) (lf 2483200005) (lf 2483200005)) (node (lf 11745435815) (lf 963864886311043116) (lf 11745435815) (lf 11745435815)) (node (lf 129206375243971) (lf 972858892499451912) (lf 129206375243971) (lf 129206375243971)) (node (lf 3260681) (lf 8191291221909447508030) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 119856968712216) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 8634103146174271488052) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 7453367386077380771848) (lf 5839167571) (lf 5839167571)) (lf 3391803)) (node (node (lf 2214797321) (lf 8412634117704157593628) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 918836585008037946) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 7305793440084505690132) (lf 6510338139) (lf 6510338139)) (lf 3457387)) (node (node (lf 14966579355) (lf 8043735271623384268840) (lf 14966579355) (lf 14966579355)) (node (lf 1564849) (lf 128656551526476) (lf 1564849) (lf 1564849)) (node (lf 1925227) (lf 999917875270238240) (lf 1925227) (lf 1925227)) (lf 11543085067))) (node (node (node (lf 79791760605864921497911300) (lf 8043555118842196099096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 7822239241346715402292) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 5903651732698609958920) (lf 59928820162629) (lf 59928820162629)) (node (lf 3227927) (lf 999917877820375110) (lf 3227927) (lf 3227927))) (node (node (lf 14027071633) (lf 8412471988117571960860) (lf 14027071633) (lf 14027071633)) (node (lf 95119165653132) (lf 981884780365283382) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295793812) (lf 1044953869933412360) (lf 14295793812) (lf 14295793812)) (lf 3293511)) (node (node (lf 85231410240267290920763402) (lf 85769960816668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421721) (lf 1026922977675739194) (lf 3691421721) (lf 3691421721)) (node (lf 53332690051153) (lf 891802890870751254) (lf 53332690051153) (lf 53332690051153)) (lf 3506553)) (node (node (lf 10805813401) (lf 6862999537914772619308) (lf 10805813401) (lf 10805813401)) (node (lf 55531042054213) (lf 1053958869091172436) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742797) (lf 7674755351953225105444) (lf 7315742797) (lf 7315742797)) (lf 954863185621057590))) (node (node (node (lf 95118293082253) (lf 819738699897421848) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402121) (lf 837768494790950964) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 972865489569316872) (lf 5436465223) (lf 5436465223)) (lf 3277089)) (node (node (lf 83417800140907063963435012) (lf 6715425576528734748700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 8412670160794827784246) (lf 16040468655) (lf 16040468655)) (node (lf 14564376788) (lf 8559955859918876213260) (lf 14564376788) (lf 14564376788)) (lf 3424597)) (node (node (lf 18143888236565) (lf 6862999535715749363752) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 117655797940296) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930430971973) (lf 1044943972181000214) (lf 59930430971973) (lf 59930430971973)) (lf 774702707851493400)) (node (node (lf 29140078370853) (lf 819749696624312364) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027628456416746422278) (lf 1026940569861783642) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 991349) (lf 972888581327110182) (lf 991349) (lf 991349)) (lf 14228185172)))) (node (node (node (node (lf 1597575) (lf 128650914381831) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613922) (lf 918828888426643500) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12101532530700077023240) (lf 6272523563778688778248) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 210014640521278) (lf 972891880533131312) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433745) (lf 112160387203096) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 963869282746941492) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 7231916385199915925512) (lf 1712209) (lf 1712209)) (lf 3326257)) (node (node (lf 84023517438318590189256710) (lf 7822257242551085383708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879653521) (lf 128655075131446) (lf 11879653521) (lf 11879653521)) (node (lf 6510321755) (lf 891794094777614356) (lf 6510321755) (lf 6510321755)) (lf 3514795)) (node (node (lf 6375612447) (lf 918826688061177896) (lf 6375612447) (lf 6375612447)) (node (lf 4228341791) (lf 963882478497087564) (lf 4228341791) (lf 4228341791)) (node (lf 15570878630) (lf 972868789714862112) (lf 15570878630) (lf 15570878630)) (lf 85770967646236))) (node (node (node (lf 188423) (lf 6715371531134182948888) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1053936877919010860) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 738665108095549448) (lf 129207314800843) (lf 129207314800843)) (node (lf 3244301) (lf 7674737355146901635140) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (node (lf 59926403915789) (lf 12080578612) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586579) (lf 8560172030501967134728) (lf 6107586579) (lf 6107586579)) (lf 3162431)) (node (node (lf 119307817394313) (lf 954848889352650780) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661720085) (lf 8043735281518988918842) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338079) (lf 7674755343157132083220) (lf 6510338079) (lf 6510338079)) (lf 3342703)) (node (node (lf 53328528793629) (lf 954855488033030184) (lf 53328528793629) (lf 53328528793629)) (node (lf 1597507) (lf 963886876543598676) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 7674593222366639472676) (lf 61030076604459) (lf 61030076604459)) (lf 837768495797583924))) (node (node (node (lf 756688309946753158) (lf 94568200896536) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751766537) (lf 8412535051706494795828) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939107644646129676) (lf 7010456377123196321800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3162395) (lf 999917878491463760) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 6715389547731715719196) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 12214403126) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (lf 3195211)) (node (node (lf 120407194837147) (lf 1053928082765594652) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623129) (lf 981896874993221704) (lf 8120623129) (lf 8120623129)) (node (lf 1585320401457348688) (lf 999890383049900054) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391869)) (node (node (lf 1335331) (lf 7896017206044386557996) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 981902374564741206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315497005) (lf 1044953871812460580) (lf 7315497005) (lf 7315497005)) (lf 12214255627))) (node (node (node (lf 94568470151309) (lf 8633895965198249279512) (lf 94568470151309) (lf 94568470151309)) (node (lf 128104984289417) (lf 98962489540660) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989323) (lf 6272631650169745866760) (lf 6375989323) (lf 6375989323)) (lf 3260709)) (node (node (lf 117108257235091) (lf 7822230220953321111580) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 963870382258569270) (lf 12819226791) (lf 12819226791)) (node (lf 14564376728) (lf 936825693675896844) (lf 14564376728) (lf 14564376728)) (lf 3359063)) (node (node (lf 18143888187405) (lf 810740298346299432) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325099) (lf 119854821228616) (lf 12819325099) (lf 12819325099)) (node (lf 107598678076773038304280612) (lf 999913472794427414) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 963853892201398296)) (node (node (lf 55528894275589) (lf 819749698234925100) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893165251) (lf 15301640288) (lf 13893165251) (lf 13893165251)) (node (lf 991351) (lf 999917875672891430) (lf 991351) (lf 991351)) (lf 14362402902))))) (node (node (node (node (node (lf 286725) (lf 119855828107354) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 837764095133827116) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729259987013) (lf 128658162139236) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986667575) (lf 7674737340853250474026) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 8633913979596758794264) (lf 253969) (lf 253969)) (node (lf 1044931881915957384) (lf 8043699249423435006004) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027448523) (lf 8560027915313891016712) (lf 14027448523) (lf 14027448523)) (lf 3309863)) (node (node (lf 117110136316053) (lf 8633886960198017777692) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 981884780768084022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 972867688861040652) (lf 52232909840411) (lf 52232909840411)) (lf 3391835)) (node (node (lf 88521223397517) (lf 7822239234749645635624) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124085) (lf 125352379449416) (lf 4094124085) (lf 4094124085)) (node (lf 15571132612) (lf 972865490777276442) (lf 15571132612) (lf 15571132612)) (lf 756690508365234204))) (node (node (node (lf 872488965) (lf 983051) (lf 872488965) (lf 872488965)) (node (lf 10846892702916925472774) (lf 8043735273822407524396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99740291179273090748661770) (lf 7674476113383164837896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 8634031073187070640152) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 8412697181293080428596) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12396576851988690042896) (lf 7231979435594699227144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3522869)) (node (node (lf 1677910037) (lf 954848888547246108) (lf 1677910037) (lf 1677910037)) (node (lf 1482899) (lf 963872580610621498) (lf 1482899) (lf 1482899)) (node (lf 6510321741) (lf 8560009907512451268628) (lf 6510321741) (lf 6510321741)) (lf 3506533)) (node (node (lf 6375596055) (lf 1053934678895558696) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 1026932871938179148) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 972885282389524512) (lf 66527500738601) (lf 66527500738601)) (lf 954855489039663144))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 1026915281094344748) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263995074) (lf 891787497707847688) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 3260687) (lf 8191291225207982391364) (lf 3260687) (lf 3260687))) (node (node (lf 10805715085) (lf 6346436651858344083484) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 837769592691966006) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879316) (lf 7674755336560062316552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3547567)) (node (node (lf 118757994471560) (lf 963856090218020892) (lf 118757994471560) (lf 118757994471560)) (node (lf 4228309031) (lf 8634040099078023069754) (lf 4228309031) (lf 4228309031)) (node (lf 122610245099679) (lf 936836688792256534) (lf 122610245099679) (lf 122610245099679)) (lf 3506547)) (node (node (lf 10625756950164884652056) (lf 92367030583336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 13356277955) (lf 1026937269984690260) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 972870989006585892) (lf 131407411765419) (lf 131407411765419)) (lf 1026919680147488820))) (node (node (node (lf 221195) (lf 7822230218754297856024) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 7822257255745224917044) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362968260804) (lf 8781343808202534502408) (lf 114362968260804) (lf 114362968260804)) (lf 3375389)) (node (node (lf 1269907) (lf 7895981168451274506268) (lf 1269907) (lf 1269907)) (node (lf 7449468971) (lf 918834385984782390) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 7010429357724455305228) (lf 122610110881991) (lf 122610110881991)) (lf 3457357)) (node (node (lf 120409073868947) (lf 7822194198753371848744) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405152774043533336) (lf 116554675683400) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 7181459523) (lf 909834881834975254) (lf 7181459523) (lf 7181459523)) (lf 3539325)) (node (node (lf 11208532131) (lf 810742498980167724) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366530) (lf 128657222615126) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040943823) (lf 7305793449980110340134) (lf 16040943823) (lf 16040943823)) (lf 116557292929096)))) (node (node (node (node (lf 548875) (lf 8053850123) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 837764096744439852) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 118756383563784) (lf 57729259986953) (lf 57729259986953)) (node (lf 893021) (lf 8781650071668893925418) (lf 893021) (lf 893021))) (node (node (lf 647179) (lf 981868287690866712) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 918833288083767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (lf 3391789)) (node (node (lf 954862087250813074) (lf 7527091322972686172188) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1369121227708629008) (lf 1026920777310273590) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12765570287955624935450) (lf 7674638245168773726220) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3539291)) (node (node (lf 87971467575436) (lf 819747499211669544) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094074909) (lf 8043735291414593568844) (lf 4094074909) (lf 4094074909)) (node (lf 127558718357668) (lf 972891879056736282) (lf 127558718357668) (lf 127558718357668)) (lf 810733703893778460))) (node (node (node (lf 1409392645) (lf 702645109585575960) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707747) (lf 954857687056285740) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410416455883) (lf 7231790284410349322248) (lf 120410416455883) (lf 120410416455883)) (node (lf 3514795) (lf 8560181067388035842110) (lf 3514795) (lf 3514795))) (node (node (lf 1187857) (lf 963853889584152600) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 1026919677798645812) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 8560145008904202862600) (lf 114912791199888) (lf 114912791199888)) (lf 3277113)) (node (node (lf 18143619751945) (lf 85769960620060) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532067) (lf 12482838586) (lf 1532067) (lf 1532067)) (node (lf 6241755165) (lf 8191102047635353419796) (lf 6241755165) (lf 6241755165)) (lf 3359083)) (node (node (lf 12819112095) (lf 918826689403387944) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 8634103159368411021388) (lf 105015911309471) (lf 105015911309471)) (node (lf 1621361843598065704) (lf 972891879459389472) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 837764097751072812))) (node (node (node (lf 40134926082057) (lf 6862963498122637312024) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 6863008549512073887796) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 999873890375352328) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227925) (lf 972891882009526342) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 7822176177757792567324) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 918834384642572342) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14497259716) (lf 8560226073697495678984) (lf 14497259716) (lf 14497259716)) (lf 3211591)) (node (node (lf 32437539397651) (lf 1026906483659112476) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292327) (lf 12483035194) (lf 12819292327) (lf 12819292327)) (node (lf 122610177917086) (lf 747687700647411734) (lf 122610177917086) (lf 122610177917086)) (lf 3424633)) (node (node (lf 10805829789) (lf 1053934679835361320) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 125358553464916) (lf 1613893) (lf 1613893)) (node (lf 15772237994) (lf 7674737337554715590692) (lf 15772237994) (lf 15772237994)) (lf 98965107179572))) (node (node (node (lf 42334217805837) (lf 98966247473176) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 8412553066105004310580) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362968211596) (lf 7231844327605877866504) (lf 114362968211596) (lf 114362968211596)) (lf 3178785)) (node (node (lf 46731190542357) (lf 8633850931400998748188) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 7896161326730020814902) (lf 11879702699) (lf 11879702699)) (node (lf 122060287959238) (lf 7674512144379207122956) (lf 122060287959238) (lf 122060287959238)) (lf 3342673)) (node (node (lf 981886983818403986) (lf 94569274638376) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1405189057927249944) (lf 981902372551442504) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 57731139264581) (lf 936857579513495574) (lf 57731139264581) (lf 57731139264581)) (lf 3441023)) (node (node (lf 1368227) (lf 7822239236948668891180) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 14630518874) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 972886382303821862) (lf 974931) (lf 974931)) (lf 589835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125352379449351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 11543314476) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1071971068376105040) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449862207) (lf 8560172052492199690288) (lf 7449862207) (lf 7449862207))) (node (node (lf 81605370723245044590002182) (lf 7822338305145354944536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 116560312827956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 6494019600652427411464) (lf 16040714439) (lf 16040714439)) (lf 3211569)) (node (node (lf 47832447000599) (lf 819740900531290140) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686313) (lf 8634103147273783115830) (lf 11879686313) (lf 11879686313)) (node (lf 14899962058) (lf 999917873928060940) (lf 14899962058) (lf 14899962058)) (lf 3408225)) (node (node (lf 2214846491) (lf 8633913988392851816488) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 116561923440716) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040648871) (lf 8560289133987883630618) (lf 16040648871) (lf 16040648871)) (lf 963856091224653852))) (node (node (node (lf 4630683653) (lf 8412417942723020161048) (lf 4630683653) (lf 4630683653)) (node (lf 12282306727) (lf 981879283209945132) (lf 12282306727) (lf 12282306727)) (node (lf 129207314784459) (lf 8559955857719852957704) (lf 129207314784459) (lf 129207314784459)) (node (lf 3293449) (lf 8560226103384309628990) (lf 3293449) (lf 3293449))) (node (node (lf 5435957261) (lf 981868289704280088) (lf 5435957261) (lf 5435957261)) (node (lf 33538124898341) (lf 125356405981236) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107603027) (lf 7674728314962298044424) (lf 6107603027) (lf 6107603027)) (lf 3440955)) (node (node (lf 88520954912905) (lf 112160655638556) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074917) (lf 8412634134196832010298) (lf 4094074917) (lf 4094074917)) (node (lf 6510338135) (lf 7674728321559367811092) (lf 6510338135) (lf 6510338135)) (lf 3162479)) (node (node (lf 14966841503) (lf 954855486422417448) (lf 14966841503) (lf 14966841503)) (node (lf 1564833) (lf 1053954471044661324) (lf 1564833) (lf 1564833)) (node (lf 61030211084331) (lf 1044953871544025120) (lf 61030211084331) (lf 61030211084331)) (lf 94567060668460))) (node (node (node (lf 79791760605869319544422404) (lf 774702705234247704) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 7896026217641687826484) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 6051225685288554807304) (lf 44535388872717) (lf 44535388872717)) (node (lf 3277079) (lf 1044953874094161990) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 92369446043676) (lf 14027202705) (lf 14027202705)) (node (lf 96768634421388) (lf 100062001168438) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761551593620) (lf 8560289124092278980616) (lf 118761551593620) (lf 118761551593620)) (lf 3342663)) (node (node (lf 85232590831888008332066826) (lf 125354795368476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623157) (lf 128655343566906) (lf 8120623157) (lf 8120623157)) (node (lf 53332690051105) (lf 909817289648668694) (lf 53332690051105) (lf 53332690051105)) (lf 3187075)) (node (node (lf 10805813393) (lf 810742495758942252) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 14228062292) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742765) (lf 972891879727824932) (lf 7315742765) (lf 7315742765)) (lf 963870384875814966))) (node (node (node (lf 112710479126669) (lf 7822239225953552613400) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121808009) (lf 954862082686779444) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 8191075019440519381000) (lf 6376005711) (lf 6376005711)) (lf 3293473)) (node (node (lf 83418980732527781374738436) (lf 6862999529118679597084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 8634031089679745056822) (lf 11745452199) (lf 11745452199)) (node (lf 119311374647448) (lf 8781316788803793485836) (lf 119311374647448) (lf 119311374647448)) (lf 3473749)) (node (node (lf 18143888236557) (lf 810740296735686696) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371881812010) (lf 119853210615880) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 57731139018789) (lf 1071965570347876374) (lf 57731139018789) (lf 57731139018789)) (lf 810731504870522904)) (node (node (lf 55528357437477) (lf 8412535047308448284716) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664485213765386246) (lf 128657491050586) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 958565) (lf 972891879862042662) (lf 958565) (lf 958565)) (lf 116557293224020)))) (node (node (node (node (lf 1335443) (lf 128651921129578) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 8412634126500250615852) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101532530700077006856) (lf 6493884492663606050824) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 210014103650366) (lf 8191291214212866113584) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695889) (lf 918817894920978456) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 8412679166894570913844) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412361) (lf 7305703361494888349704) (lf 53331750412361) (lf 53331750412361)) (lf 3375413)) (node (node (lf 84023517546408279848181766) (lf 8412553052910864777244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 797232803100295312) (lf 1053942376416755766) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6241869909) (lf 936830091722407956) (lf 6241869909) (lf 6241869909)) (lf 3375461)) (node (node (lf 2080595991) (lf 954855485617012776) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 981896875395989580) (lf 4228309039) (lf 4228309039)) (node (lf 130857454583974) (lf 8560036935707285307424) (lf 130857454583974) (lf 130857454583974)) (lf 810740300963545128))) (node (node (node (lf 319495) (lf 756688305114120216) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 11543511084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314768067) (lf 747672307484508168) (lf 129207314768067) (lf 129207314768067)) (node (lf 3260685) (lf 972886384317087812) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 1026904285978066968) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 837769591081353270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (lf 3244351)) (node (node (lf 87971199090824) (lf 8412670146501176623132) (lf 87971199090824) (lf 87971199090824)) (node (lf 11363716799950764670996) (lf 954865382027067450) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6376087639) (lf 972891878654083092) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 53328528777241) (lf 963862687287787560) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 981901273442500692) (lf 4765294659) (lf 4765294659)) (node (lf 58830516477995) (lf 972868789983297572) (lf 58830516477995) (lf 58830516477995)) (lf 837768490630152203))) (node (node (node (lf 83572548509830) (lf 774702706844860440) (lf 83572548509830) (lf 83572548509830)) (node (lf 7046766629) (lf 100067638165556) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 7231817306008113594376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3195163) (lf 1044953874765250640) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 6862963500321660567580) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 100063611781174) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 6051198665889813790732) (lf 65426780905495) (lf 65426780905495)) (lf 3293515)) (node (node (lf 102814874558611) (lf 10469965852) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557105689) (lf 1026932871938015304) (lf 3557105689) (lf 3557105689)) (node (lf 1585320401457348640) (lf 891817184522125334) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3416479)) (node (node (lf 2617548835) (lf 8043591158634331406380) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 14362083414) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 8560289139485441769508) (lf 1957999) (lf 1957999)) (lf 100064618807350))) (node (node (node (lf 112160656195725) (lf 100065759117336) (lf 112160656195725) (lf 112160656195725)) (node (lf 792726454291169416) (lf 1026919677798449204) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 6493992579054663139336) (lf 7449731147) (lf 7449731147)) (lf 3162407)) (node (node (lf 117108525670547) (lf 7896017197248293535772) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 8412679167994082541622) (lf 16040452263) (lf 16040452263)) (node (lf 14564360344) (lf 6272586616372495335436) (lf 14564360344) (lf 14564360344)) (lf 3408215)) (node (node (lf 85837127663781805736280084) (lf 8412526037910170271784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325083) (lf 125351037239368) (lf 12819325083) (lf 12819325083)) (node (lf 107598678058756990325784612) (lf 1044949469739221014) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 981868290710913048)) (node (node (lf 88253503491431971867082756) (lf 837764093523214380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430036163) (lf 125352379449440) (lf 14430036163) (lf 14430036163)) (node (lf 8121147479) (lf 1044953871946678310) (lf 8121147479) (lf 8121147479)) (lf 117656804851798))))) (node (node (node (node (node (lf 548869) (lf 1106016) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 8412553061706957799468) (lf 125905424130211) (lf 125905424130211)) (node (lf 40136939708425) (lf 1053967665184194660) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147497) (lf 8191291210914331230250) (lf 8121147497) (lf 8121147497))) (node (node (lf 385041) (lf 837753101628162072) (lf 385041) (lf 385041)) (node (lf 1044931881915941000) (lf 918833286473154612) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448519) (lf 6494001586253917896712) (lf 14027448519) (lf 14027448519)) (lf 3326247)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 8412697182392592056374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 7231889365801174908940) (lf 50033349713947) (lf 50033349713947)) (lf 3440987)) (node (node (lf 86322065875085) (lf 819747497601056808) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 15704342600) (lf 4094124077) (lf 4094124077)) (node (lf 15571132580) (lf 972868789312208922) (lf 15571132580) (lf 15571132580)) (lf 774704900767711239))) (node (node (node (lf 1409359877) (lf 6346382606463792283672) (lf 1409359877) (lf 1409359877)) (node (lf 10846928731713944436742) (lf 954857685445673004) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291233317385855918090) (lf 8559919828922833928200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3260675) (lf 7674728344649111994430) (lf 3260675) (lf 3260675))) (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 8634058110177997701172) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12396644407632502259728) (lf 7305766411889671651336) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178809)) (node (node (lf 18143619768329) (lf 981870486714122268) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532087) (lf 981886979388538938) (lf 1532087) (lf 1532087)) (node (lf 6510321693) (lf 6272631656766815633428) (lf 6510321693) (lf 6510321693)) (lf 3539301)) (node (node (lf 6375858207) (lf 11274879016) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 1053954470105055308) (lf 12819325087) (lf 12819325087)) (node (lf 57731139051561) (lf 7674737335355692335136) (lf 57731139051561) (lf 57731139051561)) (lf 963862688294420520))) (node (node (node (lf 1122313) (lf 756688308335345688) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 128654404042796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 909801896485765128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 3293455) (lf 8560226106682844512324) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 6862945485923151052828) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 8412553067204515938358) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 8560199052099731406856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178821)) (node (node (lf 972865490711117960) (lf 981870487116922908) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309015) (lf 963872582892437562) (lf 4228309015) (lf 4228309015)) (node (lf 122610177982670) (lf 118757993480214) (lf 122610177982670) (lf 122610177982670)) (lf 3252619)) (node (node (lf 10625756950164884619280) (lf 125355600674856) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 1053958868151566420) (lf 13624713411) (lf 13624713411)) (node (lf 15973834954) (lf 7674638258362913259556) (lf 15973834954) (lf 15973834954)) (lf 12080021511))) (node (node (node (lf 352267) (lf 8043591147639215128600) (lf 352267) (lf 352267)) (node (lf 7046766601) (lf 7896044232040197341236) (lf 7046766601) (lf 7046766601)) (node (lf 936861435992506508) (lf 6051252706886319079432) (lf 936861435992506508) (lf 936861435992506508)) (lf 3391773)) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 122060287959238) (lf 7231790286609372577804) (lf 122060287959238) (lf 122060287959238)) (lf 3490125)) (node (node (lf 837756402579759250) (lf 7895981175048344272936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1405189058061565992) (lf 1026937269984591944) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 7181459491) (lf 936856480001851414) (lf 7181459491) (lf 7181459491)) (lf 3359103)) (node (node (lf 11476967587) (lf 6863008545114027376684) (lf 11476967587) (lf 11476967587)) (node (lf 125358017388738) (lf 1053959968602800214) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943791) (lf 7674728331454972461094) (lf 16040943791) (lf 16040943791)) (lf 117656804573256)))) (node (node (node (node (lf 286739) (lf 15301640199) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 981879282807144492) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 666609718516678668) (lf 57729796874309) (lf 57729796874309)) (node (lf 892989) (lf 7305793455477668479024) (lf 892989) (lf 892989))) (node (node (lf 385055) (lf 1026904284635660312) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 8043735278220454035508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 7674593206973476683784) (lf 14966972619) (lf 14966972619)) (lf 3457325)) (node (node (lf 954862087519248530) (lf 7822239228152575868956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318524526761) (lf 1053942375477149750) (lf 97318524526761) (lf 97318524526761)) (node (lf 12765561280206010400794) (lf 972874285930905612) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277151)) (node (node (lf 86321998758028) (lf 837761894499958824) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094009373) (lf 954875277631717452) (lf 4094009373) (lf 4094009373)) (node (lf 16040927431) (lf 8781587012478017601562) (lf 16040927431) (lf 16040927431)) (lf 819740903148535836))) (node (node (node (lf 2483134469) (lf 7822122132363240767512) (lf 2483134469) (lf 2483134469)) (node (lf 11342766243) (lf 8043744281021662281772) (lf 11342766243) (lf 11342766243)) (node (lf 129206509478091) (lf 7305577260705321746440) (lf 129206509478091) (lf 129206509478091)) (node (lf 3178761) (lf 8781541996272953114686) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 963853891194765336) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 12080382004) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027440272) (lf 8781505937789120135176) (lf 14027440272) (lf 14027440272)) (lf 3309881)) (node (node (lf 2214797333) (lf 7822338307344378200092) (lf 2214797333) (lf 2214797333)) (node (lf 1532051) (lf 102262635036730) (lf 1532051) (lf 1532051)) (node (lf 1826911) (lf 972870987932844052) (lf 1826911) (lf 1826911)) (lf 3391851)) (node (node (lf 14966595743) (lf 8412634124301227360296) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 125358016593996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638241449) (lf 8191291205416773091360) (lf 15638241449) (lf 15638241449)) (lf 11543085063))) (node (node (node (lf 79790579942186610048679940) (lf 7527046284777389129752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 819754093060210740) (lf 2751782921) (lf 2751782921)) (node (lf 51132458688581) (lf 1044909887320145928) (lf 51132458688581) (lf 51132458688581)) (node (lf 3162391) (lf 8191291226307494019142) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 8043537106642709839900) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470564) (lf 954863182198407222) (lf 96768634470564) (lf 96768634470564)) (node (lf 14497259668) (lf 8781587002582412951560) (lf 14497259668) (lf 14497259668)) (lf 3227975)) (node (node (lf 50031738724379) (lf 1053928081825988636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183462) (lf 102262635233338) (lf 12752183462) (lf 12752183462)) (node (lf 122609909481630) (lf 765702099425329174) (lf 122609909481630) (lf 122609909481630)) (lf 3449251)) (node (node (lf 10805829785) (lf 11275272232) (lf 10805829785) (lf 10805829785)) (node (lf 46734412161093) (lf 1026937271326900308) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857655943338) (lf 972886382169604132) (lf 130857655943338) (lf 130857655943338)) (lf 837769595309211702))) (node (node (node (lf 80999653353768227677749252) (lf 810731503863889944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 8633913994989921583156) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 7305631303900850290696) (lf 1695823) (lf 1695823)) (lf 3211553)) (node (node (lf 46732801155093) (lf 94568469331996) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 14899929286) (lf 972858892767887372) (lf 14899929286) (lf 14899929286)) (lf 3375445)) (node (node (lf 981886983952621714) (lf 774711502937882664) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 117654187327560) (lf 1531963) (lf 1531963)) (node (lf 57731139264549) (lf 118760543928342) (lf 57731139264549) (lf 57731139264549)) (lf 3506559)) (node (node (lf 1400995) (lf 7896026213243641315372) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 119854821277786) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 8191246172719034187814) (lf 811091) (lf 811091)) (lf 9060679752)))) (node (node (node (node (lf 1204359) (lf 125353386246244) (lf 1204359) (lf 1204359)) (node (lf 810742502202319010) (lf 94566053642284) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101532530700077023300) (lf 5460866824533992112136) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 210014640652382) (lf 7674737344151785357360) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187975) (lf 8043699234030272217112) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 954862085102796852) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 7674611221371986198536) (lf 16040845519) (lf 16040845519)) (lf 3244337)) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318390276241) (lf 125356540198966) (lf 97318390276241) (lf 97318390276241)) (node (lf 14899962010) (lf 1044953870201847820) (lf 14899962010) (lf 14899962010)) (lf 3440993)) (node (node (lf 2214846487) (lf 102265856147496) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 954875279242330188) (lf 4228341815) (lf 4228341815)) (node (lf 15973810374) (lf 972867690203217952) (lf 15973810374) (lf 15973810374)) (lf 1026906486007955484))) (node (node (node (lf 4630814725) (lf 702645112806801432) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 119858310889516) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 693629111150755848) (lf 120410416439491) (lf 120410416439491)) (node (lf 3326217) (lf 8781587032269226901566) (lf 3326217) (lf 3326217))) (node (node (lf 2214731785) (lf 10201333784) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 1026919679140855860) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 972885280778911752) (lf 6107619411) (lf 6107619411)) (lf 3522875)) (node (node (lf 119307817394325) (lf 918820093944234012) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074901) (lf 112162668904506) (lf 4094074901) (lf 4094074901)) (node (lf 53332690001951) (lf 7674737328758622568468) (lf 53332690001951) (lf 53332690001951)) (lf 3285391)) (node (node (lf 999903581619609754) (lf 8412670153098246389800) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1450145) (lf 13691191372) (lf 1450145) (lf 1450145)) (node (lf 59930565173323) (lf 7010510435711887654948) (lf 59930565173323) (lf 59930565173323)) (lf 819754097288069172))) (node (node (node (lf 79791760605869320014209030) (lf 8412490000317058220056) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 8043600170231632674868) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 6125012661583527231496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 3293463) (lf 8560289158177139441734) (lf 3293463) (lf 3293463))) (node (node (lf 7674638256168252833928) (lf 756690507358601244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 1026920777310076982) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 666609712141336588) (lf 1761367) (lf 1761367)) (lf 3424585)) (node (node (lf 85232590957989897410068490) (lf 1026906485001322524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691323417) (lf 1053944575440011322) (lf 3691323417) (lf 3691323417)) (node (lf 53332689952801) (lf 936838887815544854) (lf 53332689952801) (lf 53332689952801)) (lf 3219847)) (node (node (lf 10805780625) (lf 7527082324569524437036) (lf 10805780625) (lf 10805780625)) (node (lf 55531042021381) (lf 981902372954128470) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315693645) (lf 8191291207615796346916) (lf 7315693645) (lf 7315693645)) (lf 981884783385329718))) (node (node (node (lf 112711552868493) (lf 819738701508034584) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289445) (lf 963869282075738164) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 8560009900915381501960) (lf 7449747535) (lf 7449747535)) (lf 3326241)) (node (node (lf 86321931657363) (lf 810733699665920028) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 119311374647448) (lf 882782497342144524) (lf 119311374647448) (lf 119311374647448)) (lf 3490133)) (node (node (lf 33537319477275) (lf 7527082322370501181480) (lf 33537319477275) (lf 33537319477275)) (node (lf 1414164371881811994) (lf 1026940568519524424) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 59930162274341) (lf 936859778536783894) (lf 59930162274341) (lf 59930162274341)) (lf 819738704125280280)) (node (node (lf 55528894308389) (lf 8633895976193365557292) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027664488512367419398) (lf 1053962167626055770) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 958549) (lf 8191291208715307974694) (lf 958549) (lf 958549)) (lf 981902375571374166)))) (node (node (node (node (lf 1597587) (lf 128650914381835) (lf 1597587) (lf 1597587)) (node (lf 1026919682631073957) (lf 8633995055385167888428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 3187075) (lf 8560226095687728234544) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 8043735262827291246616) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750395977) (lf 7674638242969750470664) (lf 53331750395977) (lf 53331750395977)) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 8633913981795782049820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499317) (lf 12214796342) (lf 1499317) (lf 1499317)) (node (lf 6241869901) (lf 118757188091924) (lf 6241869901) (lf 6241869901)) (lf 3391845)) (node (node (lf 4228112411) (lf 963862685005971496) (lf 4228112411) (lf 4228112411)) (node (lf 4228309023) (lf 8634058123372137234508) (lf 4228309023) (lf 4228309023)) (node (lf 15973531814) (lf 8560145022098342395936) (lf 15973531814) (lf 15973531814)) (lf 819747500218302504))) (node (node (node (lf 581639) (lf 7822176175558769311768) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 94566053838892) (lf 1384489) (lf 1384489)) (node (lf 981897982156300482) (lf 765686706262425608) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 128653061865496) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651596) (lf 7527109351664846848054) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 46734814781461) (lf 972886380290555912) (lf 46734814781461) (lf 46734814781461)) (lf 3277119)) (node (node (lf 972865490711117960) (lf 8634031075386093895708) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148056213) (lf 116560715481146) (lf 12148056213) (lf 12148056213)) (node (lf 6376087631) (lf 8560226080294565445652) (lf 6376087631) (lf 6376087631)) (lf 3359091)) (node (node (lf 53328528777233) (lf 981877084186689576) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 8634058127770183745620) (lf 5033746499) (lf 5033746499)) (node (lf 13355938164705535475786) (lf 8191102056431446442020) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 98965106786356))) (node (node (node (lf 92368641532038) (lf 6715425574329711493144) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727112224777) (lf 819754096281436212) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 7305604282303086018568) (lf 114912724082885) (lf 114912724082885)) (node (lf 3244315) (lf 1071975472529522768) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 774704902646890524) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 7822338321638029361206) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 6124985642184786214924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375437)) (node (node (lf 120407060603027) (lf 6641602578033813061672) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120606761) (lf 13690830920) (lf 8120606761) (lf 8120606761)) (node (lf 12986944728738600452128) (lf 936853181466918934) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3441021)) (node (node (lf 2885984291) (lf 810742497369554988) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 117655798022230) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 972874287675736102) (lf 7449960527) (lf 7449960527)) (lf 963872583899070522))) (node (node (node (lf 112161729937549) (lf 819738703118647320) (lf 112161729937549) (lf 112161729937549)) (node (lf 1044931881915957412) (lf 12080185396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989319) (lf 7010501413119470108680) (lf 6375989319) (lf 6375989319)) (lf 3211559)) (node (node (lf 117110136283283) (lf 8043591149838238384156) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 8634040096878999814198) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 972862191302819852) (lf 1794139) (lf 1794139)) (lf 3424599)) (node (node (lf 85837127663780156267462668) (lf 98967321215016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911211163) (lf 786504) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 1071971067906097174) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 1026904286984699928)) (node (node (lf 88255274414894044227608610) (lf 7527109346167288709164) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14430101703) (lf 15704342624) (lf 14430101703) (lf 14430101703)) (node (lf 8121147447) (lf 972874287944171562) (lf 8121147447) (lf 8121147447)) (lf 1053962166686400523))))))
set_option maxRecDepth 524288 in
private def p33559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2a7e6c2dd1f3302f418246898d120a427cac3450d013e260cf8f8f1f12070a7c7c19f007a0d2c7c746bd84961af2784c5190a991b0638886c08d7b02e47cc468185ce00f40cf8f950d023c22342c3490d091a0634087470d7928be29a8a2e9f9718e432dc7550cb5048e06d81230231017e020805e9f93125c7d7450783ca0862280c5070a0239ea7e3c4930b3d19160658f2a812b191404a4fc581aa3f0e24380aa9f830354329c4890155190e13d805e8c7f00e404a80390c7e190c3aa87470c5e194c0278119047e0d0c11e4fbf8d9618ba314c03900d218a47d24fbd855a0c127ddcf89038d3cde79b80949f730b847844fb781aa3eca7dac6cd0db71d5c36d4fb385da02aa7d8c039012a18fc3aa862f00a600147854f3f812a3cfc08d46cf812a18fc32187550e8e18bc3678051000e0fc27d7c04305de02aa7d5c19f00ca3eaa7d6c34b0d093eae06f834b1ebd3ea62dc8e7a9f4302e423c8fa09f4b11c401c83bf1f493e9e01c8fa588160fca375c6eb09493c4678880948c93192404a4fa38072049c08d4fa184ca1034312c0390c493e7e15783049f17049c7c54f9d8c7e02527cdc0950c7e1d547ae4f0b9e1608927ccc12b0d091d063ae87410be13e5e01c82450052013a7cac37307413e4e7b186969e37049c05b824b05b61a1601c8f470e221a14111800f000a3c6a7a3c0390c6a195c7a34f379e6e08a235fc7370d7d3c7604a8f1d038d3c9e7a0865e8c43005404a8f270c411b263a386c88dab1b0c36a4f9183ce085a320c64101293d967b281c29f1f037c08c4f8d8a3612dc298850a9df7010c77d428f80ce0a3a359c75d0d653e2e01c80b7032e070c08c8f899e8219c27c3c041019a017a7c2c0c7059601ea7c1c1d303153e06177823c9eff184c3a5875d0eb518b631686f69df70bbc77d4f7d8ed61c163ae87049ef717742cc474d8e9e1d32323c64701293de6380871b0edd1bc63ae86f09eef180429a861a9eeb06c41d7405d808201727b9c39706ed3cd60628f348ecf1da43b38ee09ee3122c0554f6f892e15327b6c0c300f53dae04c807a9ed307841154f678e8e1a027b2c6711ec71d1c3184f61824e070a7afc03b012a3cfc08f4f5d8d260c2a358c7690d613d1605383ae8d131a247a283069cf717c43098e7b0e7d3d6e7ab861a9eb317cc7708f578c2639ec3b34f158be23c5438e4f4f80ce00f40f08f4f052219fc79ec7570d113cde79e86808cfb00f47a7462b87a23a8a314c6d5012a18ac324461f8cfa1a1430f86290c5e1b4c79b4f558c860252312c0950c7e190c30f86250c5e1b3c79bcf3700a53d4e3a386ce9ea31a1438886d29e9f0784112405d824201727a6c3bf09b60fe27a5c12b1e053d2601d80b904c204ac04a863f0c86187c312862f0ca63d1e027800302313ce679c80949e8b1d5c34a4f43890a02aa79dcf3b01293d063a386529e7f194c79ec7470c853cee3228ea702313ce632383090d3318a434c4f37800e0fca79ac18900f53cce353864f8eaa193a798c03b005202dc0938f03809e0254781862e8cc31cdc3304f2f8d9619b278bcf170cf93cb60ce81189e57010402e4f298eaa19f202dc04100b519763ab865c8d971d543654f278eae1902788cf110c8d3c9601e82490446070c791c67d0eaa19b2790c1c31e3f025478ecf030cd9195632a87370d053c6e08c804f1e33193c78bc7550c5d192e3ab864a9e2b1da439f4f13817a3c1a019c339006607f2788c2231e1f18a4342472f8eba1cba786c0bf03853c2e34280950c52191a784c1e104453c1e1828f05812a1a4c781c7550c7d3c0604c8eff81360eba77ec04305f63bee0f2823c80c301040304ef98bf6186477bce6d0c113bd6299855a9de7008410b4ef189361192316c62d0ea53bbe02c81449ddb149c0de855c9dd701d42364ee9829e05f2770c5fb0c351a7e3ae869e8abf184c2af8ee10eb53b9e0f480229dcb180c30d4ee38ab61bc4770c75d0e293b7e081818a9dbb13c474fc103099d1a863098e9f0d413b6e1fe83ca8e871d0c2f846f38e9e1bca76cc6ef0e071da43814ed78be21c1c3a787428df71da437d4ed587060cb41524ed38e9e1a82768c1d500ea0632767c605022a1382766c2f705453b2e17a82a49d930f8c2324ec7886a1192762c6091d87156c258c74d0e9e1c5a254c4a9013a12c2760c5f70966130a75fc01f07c93af60f382f705493aee020827900c13ae619f80e302113a361e48e8c9d6f12341e484469d6b33242048cbe9d670c1c758c67d0eaa1a4a757c099013a153235dc7550d753ab604e80a703b13aae02080cb026a0172754c6d11d4f1cdc32a4ea58146008a751c5f50b023a8630987211d3f1d3c3af4e9d808a12342004e9b892e02aa74cc01f067e043a74bc0cb008204ec02e4e95826e13f2749c489095d3a4602080cd04ea017a747c04104f2017a746c48d087d3a2e24484af013215322a5c1af03b1151e2a580a70a8d3a2624384ae9d0f0104067805e9d0b121c2004e83841a008a740c51f0842174c73fc5091cfb184c3818e7b8ed21d6273cc1eb054539de3a5871f8eba1c7a73ac2bd1ce7184c347873d0ec139c628f84210a1d39be28d850a9cdb1d24735c7690ecd39a673485d51396084c55c4e699cd2278c109896c9cd3084410a897e9ccf146c2988e65896e1422304c5f30c11) (ReplayFast.packedGroup 6 0x4146828866aa0f341e42614f7f8be63dfa680c1791a0126de78c8118935726dc4d583d11339433e2ea828d0e7e1ac41ba50cd9cce14c438287150ab9432e03382d90c8d3ed623c83bf07f23ed421450c988fa0efc1fc50c781be3cfa862c517088d430e17381a71ea943060d8837f02cd42fe06881ad015542f60d780aaa1730bb41628de183ce0a8a651d0b91946093c6f050bb8196016a85cc2630492098464947678ece1d2285bc5630afd42d6226844b19cd409e81383f0a1673df428550b1808a13b2857c0d3018a33b2754c47308163aa41fb50ad882235a2855c7190eb142a617b80aaa14f036c06f8cd89e7f00ec79f50a5833a054c793811aa147027404d85e8a14312041f9509f86fe3b3284ec5eb0c2d426e063807e8a7f14fc2ef86169cdb39b430d509980f2064284bc2f1075d42561a38d58a12712cc262508d89664232848c55d211f1c643b7508d9eee1314845c6f30ed942260708166a10f0e4c7bb50858cce1c52841c7210e61420603c82d4a0ff41e4264446188c212a283ec46320f70f1c1f250798dee1d6283bc53320eb146c2ae50458ba24112839c6f10e3e15e42f784c28a2314f428850678bf610d428a90670b8d41c62ee8616a0df0f8c269506d8dc21c52835c213068141a637984c8a0cf17742978616a0cb1ae439985c2a0c70584830c4350a31417e1f1858aa0bb10d428a505b8e2a156a82cc3cd0999415e0b08516a0ab14cc28650538e0e414637984c4a09f126c2ad504d898a130c07383cd032211b40dc849b0ac140fe28e903ea0970a742e450498e7e1ac41bc4f7f9efe1822384c6e50e11411e0f382a4a08b01a40339040a087041c1a050418ac6170a81fc4b50a1d3dd617b837f1ee940f601e86d31ea63c3c7aa903b8016089281cc06908fa1c6a81bced10155343605d80af0172343281ac3bf081a40ce1f98ea99f7e014a31cc1af01a6194a091c03b09b61d1c754811e80df00b401d80b100de048c327863880df05ec037503185ba0e82817c02b017209942098052a05b0b74815c6470d820e82814c02b080e0fcc813cfbf00a140962a18514a0470d1c08c502181ca0c840b3500f819a403a80fc1a30696046280ec0e10356060c0b3421f843e406e19182189e23019401e82e7033e3c4280cc34b1fad405e78b82249f1f0d2c7c7865504454056232807ea027093c7dc50118e6e1c1c284500f84f6017a806c4b50a11402e0ee8f971e2e088a804c1391e551a86350833ca00f09dc18e500586e6067c0a95003874e02aa31ec63d00dd400617881b51f813a6e0da8e9a9fff038c0854ffd8b9a17a27fdc0cd1e553fe629486129fef0f142004e9b85fe3a6a7fac3491e5a3fce32a82289fe312242a74fef892610027e2cfc51f713fb61a48f2c9fd711540384fe9878a13942004fe7878a0f927f2c02107cd3ace16d8eb304493f8e26d811e8dd71c6c3754fe1840a008a7efc1e9042d3f7604c83ae9fb707a410e4fd9877a0fca7e2c6830d5a0d927d5cea10afd3e9e1a48fb90caa3cb27d1c58307d13e863278f2c9f3b030c02f463d8c7a19cc0e14f69832a05cc0138f649e9f0f141f4468980ce0abc3444f4d8262013a344c1df0d113cde0278f191e593cc63ac8f258e32156a78dcf291eb93c2e22b86e70eb11da60938f2c8ecb1a64185463f808618fa3b1c0bd1e491a2616c86888ec300f4785475f807a3cda3aec0691f4118a623c86288c3f00fc30f475b832e3cc23abc2dd06151d561738faa8e9f00fc7b4474788f63d32091c1970245190e02286428e8b01147e24743832e3e8a39ec1971e351cee2398fa68e730b847a740538072014a027c039009d015601c805480a300e402840578072015a2bec5f50af915fe2fa857e82a701940a94223807a088a148c06705210556032815482af01940ab43f5807e0fd21f9c03f07e501be031806e884b01a421243f1807e0fc21fcc03f07f10fde01f83f6844f00f4113422b807a08aa112c03d044908a601e8228823f00ec08f411b8076046a08ec03b0239046601d8118884f01a4213407180c601c219ec5f9067913262fb84c8898f17dc26344c58bee131214ac067052910a60348428898717dc261429380ce0a4a2c0c5f50b0115e62fa85788af717d42bd47378e9e1d0a37fc74f0dfd1b5e3a786d68e431d3c39047358eba1d12370c75d0dc11a363ae868c8ccf1d7433346238e8e188a394c7470e511aae3a386aa8c9b1d1c326471b8eaa3e72362c7550e6906a636281a88d6f1b1435b46a58d8a1a92348c6c50d211c6638d87188e171c6c38547018e361c0237bc71b0ded1b9e38d86e68e671cf439946e58e7a1b9236cc73d0db11c8e39e87228c4f1da4313472d8ed21cb2361c6c30e751bb636186ec8e231c4439c472b8e221caa357c7110d5d0e4639b83908e1f1cdc38746ad8e6e1ab2339c7370ce519e63ab86788c271d9430947598ec6184a3a2c75b0c251cfe3ac86128d731d84309466b8ebe184a2f8c7450be1189e39f85f087231ae41c841a98cd606a200ac6270029188e31180149ecb02dc01c8f649faf0dcc0cf82e307413ee601e8fb89e5b037c01d8f2c9f03010c7c04e85808a3a127eac0cf1d113f4e0698e92847b010c11e4401808a100274ec3c91d393f460678e8e9f9f030c7954f659eca013a347c73d0d1d18c631887470d2e)) (q (ReplayFast.packedGroup 6 0x1ad2900c38506f147fe1b18868a3fb0c6416a51fb8e62170a8fcc5350ab947de1e98ec0a3eb1bdc3a990e6a3e739ac7bb51f18ac61d028f7c95d01e22f528f6c5f30bee2a5a8f5c2c5077147a61c2838d123d479e483838914e1217e1ac885ea3cb1d2c30451e386aa0d841af883aa3c306e41dc51df8bea29ba8eec05f0279476e0f582f50555476637b8e78a3af17444aa506581e21fd41aa87d294df17445375049870a4122537c56320c929b617c85e8920729b41c48902920b29bc1c48904a3ab2ad42e88ab8884b11f421251058a5a44128e0c407238144e605d91388d0b093c34251b981820c2a861c03d21853aa605d8ea88247069409151b38902178a7c7c2e71f1d3ace1268eb28d7b0b6c35e4629817618a28bbc5d123713d3624d91b29dd30e2477440f5804e3d3206ec0dd01e9458e20691629cab45dc72a5129834244a288cc5d1223142fe17890bea14b06bc2a7505581be4292803c0d5200d408e0d190228a2312dc2884f698a364152096c12d1ed11d5e05e87568e9f0b943a74747807e1d1a8ccc1b32331461e0d99186a16f174485b4e798a46424a321c0cd0c85381617a8e789c0738147018407192d47368e6807ea3a711048e8c3c709a5473e1f384cca39b026c04e82a5004211028e5c4971fd30be405547ff89263fa23fcc0690ff2399c3ff51c983f20b028e3c01d04351b3e3678001001a409a8e2c34f0fb947061de802b049e0d248e0862f0d963ca41f9809304513c5e1a4812b049e036c01391c50232023c04282291e2e013a8e2c027049e195c7538f0f0c6608a40438f4ca3873c640284efb84d23bea7f5cd331fd547060958054a37f07741218222a37b125c8ddc1b50a99446e0f0911aa3730f5485b4d859b0a30142eb8bb29b0b174c2e88bae9a030e341c789e499ff33fc6808d84a36f34646258125186546d645d889b07aa229a8d9c40b1c753ad68b48eb4a2eb334c8b4d17522d146c61ea83d3133546be32a811ca35b07741738222a357030c03e51a984ee0b142c191a783ce08628d2c1b321113ba62908ee89def17ec77b8616a3470f1474251a18a463dfa765c1eb1d95467e17383450ebd467609980b7009d466e01b840f0aea0f628ccc48f0a2615328cbc4330b8d465601380b9009d464e14e82cea3233c9c0ab518f8cf219fa68fcc330256347a8c6c5d70af145f68be84070816359a8c5c51d096a130a8b7c1dd22dd42ae8558560a31313fc2a451878a2605a28c2c197017a3cfa31ec0b10c7933fe0bd817319fd460e0d28e3f89b6046a71dce3b0822104c7284e3b9c76105471f465f83463eb207ac02d02f203d2326c64d0cbd02d616d875e806b00d405a518189a613f28bfcc6d18e2100c637517d8082310c8bdc4031891458e2049162a2f30d2c39e462d8c5a182272ace3d082639528bbc407081a392a8bac40b081a39728b9c1e10ec119f6170867ca017091480546958cf21a528b8c01107f145be1209134a2db33142288c24a2d7147486c4da19b42102c6d151699c9a105472a51678e961bc426441e383c6189a8b2c6d11ea63a9c7aa80090235458e2028cb4a2c3158c2e8857aa2bf162c2d84fad85ce3eb28aec19719ad3e8e00d8fa2a2b7193c08c51598bf6185a8abc4350b8d455603c846ca18f0674863515383f217642c05151867215f2699c013000a40ca616c045185a102c2088d32985b01140208c2f080630b28a2c0412289453e28d8f5a9caf18bc36583f099830114020914f1cae1054660514f8816102466a5029877a40a28a6c241048a3282183cf93060d452e02284eaa29307646915147808233428a2cd19228a04bc614c1291851451668c8041185730e40928c2a9a3304cc098812b1a3137be1158655023d35c602280431ae20d246f7514382c2062a89ed13d1d9d450610a858a9a8b01046a28c49025231c26a2c1330256351289fc0450086166a89ec6fb0e2544ee0518097095d44e631986d108160fc40038050a26f17142cb5031833240c289ac2db0ec11a1609586849fd7187c1124fcb864e0aaa05ac0b5034205e42828feb1f961c42899c1dd22630ba4112512f8bca165a896c46322570f1c21f4f2183323c82388c0dd02f2055236ec1ed0479109621285e30e221b72894c50502ad449e0ce80df023d449601d81a50c8d448e0d180db024a408a890c0e30646042288fc097223b0f1c011511b85c208aa870c1a3023d24f62169024914743842f14835a236228c41a80ef1279228e07580f11145446e435890301da2a4a88ac5d7222944661e991178ac615e288ac3d10b4615e2889c1ad215144462bd85ef0989443e1e99072a21b17bc25f857ea11b148c8465105871e4412885c07f0319442621a846aa20f1b9c392507ba0f61612882c5db00da440e35c86e508b9440628d85330a1143fe0998560a1fb01e416850fb841e0b3280bd01700a536de1a38db6a1e3148c2fb90f099f7039c2624cf7a1f633ec2258cf6a1f711342288d66a1f342ac2ae50f79cd6186287ac5f121e71bdc26150f1872e433a877c10520d543b62ee8618a1d71cd4874c74b21cf17ec30450e58e461a8a871c0e7031d43863888646a1bf158c2bd50dd8b42161a86dc4210a11436625a84c48df31a9437c50d7804a013a81ac479206943567ab8618a19f0e1c86750d38a66142a868c7370ed9) (ReplayFast.packedGroup 6 0x22cc971855a91670f8c5da47f189420f8c97b8f6906de12a452387f110032e8440085250bf21d6438c88b3256a2de2459c53506c222cc76e8bd88fe314cc2f0838b1442108472c849f14291786299851b0bf617e40b887330e7e1d647ad80690842108c735871922b2156c2ae83610bc202fc3f88f20948f05c45cf8bf50bf617e42998a4707161cfc3ac8f5b21f239ac38c835506c206648ac855b05d602fc1d081c30d7619b2401c45720da156a251c4a31e411286250880325fb302c2ea8a4aa5cf4b9c2e985d514454b9e52485db1769200e40184a117f148c676e9230a5970d4c45a480389424bdc7b4880325030e2c52548038a66146c2fc87590e32200c605873308422eda923c2892501200e8278ec8894312841aa83272596157e2ea89f889434bdc2af92e7094220061c58a368bbf14d4923915889432fd42fc81711742200440185250e7e1d64735871925fa2f6429a8f7722b215742ad82eb0bbe0d842508f20a5fb3b741b088b2a5cf4b9c97e53018a6628842108a1509524bfe24f8e58a5fb17e41aa92cd0e6610841938ae8a523040c94852fb846a16bc2cc455f9ed24bdc764846b0936157c19392f986aa2c222afd2f90abe4b9e1c592e68abf14cc28d806b0bf21ae439f855f1eb21ccc1aa868f1cd606e41c9832722b20ee42dd8303057e27e297cd2f90716291a97cc5330a3617e479852f7a5e6300a97ac48b095d4bce1aa832716214bc62cd859925df12542004f699ed2123c8cc854d25d702940da8ed49ed33da452592e7864e4b6e1aa89f88e67146c3994f69a5b64b9c19390570baa0e2c2fc841f25de4bac399c73f0e061ae439985331ed244040a485ef0bda170c7ad92af85124aba977c51b25d54bb629a8ef6a5d72c241aa8bf8a5d327cc1aa8a3ea5cf415c1938b1125ce11141e384d302060d541a988b8a5cf0f8c1aa85850b5e4b9a43bc36110ed4b9e1a889c4a5cb0524287524f896e493a871c5f90cd61ae4769868f067a0b0403590e2a5c7127c5c34bbf8a46146c5df52e1865a008a96fc1f91d453bb629a8eeca5bb127c8824bb39766176c52352dba59a302a96cc1bd21f14b5e1c58a48a5ab137c969c6ff0e0d301660285a3170d4b4660285d9148d4b3e1aa8b1aa59b0d54965c32716354b262d0858490b321641ad89f6973f149428d8b9ea58f39ac84352c5871607e495652c3a586147c28d8baaa5872fbc2928ba2a5830e2c47852bf818e01ea95ec53d0a662f7a4a5c94b17de14844a9494b8a36149c4a552bb950e147c5514aad954a146c55644e789e2139a95cd2b91202148455152b98a36149c47f487986c221e295bc355161a146c58352b5893e156a959c5a30af64ac673b8608a55f0e4c1c152ad8cd615fe7698721067a4a7c2bf52ab879a134a954c5270f354a9e1038586a54b3cd423652a3899a4a861e383e6a53f0f3407384d2a53b2ac42938908926f4a7449b852512a54a762968527175525364a685250a4e24ca4a6cba50a5a253247cc8f9150e14b448048f98a4a149c47c528795de146c5784a25944a146c513493b8ba24a1c87549399272146c290893a92732ef429389389d873b0c873529b8bb21cd294cc1f913ed4a5e1e9911921e743cc3925295896a4a4e2598bda928f14ac4a35257a4ae1822435c35b10d54a460e981908adb15b473d4beb8a3a148c5f5528f8bae0f5483c49478a3a148c4a3528d896a41e2945c35513e14a261ea9072a50f158c873874b0e3e1cbc2bd82b5208149fe1c5927ea43b14742fb920b243a39f2942c0bf1e4129be1c58a6ea50714742918aa2973b1474294852317394a060a4838293d30d544f4527f83f2496a93ec4db19e11cae39586d2a4cf499c392527b8a6a185a537c52914dd49e62918914a4ef0d5457851758e321c0437b8601096614d48ba50798bee41e293ac5a322312bce1aa8af2a4e70d5456f517786aa27b2537c3d50ba617dc3ac866b14de1b9c390845b056e45da938c35513d528762e88a1ca4df17542e989d6975b1c848bb4a418d4a0cf250fca410bb2175c50f4a419482176c5d64a1d8baa174c50e526d9ce60b02935c06d0eb21b9c22d492f926249ac4978525127549ae293852d171d24c629485230a5624c2934d0e50679499e37b84c8a4cb0a1c8d582d4a4c7052428b52618a6a43e292fc3c9091a110292ec5d10e69496e2b185d124b33a842bd52578e961c147335255890a12ba929c38911ed24a60a78928a4a30d541af898aa49f14f4284524da1ce492e2d18a7ea4931c8485b5247a11e156a922c5a31255490e223848508d912c62ae84b10c11490600f8446a47f0b1c1dc523d86aa2c5a91dc5f30bea2ada91cc5f30bf21f3291bc01d003e0aac0548446a46b007c0865233803a05ba918c8b506a62c2a912c01b244948be18a82d4a45b13242618339221941062e89040a457039c84c52298bd61822913c159031948960518446a09b1d2c3a986f10e3241328f4c4af01a60632482d1e91209488e37b8724a44339f481f521f83ce161a90ec4b524164844383521b86aa2bda90cc5a1242f0f342c241bf837e1baa90ac0d3095d484e24885e8a4231bcc19b84c4a41f0c5410882d4a41b0b9c342520b896a44028bac4c309be100c2ad4eb59d6a45d2904c35914b1481e8808ed90985481609e84fca40703043755069a0d2))) (q (q (ReplayFast.packedGroup 6 0x39c696885d50ba2290a5e0ce7d1f192eb60fc90e29747148c9434b9d8a462892517c533145d22ae299853511552e4e0b090570a324bac99b4b8d9d42445a573c52317812b66291851b151d2b5696984e0959b108422b4aa7975a19aa50fc0e70991287650e8a1e951317d492d4a83a4461602274c4e909d6124c2a64a29821a062a50dc2fd0db9286604e854e802b0c8400a4a13814e12aa4fbd13d0ab5278620f8ef0901b123c221480984261622400c7030a151bd61e7849f1dc6462a345c7070de6462a2b2c529175100562b280151575128629285231505005637a84a1002a0584400856523da415c29788090c220584545868b0ede1c642ad849f14fd1a2e770915907261a2a404c8b3152a202429181b90e6a19ac0c5874b0de6039c87392190991202654a852321f11bd655785659002128400a832720ae14bc2b28c03250217e4459816117aa148c39a876b163e3b9430183930c2e1a2e1c185dd1d96167c92f85188c471cd43b586168acb005482b852f064e200497985650acf0e2c96d456582c20c9c2fc88b30942486c291866b21f21bcc0dc818b01ce132426283cd0bda4b247bf4501891e1102147c0e7031503a60ef86230d160a3a016cb9d1719005600a8801155e03a4554930513c22a2c53f84b5079e127c016918b08421bc4553905a81d3489400ac32710020052016c3cf093e130c22b86e50de900562508a19173a0054016838b01d228e45248a23142e12d421083cf240d03a61c5928b01d212d41c5860f243a14cc90884210e2e4ad450940e9871649c2016c5f9005a4b9c3ac86f701d22dec5d183cf093e1324855910301ce06e4035819081d317e439f8e6b0eb21c2c5d380e90a020f3c946450195122e22074c5f9176a2bac39986030a6614042dc8616805b00b41aa80e90bb6174c4fb40e995ce17544f5402d86aa2c242fc87590e320d54946802d079e2b64210921c805b2b348758533081e156a00ac4a1143205c450d801507164ba200acb9d0bf20dbc3ac86e70dee1c2c5148b1317562e044068809267e2fbc6008e71079e180c7408e7b0842116c99e81a10ace159401680e902a6198400a4a29973a17e43ac86f706aa2b9456a8b05079e462a50cd26f14322bbc1aa8bc294332864514838b22ee28b2514c5f914522f4c98a8b96945317e49398355262a2bd250cca190bb6174c5144a199726175450c526fa4ee2f2a544c421241527869378a8913c148962508a94a1a712d47374e7197564cfc5f78e7118012ef60c5818f018a01fa5c7c02107c92e365c785250a362e325c7cb8f0a3e2ef25d3c4b521a5286e5d385d30baa286a5d3cba70bb628ea858c3df0b153bae5e885d5145520068588eeb0b5e16141ef931325ae0ecc40050b19fbe4b842c54eeba62e12840b0815902ba3bac2c3858507be48941038ea525ae111c2a68097216212bc27e933b08d1489677593490b0d3da68c58aa89dd73da49978eea93430d7c4d04eeb82c2162c9a48277244a0ee496b81851dd64c629a4c32d042d3da67b4932f87be4cba9a2c35513153da62d783a3074a05640b093170b16085c77e801900423da403a80ab268a4d1e1ff859e930f0d544c35345a5ea484c23253438a4614745f753418a3626d2989c383065a4c4a99fcbef096a2f2a99ecbef17961474263533b830e061409e804125ad4c5e98b816120ae4bac2a7842d0a314ce6244842d08c91d9e3b390e6a66f123c2a753358a461322999c04102894cc672e8db50aae398a98bd31725c30f7c96b801725c14cbe0ae92e1865a4b847528043008a02842f4859ea65b146c5e15313a6264b5a5e0c51b17814c8e02081429dd7034c7755225812e489298cd32d263211b298bd323262d4cb62358465030a12bc0548ed4a6570d5442553298a6a14cc5ec5323804216142c585af042d48960519225095e119298ec27902894c5e7b48075262e119425780a325ad4c5e91292d690030104021828489430c8498e84a120ae058428c848f10011286250931d07c20f8c2228abb26463b7498b53238952151c557931f26452a9e2998aa694af295c433c35b10cd4c9e2ff85fd14a94c962cd8597046617a2991ca8b15522ae453f932188424bfa98fc5350a662a6298ec4a126163b74269810715764c5e193931710d94c6e1c983b8a63310ac257531786b6297298ac4210e654c4e05082a4a62306b40c5530f818e0c72986c97f0b5229fa921c1d30322490c03f530ba60e4c2627d84cca60f040c2694a898bb62a22982c5250a362a12981c09d0a914bde51c8f8d1465490e061813c912f149428d8896a0db149428d8ae29ed3490c2354bb3819212ba5cfc5fd0bfe2bea523c3cb0045128625081610a32415c24792eb0a9e0c9c76e8a4711860d4c58f4a47864e0d5443bc36110f920061f187f1878e11022f0c35510ed12867b487f1176614bc2fc84a125ee291c45985e125862edc400930120da28e2400c5f908424a0439945e187c220042f0838b0f624b5a523c5f906de2e7c4598a47176a2924971906d87163cc25d9ce8b1d911fc625083e30fe222ce5d985d30baa28823f8c4a125ee3da43f888b320da2fe2980c49f16f14b5e19792e0a0db0f8c2fc906d07164c02836c73308420f8c5db48b38fe212841f192f7173e22cc5fb4f258eb214d479248b38bf214cc96b87590e32) (ReplayFast.packedGroup 6 0x2c0a286c6010a7a12dc859861688470f4c5b042bd87aa0f4c5ad4071896a12dc5dd401580e20af400a8bfa857b0c9c00a8071057a301c58a832106aa2aca15ec50d064e0c842118071002a1ccc15e8523064e0c842118071002a16b2286c2bd064e0c842118071002a2e4c95b8aac857b17c415e8edd002a0c9c190842300e2170215ec0151ce20c9c190842300e214fc2fd85f30a1a16b425a82bc8a7f00540388423064e17c482b852f0a8617ec29f90e70b422c5c19081610a320d541ac87c512fa3a8492f93248a7f058428c87490ea639ac38c861b0aba0e4c0dc83831daa0634050853e8be3005473883270642108c0388b93100617cc28687070b82040c0e985f103161cc40a48bc0900701c400a8b9308460c9c19085fb0a1a17cc2d6870709660af62f88a5b0e620af490e47339dba1702398c9f50716296a383ca9d15f9198658b85f186aa2ad22e0c5c110f2296a2e0c35510d516b65798a928a1b2c1c1aa8aa4884701c400a8c0880e3108c28680711805143603892f2884701c41908aae80e3108c28692cd0a1a01c421183270bea484458e8a490716180c2e08bf70a3614cc7ad88030cd60d1c1a985ef0dfe230427085ac8b83108c524838b03f220749088071065e0cb42fa81611726415c28c85432436039c35080230a4a10c45da4071884601c4966850c8a7f3a848e6450d86422ae4211c3270e0e108c2f8850d0b8214fa303c1f9071649a485b45c18b823b745d6453f8a1a17c4383832725b617d41aa8ba324fe181c399880a8a1b0c841938707084617c443a8edd0a1a146c52b450d884621d42f88707064e0c84197832d0e6229742fd8edd0ac617d40b8836f10ce24ec3a587490ea61c143a08e6b0e321f2443687cb0f8e12ec770853f0aba0e740cc81c1012a19840a9850d083e1084545802307ba3b6a49dcedd15a91cc676e873090eb17c438383210ac617d42fd8aa9152a12d43a0874b24991cc62998a568be3108c383832710ea24ec76e81610a32107c82b852f175a158c2e881f9071615fc398876d0be124ee82b81610a323b7420f852f064229bc87385a312760d6c431493b864e0c8452e4875a0ae14bc383893b02c2146420f85d1064e0c84197887503a6062c07392db02c2146419385f503f20e2c1aa833d0d4a184c29185250fa63a8456f4875945206e443a8ecf0aba148c73b48758ba217d41c590f90a460d541b0887492770c844f183210e0e058428c841f0e5217d4925893a94df1d2c53787489d9f1c543898a6f8e5e39ac2f8d041255e3b822e0c5630ba2200c28d92f8884717c45c98707064e4b6c21185c1101517c61908b930be20c9c38385630bea2aa45378a5d24462a9a2f8cb930e0e0c9c19085630bea2aa49938a6f152a297454f8aa7029212d40e9818b0be2039c8ec48038bea4b12211c36108451c1e76788030e0e01c41938a4b0ac617442fa81f9071615fc335851b24613b3e1908aba90071c1c0388321065e0cb482b81610a32150c90d80e71576107c29785d11d9e1ed40118431142e200c5114ecf883e158c2e881f9071615fc19e87310d4616fc39185dd21be42dc2d083cd099a13942cb48038a4a0f4424f88028e0f01c42b183270bea2e4c91289fb146628e43028531096e1d0439b86fd0e0e3b3c97b922310b948962fa8321064e158c0388b93244a1744197832d03f20e2c2bf866b0a364b0c4028b0b00460f7426981032595489652f8aa10c0a2aac29884b70e821cdc37e87071d9e3e3443792238292040c7c1521b89a6063c23191d2a40f08bc2cd50e387ba134a868c02104313d667bc84e09cef21441ad89ec8e6714cc2e8851b0bea0e2c73b81b921f1108e28d85d10a6617ec2b185f502e207e41c592b30e6a1ccc98a8f5921f21c5421181990ab602fc0e184a50cef1bb433b4e778a6617ec2e8851b0bea07e41c587350c261ccc7ac876b0d220e4c30b83b90b76486a5d6c361265529be29985fb0a36297454f84b721a229bc7bb41f58ba207d48714ad5a1ce0d6c2d18862954f0d6c4364a6f868e2b52405c5d10ac607e4959835515a51ca62918a948c77174473b45c18bfa17fc57c4115896e04522d6cedd17cd0af67d485c080e300546048bd524220c840388c01147e2ac41c583271626180c2b185f5057a4d0c99f8e7a857b202c0b08519083e29bc7508baa80e3292c5ea8321064e148c90885f515760e2c0fc86130e7e1a94381833d01ce03bc15e807117ee23045d381d31cf901c60fc85f50a460e2c35c87230c261a9419e910d02e2158c5538e7b0c062c2c03887330b76170215ec1f9071617d430986a5067a039c0b08bad03160a240e9838310fe0e4c903407183f217d4291838b0d721c8c85b83d707a6184c348927f23920af405980710c761ca413185aca4370c0c15e52118bb217445244f7d8a4614cc5d38f7d1dc9481e0b0860307163d6c2978516953b0d5454e517796220d54557513d8bfe1eda871c5a51ced42761aa8afe851f05241474aa78bea2a9a73bc6091cee437a848c6fb0e91045630281150a622b5282dc3d507a62d7a56acad50a153bc630084b70a7a42cc30d4ee38842493a750c43125ad3a0630287369cfb05240c54e6fa122186a30ec5ed1cdd170629985f70e6a17043b5909c8b8314cc28d87350e7e1dac381872d0c3a2e9c2e08393248d)) (q (ReplayFast.packedGroup 6 0x5f49a680050f821ff43fb80e7008601041aa83610faa1dec1a78327020605141c987df0f2a06e47708ee90cce1daa002c17d269a028c04f854f0086005c8a38005100a054c3c181030f3605a46c08dfb1b220d240a787dd064e1f8a0a9c12b1b01001625c91470c02027c0228043002e394c6fd8d8109b23d640a98171021205a40908d911e5a195c787835f1fea089c04380051e6d054e30080431bf636040228e5309b23d6425c91472472028404f80170032078c0848169024236440ce80df1e5a194432b865d1e1e054c88d836f1c120d7c35e82a30f0a0c5471041e38c02010c6fd8d81008a394c26c8f59228e040c0f18127032e0d7c7c580031ec9078e3008807008637ec6c080451ca613647ac91471b66060c0c48d911a2a02bc0f183610ef9078e300851b219a157423c87131cd6078c30d835f1e2112e68a3860100861f343e184b71bf636047ac87b709721e34081935089731f0c04f801702e205a46c8814f064e1eea0bec0a3013e153c0228043002e145c25c93530c02451c0be87cd1ca637ec6c084d91eb21edc74f935f02113a7e6c08e9f03064d943ba417da28e145c403817d210a1e6c74f81831b021e0c9b2c1271b65421600b81710212010c6fd8d8106924d7c3ee417da28e180428b814901ce01140218041002e394c6fd8d8109b23d649b281710a4e0e340848145037205f4842855ca6cb145c04f801726ca3a7c0b383270f1d4d966c080170212060c0c38db31a2a049c0cb802506be3d929a9c7c10ffa4d4c3ca8e9f26c94d4e3e08517002e05c49a981088973028c04f854f0a2e201c00b85350f8212e40b8810926a61ff225cc5350f2a3a7c9a58361267d036e06d84b909c14d9e2e4828924014d961b0877aa6c7107c2e34cc18ece423c2d08cc0a6c30d3c14283930b421d9a9a9d35326bf027c020801726b60e8c0b3935d83a6040c09e535b80860d3a9acc14f1f194d5e1c28376a6ab14d4403535386aa1f529a8c12b0ee93d666ad8ee106923d629a7c4071c8d4d3640385350a661fda9a5c5350ef54cfe29a87fca67b1acc1ba4d5b80860d1c1a28d5aa677074c0a2533786aa1f62997c52f0ecd4cae29584c8a64f177477c52e98e960f34974531985120b3a98bc6f11d814c5618f821aa19b146c86651b985be46e235ec3490d79251e03c846a8b7f17442df4939928e24e288bc5d1222d48ee2fc923a9e7700ec79d502d833240b2989c2c50b991d8e16d8762a2cb00ec8b250c9868a46b27a8d0c91ea208a2982c41100560142981c6830c664bde0279139800a0892813c1272272102c75387430022000c81350c780ca431a94dc5f52535423e2ad908f0c354bce2fa8734a5d70c6418880aaa5d31c7c2c052e781a63dc2970c1f10b014b7e60585d3176d4b6e16a82d306220aaa432c86506c20d8c4bc486590ca0d7c41f52d38a663b928fec07323f94b4605280a70bd139562e48e050b3d101672a8cb7080a334a966ce631ca6103466852cb89e60502962c3e30b094aee11a92f0a56f030c03f52b3a60a4aea957c3e10b094a4e88e8518a51b0f142c24d0b81320744685528b8a3a4a32943c1990c7949fe28a8519204a06cc05552778416161a939c0f70321487e90f82aaa4e306ac0b7526f832249a60c680e102192fbe195816e97274af45c98bee97872f0c011525b9522462c551468b8d16482a824c28d2091493e1f084d2a46748cc5e58525172d48ce291852917553c2e24f85231e1537fe91982a29b8b176c24f85252155342e0b7818c9a0b34146ff8d0f056e3722682cd05055e0ae46854d059a0a0acc6e2524d87be1612923c15f0a2d48c617682a6a44b0bb417985c8a44741ec2e3521d85da0a8a509c0991425486e0f382a8a4230d5c1ae8a5e9a3f347c098812518952f6e0d8816e8e672f6c3998be6a3db0d7c4ce4a0587160e1450251d9870a0dd28e6c2f705550a462dd8290a1bf041c26950b381324c0a281c6b30e82140c1bb50038bf247b27c8d3370a313b6e26d90c69dab05bc0c54e178862119264fcc9f1c22101c70b4405880a32fa5e1c15f17863b3e28085189787145428b844102be3a92038c07125262f0a750c0ab1cdb15140ad85169acf0f1467d4d638b9a3e442c34cfb86460c940114ca38bf6439c1c98e6c990f0ca41958022978312242554bad9c1638e41b98d929747149424f8560972714d45ed4b61a2260d3a5adc5470a9e072e0ad81cb03152c5601180fd099d2c1e0c8818f039605ba579c07908d12b560808340956713bc27948ad9e5609f2455c8ab116214f445646cf807e1b3a556c5051f692a960ad85189527328c133826304a2321a29fc5fb0a7d29be039818c94b709246fd49c1853a172449d89c102c2145c1c18e9b14b6208a4e0c9c1053a17342e48491127601e421982d325ae44fc2c184af08d9296e49d85dd02c2145c1c1852f1d3644fc52bc5a11ded270614e85cd0b92124449d843f003625f41c1815901560c441688185077125f61d29002927701cc18c82d090f30e2c96f487587a62e2a435c4b50a3a17c2433cd671886102c6b1481d86a20d4c423480b86a22702401c563222920060fc81f712dd16fe2b185be8f8b3cac14245a58b4616944d3473388422e6a398c35513ad108e1ea84228e0f292c0fc8aba8be3200439f45ad8de233ea29fc6010c06) (q (ReplayFast.packedGroup 6 0x4ff62c88cf4a7f7032c02f53f9a332063a9fbc0bb00a516ae2d583f2a7eb0ec467253f38182129a9f8c40b0e57305c1e0ce9719dd0ac620584810e763e941fb82b119d614dc1e08cf08b571cac2d553ef82523cb28b9c06722e54fb6033806919c233ac24290a8a7d7177411083ed1fa21672120c24d0482092c6798cdd182e4fa47e88ceca7d309241748cd7069246e4758ceb104514dee205937aa7cf339c3f8c45f0fe11d8605e819b0ec14f96239865319d93ade9f28ce10cfa1a1c36185e30b6616ec67585131d6d4f9624981b5008242a4065915d19b51d8612682db0ec2019c032800b19c23364759822506fe0bdc1568687054e1b0c2d985e28ec30b6c01e87611e0e076c0f082ad19c20dec76653e399e246ce0d28cd6a02f14ec2534f398002002c80b47c380d211c47d846e58d7a335a1e0d19919b2067466b42b1801a0b7c0608473007e192437586ed0d86129c2f18525077e0ef41e0800d018211cc01f8c0f0ba6116c36f86e50e5a1ae42e182b11e711406280826323711b1613585068a03102416f80c108e61a5c349869b1ea61b1437690a107ee46cc3e184a707760efc29a85b3089233ac2808cf0a7c3338c16f823f0182102c3b293df8da618d4850800700a54f7630a8ce4a6e71854678508b80e60642829d053196e102c72150538806101c6644d4798e604ac6a34f61816e3d826a1cd4320a6238c07788d8a0a703ac07689d89a87214441380f1109134ee099812b1a8511468298d3b08a233b2829c455089633aa7c7c127023938ee1278056894b112c2524dc183ba3e3a649c4830eb5097612e8dc104ce31e212ec25b04ba324a586ca5913e607e45864d19896a414c2844cff8a46149c4664c9581ca059a615d08b231530a668c8c29185531f620584031975307683d83ea9833084c5e0418181e20602310ccff26e50ae611a8284829b16842068e3a8297052c0a68620856f0ae415b8c19055e307215bc2b3056e31f263dccdd0aea339a60dcf5307e50ae660d8c7b057232529edc12918dd4f66010801f06614f5e1078ad4a7ab168c2fe9116a7a7007c9e8c51926a2145288bd2b1222d4f3e2d19274a79b250c2918952a797074c0819098a7930f74218846aa78f0a748c993c585a64f0e063807ca783082c82f53bf841e0b3a9dec38f0a4e1cd29ddc59f1d3a171a9dcc3491f754ede2ab819b038d4ed617f85c8a75f4ebc54b53b386b622429d8c42f0b8d4ebe1ea8a8ca75b04c412d833910714eae529835912f148261af9208a20f175c22e91070b0126161af89849e2b3c542bc46c78d961b1a5c6c5d117194ea64a180ef12114e9e0e98146a74b03bc4614f0581823c129d1c28d06f14e8618b82d4a73f167c1a6939aa73b139474e539b85f61b729ccc0e300454e5e26791a58a32469428a5395a0e647929c9c5b3084211147205391842a161a9c7c3e309994e3624b848f0b8d1a5601c803b007e31120fec0b905b2077c01482af04ae0c1434a81fca71702e41329258860f4d4c12b8306a71314cc8ac4ec58bfa14c47625275a56249d29c3c39706e9436e25b90daa70b125c9b7538381c2145a9c0c34526ff0b9c114537da40e3c44011537b89023faa9bcc2f905554dde11a827e8c3b14cc73587030c3a185a9bac5f70a561cd29b9ccef1a4205d469145a7939e2e2c2d38c08a6a700a49a9537184ca015a9b7c2ff0bd14db6094813318954dae1259302a6d3037c08d536583de0a8a9afc2b305b20c129aec58304394d560f78ecca6a7095c02751e1872647823f8c4850fe1346e2058d1aa6a306cc0b34c29825e06e468c8c2899fb019c0328cfc9e0b0b7c78291b8a69b007c1f34fbb832e3eea9a5c19702523eee7dd8118a67f0abc783525985b20c2a6a6c3451a9948e6242846aa3eb07ac17a823ca38b0264795514784de017a81ed03d07e600340098760a19b120c23b855aa10b0c5416750759f9e09f2809c10506813f8e29890749eb33c4464344a588e21292788c3fd0b353ba625991f509893a7e2fa8f7f0bd649626b8c235069d356e0e78cc187560ee265cc31523252f062d7858696b710f428a4a6d83a60ee2402c3890e691fde0818edd16b51fd64e585d313610cee38f86f10e6a160419d84c6853f0a7c14b801481a706ac0698f428fbf06ac0b347c38182129210bc21706423b323e0c26b03ca08f23ddc3492025194e0678041036a194a3cdc2f501551e562e382a68efb06947f1477b819e2f0225cc5c514d9054e020935c800b00140a987c9100e0d543ec8535008a010c1a783930ece078e2d0859a800b054c00287c10fce028c04f854f0086010427984fb06be0d543d387d5069e4d7c1c981e3027a0ec414285a10ece145c9a641e389f613cc2fd88070146027c2a781030f2a145c293934d1981054e3fe800502a6048427d417d86a61f720a9c0050146027c2a7880700861e0c0a980e726aa1f340be87dd069e0e4c1938f77211a1f8c3b587f526be1acc081851726ae1e6c0a7880482fb180407380411ae205f43fa810309961e6c3f785271ab6423c2058403197105f66ad908c82a71e0c051809f0a9e201c0218041027a06e499f81d30f36149c2ae87131cd63ddc1c98d5b23890016051809f0a9e201c00280410286010c68f934b228e37ec6c08f171a81001600b8005021a043c020933a800b) (ReplayFast.packedGroup 6 0x17c025544f84c6338aa21c23f0132017a8a3c48119e9012e66b944f19e6164467a859319d2120460b9147009633c40da81af2885451e60b80a5047a07948a35443a886336a025cce909b633d40c98343023a196436a8c7b07f2012c00680111e760bac1d58ce4a89f099c60b43f58b2233cc2ca8ce901320fd402d8c17081a20f2a26c1b5035e335c12f8cda87eb33cc052823d19ae0fd426d8cf1036a06bc66d944d04bd0fd6052823d19ae33cc1a18193023a196475386d50c66513c60b840d00aa001c1fa544f814a08f4a26c6691ab5512e2c88cf2a6e704cc66d51258902120c23e8ce91f9333c49ce8cea98f7136c1fb463f847e31ec0d681b1036a336c66c8cf10c7e01940938765182d31ee11f8ce505d631ec1e0826f19b6338c09480bd068e0c2c34b8f411e5a336430a944c992718bc327902298f7305c0958ce518f6336c0d7937298f706e412f8cf304e20ee231fc1b1036a336467880650eca305c63d863f1926512a3b2c48304de338c16f80bd0eca449231fc1b519e2120c0d88cd900ca429c0c980a7014a305c05b8c7b1db618fc6744c7b85be31ec7e4544586860264052823d23ea07946708cdd00ce0b94a248c93288a305aa24c34719c9510e11f8c17228e1b3e12f8cf3182e02dc0f294490b2633a42c88cf5090240a467385832629097e60b826719ca0d1c12f8cf5182e02dc0c986cf19ba00a479b804f19b218bc0d9864f19e2510c7c746cf84be33d460b80b719ca1654674840d0d9e015c678862f0366193c3b48cd8a89b06cc6785035982e099467282dd016e512466e8029060e0ab41578ce103d616541528ce90b8a40d4675425f982e02dc12f8cd903664dcc67246cf816e064c04c80a5081a136c23f86cf05ba0b8c6718ce104d2444e162831c84bf339463d825f19d21204889544b83ca337212fcce518f6305c889847d19d6512c66e802904be0d1c79b544b8792027c643944983723bec1dc511381be01940c983471e7531ee0538099013e168460b808705ca0bac16f8ce119ca338c88981b1036a336c66b90a719e2049c1d68cdd0052097c027862f0c9e1d0c8c184d719d204f47fb8ce70b1231ec209888e875b3bec1d690b88c7f0194863863f09ae00aca23cff719cd405e174825308de124c243848d19e233b467584150176405c3e14c93835a06d466d8c9319e15116117805ea4fb07ac67081e519ba00642ca825924fa33a2a21c4db28831654674543f85ca096467a5401810e50fc6718efb28023372a1fc40d077e024c1f986d50c6e021c9b893b78256335a8c3c093010e0b5c06a8faf0e8a12146748ceb077e19a460b8cd702563efa8a3c25b19b9129e2398029082a4fdc31b86ed0c5e1b2c05d84a71d523e94675848f0a6a33c27e5c0bb02664eda7e4ccf304e2338a607c26f04e6338c2808cf28adf0774113856f0d051cde6718669819a451a2acc03f0782336c0cb812908e602fca1e8cdf068e0fb42b786d10cd2195c7a086c10d5e19c4a06836b06ca071c0e18ce1066a155c2ac81eb05ea1cdc032809505ba0bac6718cf504de3e047e58591226e33cc6758409077e0fca39bc17f0cca39ac358920107420bac8ac46698782336c0cb803f023a046426d8009214e33c404a81b305ba0bac6718cf5019a3f222b7c3c119b602fc2398129032e303c75386730d5a047408c8f2d038e070c1b284db09ba136406c8011214e15640b8838d19e2461c0bf8ceb0cd20c2439b8cf30ade10242d5543d868e077412182e704461a0c7b38ea71eaa002408c543b84de0ee2a1cc34719ad50de26b854ea86b185467a543387620d3aa18d00f19c550be2078b5e9fe73fcc08e4def834600ec1a5800b1eaa3d7c007cf67001e08aa005c009001637baa16d3e919bd44d603381e1226a08fc125805f182d50ae16b82ef05e2337c67281e10696449e1158655224d50a667a809b08ee120c676940b9d2633c212cc0670b2a33a401f859119e602b404e80990136502c60b80cf019650546768cdb19c611cc16c82af04b24574783540b8b2a33a42c88cf3015a00a4206825f00a618d4a05869919c63e7e16c8f9ea8170354676940b284f11cc23b8ce90b2a33d2a05c0d519da027404c8029284e33a475484d719ae136ca05542781a2336c033859519ea0b943ad8cd6a84b077c17082450449508e0938cd6a8430b641578306a83b1b2ca0e541f99ae04ac08e541d8b2a33a42c883f7081a33caa0dc68519bd50662d982aaa82f003c11254158082033405553ef86864fbc66b541386de05c40b3541183320b7438d4fbf881a099c1f98fbf00ad503e0cc806705c6025479086bf02e23f5c1d08cd906de059aa06c06705c63d52a05c54f19e13ede16d82e119c63edc6704c1ba7ca0bfc67a46c5a30e3362184c03f08e201a405f8c1b0806339c8078ce327fa457438d869306160c241248255055a337c66e85830d89306e05f803f08e201a48078ce327fa306ca04d15d1ea9501e24b85e8983711c41df8c1a9d7701a42048cf3201e338c9fe93f119b602fc239803f03361c6c75d53fd85b60b7c9fe8cde9d774fc466d8557033601a42048cf3201e338c05f84730cda50140308ebb047e09cc66e8cdf03ba44d2a02c121038d500e26d8cd685630ac4253540184be00a481a527d9d3649f29f2c47f27ca33c29ffc00f0445))))) (q (q (q (ReplayFast.packedGroup 6 0x42fe66b90bf19be0bbc11786dca17f42fc35d81db0032012c174943500ce01a46708ceb05da079c2468cdd282a02ac60b80d1048a336c11281271e5218bc7cb543585d200ec23b86bb03b63d547b38349045542fe00c81a5032e068c6788cdb19ca124c85f512785d2136c893542f8076335aa08c477090233b43a28ce8a77308fc025827119e64ee418d8faea6ff068c01d86bb0c5e1b2c00480110e360b9c16e8cdf19c619a49bf8c16a77312542538ce8a41b068c01d86bb024e4cfc367862f1ec61b2c327811900120044906537f8b2a1cec67446cf8d76014420584150d9d4cfe0d1803b0d7600040038003023219647a086d5241b1cec674859519ea11dc1758f54a38b00f435d824f068a3ee47b3940d2387068c66b4aad85da2ab28d7c4950096409e17994149ee30bcc7b84fb184f609bc2ce4f1f890200fc17280671e3e069c1cdc39b19c93c7e24082e500ce00fc35d86490daa102c63d8cd687371aec1d88cdb03363c7c7e5429385de09c418e82ad0bba0fb42478ceb1f4a1b3479e8fb119c20b942dd862905260e6c9cf8ce49f63123c6758fa50daa18dc20586bb058a33740148fb0852333840ed82e505213ec612d80529c7f095466e477b80ce4cfa321c0cf1d2518fe17d83b888a318fc1e283c908a233cc3bd864319c60f24675806919da11c49fe83c119b602f48ae859319be00f438d82491eb9114631f83c9078a339c71f8ced08ce1144a174e3f8c7e0f141e4877b88d61dea31fc4930802091e2728cee8357012c16b82df282a338a045c34b235e4dfa02ec247049a33747488ce28097064c0258cdf24fa33b435d863f0356305c1e08cdb011633c40da81b319ae339466c90a705ce0d2c032805d1e7612747dd405d8356305c04c805c811706ac60b809900ba335c93e8ced08ea06ac60b8e3f0362022c6724e3f8096337c0d58c171c7e0b6c6718e9119ba077466c83491fda090c32b8f0f044d38fe66c8065214e49f467684750d76012c66f819306923cea0d5c63f24fa33b435d81ab19d2012c66f80a7082210546778ce719e63fdc3ff858f09ae33c467a8cd728224edc1748def218e33940d88cd88c7f49f4676863f08e233ac23a8cf1035633a49ce8cee8c7f49f467686bb204e336c31f8ce519ae04a40da8cf10aae06c4853804b2772337a31fc63f182e335c045c04b19be49f467686bb0116064c173834b28861d7a045d27d19da1aec0d58ce90096337c053806900ca022c6758cd9079206c466b8ce51bde135c200463fa04e336c93e8ced0d76012c66f863f00ca00040048cd90362335c67281272386407a31fd27d19da1aec0258cdf032638fc67982531f620b9c67281b10c7e335c66c80570c5e193c7f64e3f835633a471f927d19da1aec0d58ce90096337c01e8193014e4edc1748f551ec64c140288ce700060f1420084d71e7e335a813d27d19da1aec0258cdf03260f040d68c1719ae483467246bb817602fc35d41ab8356335a2b7c24f1fd506ae93e8ced08e6012c66f81930356336c05f856f09b633c40da81b319ca336485382e70696019479d8121024e471460b456fa4fa33b40d58cdb017e11cca1a8ce5036233642b78129218d15be0258cdf05b6338c93e8ced0356336c23980bf204e305c0258cdf1d22337412183490add50d693e8ced0356336c23980bf0096337c1738dee835749f467684730096337c1e081ab035e06b460b8cd919e2339405d84db0ea9504623f8ce9090638fe2c78cf4955b0b14803463f835a4dca12fc1ef0555012e025825f19b60f04a28425f809604a466b404b84be2ab4327804b19c609c41378cf3182e18fca26945319ca33c431986731c7e336c7e58ced24fb029c04c84ae9c7f50e4a1a404b80961cae05e80b90d771cac66d463f955a193c12f8e3f2889012e556864f00961a5c7b19453182e1aec31f8ce88d770f041818e3f077118fe31f825e8097012c35d8ce91f7f1654a2a8cf48d77504460b94531ec600e4556864f04be064c71f8ce505ba1aec1368cf3289a33c423f8f55001a3efa35dcc17155a1aec0c98cdd287249f2a08caad0c9e097c02580a5078209ac66d8cdd28aa33d4a2b8ce103d61654674803f1c7e33947e682ad054a1714675806908f2504271fc193036206d466b90a71c7e33c2556c62f0d26514c5568c16a8af0b641578f98955b012c12f827304de338c1e08cdb017a515467a80a5045e16546748757061a496467282ad19c206c40da82a5226e335c66c8cf10b6633ac26d8aaca8ab0b7c185545384be514c679827104da338c66e80b926a5514e12f804b28aa338c1348cdd0052514c02a545584be02e49b89453881a5116674863f8b2a33d431f8cd6a86b06ac66b8f2d19b149f605c82dd060e0e8415682af19c20dbc70246cf99e60fd62c98ce8875b04ac60b425f8132017c66b8c17075a335c12f8cee875b04ac66d81ad19ca06bc678804b03da0fd4a1a425f982e012c05b8127075a33d41fa81e519ba00a4027862f0c9e1b3c12f944a8d9f064c0d8927d214e046a1d6cc17024e02dc0258193224a5114a298001000600a479d8cdd05be0b943678ce3075a3382a29c1270096511405b819328a6013c00489b6a8a74edc01c804b032602dca228f371e06336417581b119c9012e11f80990096048402d9451a76e305a025c23f0132) (ReplayFast.packedGroup 6 0x25466f83490027047c674848119ae067412c80650076192436a86471e1e025466f80d91e761d7c11582410026077467183f319ba01348c140bd823e33a466b80d9002e012c05686bb015633b4244848519e2048c6754095803a129c17d8095065608f204ac09519c6129c17d877d19ae0674032811f19d200ec12c855119ea165c05e848104da305c38d8cdd0c5e04ac9a945518c4a33b425382fb0efa335c0ce811f19d2036400b804b0b22122c9738cf30156336c75d80cf0c5e305c32781270aa1189611f809519c6129c17d877d19ae0674032811f19d200ec12c84731f35025625382fb0efa335c0ce8065023e33a412c801d1db633b404a8f811df618941378cdd19ea4ee460b409580ca335c0ce8259094e0bec3be803b023e33a476d8ced08e6025475393ef22513b6e25382fb0efa019408f8ce919ae096400b804b01aa40047b880ab19e2165c2378edb201e0ec4614477d823e33a466b80d9002e007402580ad0d761cac8c380ab19da338c2cb8489090a09c47c08cf119d60d0c09144a7803a129c679877d0e56338c138832b1f011df666b8ce5094e33cc2c88cf52872047c6748481033a096403280d91ebe135c26d8cf10cb2338432d836f1f62476a32dccd700ca067412c803b2055196666b8065033a096401d865a894f339408f8ce919ae005c02585a10b2e0bf48c384a708de11cc0558ced215e3aec06a80cf19b618bc6718c170c9e1da409383432069129e08f85a10b2e0bf48c38cd7033a0194674803b04b2036404a8ea728721df467884970cb1047e08f84a728723392253d42919be129c119811f0686007c00b804b25ae0eba253c11f19ae129c1d6477b85e20bdc6718ce10e56092c8b944a7894e305c863811f0686335c01d801d0b263e048fa823d19e6338c67082fb0e56099467281a321961a6492c44a7823e335ca248cd70782336c0cb90c7023e0d0c01d82590096438411f9303094e33b435d942919be1654135826f19ea3374671877b1e0a338403294379eea3362a14ccd70692047a981c09b05e208cc17b8ce319be33843959134a1c3047c1a18cd7003a017c04d823d0759431e08f8cd72892431c60b846f002e012c87080ab05fe50a2870c0cf08a233b423a8cf0a18f335c870812b218d4386237811f0686007402590e101364c0c679826504a6338c9f4cfaf19bd4c0e2c9911b849e337a870c23f009608f466f8253049633cc671858f282233d2863c089012211bc66b825901b2007c20084d702363a9c9818cdf1fe7165467a912519dd0eb61a48cde823f047c2498cf119ae11bc0d2848719da1aec06c8259091a33ac0348f3b0242027479583ac823f335c12c801f0096100426b911b19da047c60b83c1094e033c66d805f1e56065c11f823302423fcc66f411fa1c2338c00f840109ae335c06c8cef09ca33c40d2811f1d4e04ac3958cd704b24dac66f859501ca33d466c8483218d438688d8ced002e012c87080d50e8a3dc4a14511b803e100488d8247848e33c288dc6bb003e100426b8cd704b203640d2847527d23d7a79cc2531e721d7a870ccd701b2007ca1b82ef05e20bb466f8ce519c2100426b90e10caa446aa1bccd704b2036400b804b0156505405680d1182e336c09381971e764fa6032901981ca3362331c6630d8240628b7c72b22de33749f493eb19d950661278c16a2530ec466d43f788de036400e8495092e12446748cf119d6141489483bf07ed4d2e025824d04a6338ca0a8c16a30f005c02580ad0d7602ac2458ceca3073a4460b4fb1a71a31ee025854e8cb7191c3608fd68c4b120411f8c0f182e102c31243f788520dbca0c40bd99ea120401f83ed047e01941e08fb119b6338c0ca80bd0c8e0c5e34c945484b3335c16b80170096096432d8cf5003a4d2c19585e501561644679823d062e33a404780d907ee1f0460b812b0aa3012c8c1855102351f061e080cf00b2336c67681290812224232cc04b0efa047c2a8d43719e10fde16b80170096096432d8cf5003a4d2c19585e501561644679823d047e0c5c6748093010e007c32c8ea70daa18cc75d840907e631ec1fb8007077e0ef467884d700a633ac6738551182e144c83083e70f82161a75dcced215e03540678cdb19c6305c093840d26e1196e12c85dd0b8e0b7c67182e519c20c5c12c934b05ae0074195823d04e244da18bd34b0b2a33d416b801700960c5c675848d01564d2c00e82df19c60cac18d823c894f005c0678fc2862f107c12c934b0b2a171a12cd34b05ae036400b801d0096096467a82eb05ca0b7c6728ce119c6476c765837f06de0b1466c8cdd1d7608f411f8271062e09bc67980ab182e461c0148ced082a129c9fb8ce90c5e124c246865b19e244a46754ebba696096467a82e519c2476c17583a319c90b8e2058ebb182d096600f801725ae09642488ceb092e33c424a8ce905ae036400e804b055633841718ce5075e510e1a1812319ad09669a582d7003e005c00e804b015650d41558ce105b2338c12c8cdd190e3bea9a5d43519be0b6c671804b05ae4d2c1738ce5002e02ac1708ce1003a0c64766534b802e337c7db8ced05b6338c1738ce505d233d404382d701b2012c24b8cf1286a0ebc1d8834319b6155c9a58cd6a86b005c00f92d69f6f0ba467a804b09163eda80bc2e904a6089434386ed202d)) (q (ReplayFast.packedGroup 6 0x12c0058ce3012a5054237826f19be08fc1e08cdb0082088c67a811f235e125c6768ce919e210240cd903c844700ec025800b19c60254a0a846f04de337c01e827519ba08fc1e08cdb22663d9ca0485dd00d233ac246859c812b002c671826f19be08fc1e08cdb05ae0bcc17882ed19ea3394670819922e611dc241865919d9002e11f804100961cac0058ced019e025424380ab05ae088c67a824104d6337c01e865b08a2515467886970d32120c7b3903b0c8d0906020800b19da033c0258095090e02ac181823f07823374120863f19bd090601d8cf305ae1cac1e08cdb03ba08947598f67055e1a5c670875705ee3392111c3c119b601040058ced019e012c04a848701560bfc672819905fa337c17c8ce103c20b5c11f80131e5604841a28f9504461d8c66c868302e21afc0e3c3f702cd02566748cd706060f041dc83c119b6065c0058ced019e1cac181823f0076010402593ed012a337c13f8fb706924fac60d875e812b012c02080cf27da08fc1e08cdb05f6194c0558cf109161d9467a400b847e0f0466d800b19be335c0cb8129038e025467441c78e560f0466d8241038e19d434c8fbe84830f0466d855708a233c204ac00b19be0f0466d8cd70252065c1358cdd0e5608fc01d8cf3008214042ac8cf519ca02542ab8cf10f823a6a04ac40908e6071c33b93f28017002c66b408d8e560c2a005c2db0e5608fc01d8cf30782336c0cb800b19d211cc204903c80170f0466d819705b600f4395823f001633bc7cd847108ea3f22005c06919d6019466c806719c202341e08cdb032e0b6c3958e9d09ae002c6f783431eea339201dccd70d8a33b435d803b047e09ec139827919c6337c66e93fd06923c6c8df403b807633d404a858f19d102561e08cdb19ae04a466b83c119b61b14676809509b633c426b803b19ea0c24675849118f502561e08cdb19ae1b1467686bb1f0e338c9fe8473032e459404a9171230902567c38ce327fa335c3628ced08e60f0466d81970d76459404a403b9f0e338c01d8ce90d8a33b43128cdf0482154201dc6c519da11dc7c38ce327fa1aec1e08cdb19ae065c01d812908a233c42ab86630cea19b434c871b2372019c004824919c23eec66f834323e91b16a1885a107e233d466b83c119b6033c094864319e2120c7e88cdd032e00ec020804b0e564ff4743827319be0d248df943d1ece33949f68f548cc71cac0e3465b8782336c0cd86598c8633c2328c491204d18961e08cdb061233ac1f686251ea619a467186510c82339a328c041002644740f28e3f0aa1190623984031fb1189631283c119b60c2467587370ce20f0466d8cd7032e0484239803f0d76004c16f94051eaa070c2ab806502e21b146784625981e01822a8cce9285a0f0466d82df08e600fc35d8c0f23721a6466b81970f56191a23cc415007201a416f846f240642d41e28ea4885304cc05b83430072004c025842919c60bbca07941108f212ae67a8ced08e65102253c267289511e606a804b08de3eba214c30323c10fde1b7903087e30b8c6718cf309364bd485780cf19b6305c2c88cdf19ae0d2439e43738dca305a171c48b04b3035425741578e56338c05b83b719b5015660b872b19c61aec67680ad01520bcc17782ed19ea337c67082530cfa1a1c36a805519d2055c1df83bd19d6339c045c45f0955015660b8cd70e56338c1778cdf04a60bb4670867d1e5218bc3418ea705e2339435d8ced010a04ac045902309ae000c02a84132346339a115c16f19b1055e20690a08247012c02186350d3202ac7d782fd19c633d4395826528a9047e06a8f708113305c04480910126048c025811f05e63f02091c0432835047e66d8c1719c608ac66f812319ca0b8c1a18cdb182e047c048846f0096153c2a6825909ae13fc8538cd91f1e194432b865d0d821a640ab8fd706de33849b282ad04c23f32171cc17023e049c81a944a8247336c60b822b19be048c12cd19919d611e4a2041238096047c8538cd902460dbc1a683ae8457022404880930d09048e048846f0a9e46f426b84ff23221d0a08fc2fd05fe337c8bc8ce481b304ac02b40bd892e4292009c0132031025600683f8809b4fd466d4013809a004c67a809519be335c0ce825900960bcc8c380bd282a1a1460b40bd802633d466b819d00ca047c674803b04b211bc2488497091619246758cf119da1b541df84db05c60fc2026ccd7012a337c1a48ce3009a025466f811f19d2335c00b804b017a339406c846f08e64f9405590af182e1cf466d40d999c61cac0098cf519ae0674032811f19d2096406c804b1ebe135c26d8cf1092e153a05ec04d0e56004c67a809519be335c0ce8065023e33a401d8259002e007402580bd0c821d5432c865b0cba1b6c26b84db19c20dbc67883f7055602ac2d985c519d60efc21484ff216502f608f8ce919ae005c025846f08e602ac67680cf215e305c8bc8cda809b1cac0098cf5012a337c66b819d023e33a406c804b05fe0be46728ce106960dcc331865902ae11fc27f8f6f19e1004e04a8cdf19ae0674032811f19d20964240804d017a338c395916f0026305c1a5877b19c902f602680a9023e33a404a8cdf19ae067406c804b05da0bc46708ce503c250ac1b9834b224e135c3a78cf10cfe19748c48156809b025466f8cd7009a0d2405e404d99ae) (ReplayFast.packedGroup 6 0x69c66e82cd055e25aa0d3c72b0016305c01c85830436086419082ad132a0e5478341578016098460b4095808600340058c17009602546768f4319d6069c674826102ad069e04a8ced0086012c7e14157812a33b4a05809519da00340058c1702ae10341f88cf523660b7c395800b182e00e481c869328a9055e04a8ced00860034395800b182e012c055848b19ea0c5c9ef40958086012c04a80ab0016305c6798415001a0994009815719d21654249848d19ea33c467589a7045e46cc23c41578016305c00682650e56140467a84910bca33ac7d286d30d324e2c1868ce1055a3b2a04ac00d0606002c60b859319d2164467a93e105be013413080538e56002c60b8055000e00ac014873b19ce3374369858303ca1a647de8218809b11cc0058c1708161cac31786370d961bb4158400d99c60034679804d00a6164c66f40538016305c127805319da338c02680450016305c025809519ba055c67081a701560bcc1788cf519ca11dc8e241a785c2019c0298ced19c601340058c17007211bc24991c5073633c20abc157023e338a04ac05319da338c02680450016305c025809482af014c6768ce3009a01140068cf30016305c025823f04ee09c466e8cdf012b02543178f29284a44cc6708cf5092a3eca04ac00b182e1aec9db8f9680a7338c744804d80a612bc0298ce9009633b404a8ceb02ae33847d98faf19be335c0058c171f4a1b5431b840b0d76013431482e719ca0ec48a28e3a809b065c0d1804c82af02546758ce919da014c02593e90016305c7d286d31e1e093c33e409599da014c0258faf19be33a404a8cf502ae12e4670415788e6002c60b840b0d760b842b7411f85da444a04ac00b182e0ba4127800b182e1aec9bd408780165062029c00d19d2014c0548087063a002c60b83b719b60ecc12d824f19ca337466f82c51df610a4670408799d2002c60b808719da1aec2058095092233ac7d286d50c6e015c1db9372812b33a40058c17010e33b4006805319ea0254675848f19e23c7c670811f058a33740148055076e18cc66d86731f95047e054831c812b11bc674800b182e021c676840b0d7634cc30f8cf52262337c0068cf3083e0a4c24c4087801a014c23780a9014633cc0058c1700960fc47e0848519ea0c746788ceb010e00ac0148ce719ba02362c185b0810f0ab40468cdf010e33745568ce10b761ce2043d133231e021a046c3bf0016305ca0183f90d9a1b4479e8ea7011a0d0c8d9941e811b3e048fa8290810f0ab40ee820100bb15a42d840538152028c679800b182e012c11f827704e2337466f802900a633d489986871e521b54317805519da3f04242822280ab102c9fb40538016305c01483f1092e33b467894031d510036006803b808a010c0f1400d8016305c133800d19ea16840058c170096014c66f859d05d200ec7d980ab19c2015417880670cfa33947b3805d19ae33bc0d1834b224a3ce202ec00b182e104c6738cef0ffe44948618cf080a7003467a85a100963ebc2cb82ef0026012c3a283fb19da3a9411c90be80770ba40058c17009602a4237803b007e33a43a28493091a33b46788ceb082a1f0c80b81a1034e078466c8ce519c20dfc85c81dd19b900fe2068fea8077002c0ab8c16801b012c17980ab0096047c676800b182e1244675849519d23e9436a86371ea601a424b8cf108de105435d800d19be00ec25380528077002c60b800300523374a218efa801b002c60b82532186015c67294232251002e043803b19e60334671826319ae023466f80cf19da033467180ad00ba33a4005803b19e60f0466d800d05b20b746708ce5069a47d2006c197081211cc01f8f5d0d961c6c00683f2811b0174674803b19e6033c676840908e6033467180ad013a026c1e08cdb26960b6c8ae903c80bb00ec679805d19ea46bc6718087019e33b439580410026165466f82db049a023434b869b1ece1bb411281db00460f141e48ce719d6103c252408d80ba33d48d78ce3007633cc2ca8cdf049a0b6c046405d80ba33b40058e8680bb0174674803b19e6140404a8ce280bb017404e808680bb00ec67981ab289e06ac01d8cf3009603347d7805d19bd06ae02581ab19be090467180cd1f5d09060d58cdf0782336c1848cf1048233940cc864319da11dc00582748483002c1e08cdb05f6194c676915d285e11dc120430980160f0466d80410096120c0cd861519ca0bec05580cf04eb50bc67682418f563c120d5c1ab19e24f74241803b19e60f0466d804b0ec2338c1789414835706ac1e08cdb048202440cc819519ca3adc66c424183560254671872b011a00f402080130d2e1a4c7b39039044a33ac0ed83c900450256066808780be002e0058ce3019a025435d8ced1d1208fc0058ce304ea33741378cdf0096010404a86bb19da047c67a91330d061afc0428087019a0f0400982411f66505467082f119ca0d1434083a119b20dbc0c88166848333a411f800b19c609d466e826f19be012c02080950d7633b408f8cf522661a1c36a84850912088e6758cf10e8e335a04ac00b19c609d466e826f19be077411f803b19e60f0466d804100960254a0a846f0446023c7db82e905ce0b846768cf519ca33848d78651092e33a46758cf108120efc2ab83f30da21b4c3878f0f044e0d0ca0185410a0a50da111c03b19e6))) (q (q (ReplayFast.packedGroup 6 0x1c06b803f19d6336c0258ce919ae305c0448cdf009a18bc3278f291d3a135ca0b8742807f335c005847d08f600fa026ccdb0112337c66b800b182e049c043800701ae338c006804b19d202b4027804d0006339c8d184d726d63a9c3a14089801a012c7f98ce8801f003c0064087801a024466b8007015a002c60b80d519da014ea13941a8097335c003800b08e6120423f8ced215e00fe67a808919e1003e0058c17001e338c1328cf30b2616448a38ce8801f001c04d804b01aa5044255400d801a00fc66f800f00a30d3411f800701361b72007ccd70016305c0958cd7010e044c006803f19be0d34003808700a618d434c8cd7033a3364006803f19be01440078ce3015a002c60b801301163384a108cdd1dfa09b49c58cf2811707548604087801a00fc66f8051001e338c66b8007015a002c60b80391e06000c01580291e76339c66e834301150146003801300ce01946708cd903d6430484f83b5211500fe0058c1719ae04ac0438007015a00fc6718631010e001c056800b182e013c029800100a1014e0038cd7032e336c85781a519e202b40058c17260a015c67393f119d21ffc6774051810e001c056800b182e00e47aa8f031ece44e201fccd7000e02b40058c1701a2336c0cb8684801f335c00380d119b6065c06a8ced015a02740058c1700721c6c781862f000600ac02b8f3f19ce102c26b8ff719d1003666b8007015a002c60b803919ca068c01f8ce301a2336c093800d19be0d2c7d68253201633cc0078cdc801b335c0058c17000e00fc67180d119b6049c0068ce5015a3bec66e802900a21d6c0278009192501460058c171df63374014800719ae034466d812701aa33b40d180ad007208fc8fa8ce1281a3d8c367403f801a002c60b803f04ae092c0288cdd03ca337a01fc007015a335c67281a3007e014c66f834b0ebd014e0068cd719ca068c0058c170072001c056803f0e3618bc0268ce700a600a466e808b83ca001c04d80970016305c009823d004644741e28ceb04da33a43ae8cf280a7335c67281a30016305c01c8007015a00fc7a5404d8016305c015804c807f00346728cd7000e025c0058c170026019c034800100123384675803f19ba079c88e8ce700a20134317864f0256408a028c0070136002c60b823f049608f466f404d800e02b40058c1700a6013c8579372807f33940058c1719ae04ac0058c170012335c0d18007015a0d1c028400d99ca003466f803f009a339c009806719c207ac0348ceb223e001a028c1191e324d4a026c03f001200041a18cd70346001c056800b182e013467180d501a233b466d8411024e26dc028404d807e019466c80090686335c0d180070016305c009804b009a42bc66d812702323e2c32b81710d82071a026c34319ae002c60b804d0c9e04ac08c404d8016305c317826100a500fe1a18cd70346001c056800b182e00e438d8f550cda3d0401f8cd70346001c056800b182e00e4009804b19da42bc06a8cdb19c61da48168cd928263d8201fccd70346002c60b8343007e3d24671403f800e002c60b8cd7068603449068cda801f00fc7aa800f1e7500fe00380d519da335c056800b182e019c0048ce1023246a47538ce70c664c12006c221069d001e0038ce9012a003424993e2801b001c674800b182e013466f809519ae068c672804b008a42a4670800d0c5e3ca43dd400d811600fc676800719d2002c60b800d009a337c1258053288d022e0038ce9012a335c0d2824680a700ac20893f6807f00fc0038ce9008a00340268cdf05b6002c60b824b0e56012c243805301560be4670917300a6001c6748045090e012c05582ff0115044e0cb8cda80a7014c6758cf5000e33a4243804b008a044c04590a919c216ec0268cdf03c200fc00682db0016305c12580130cfa19fc79e86db052a0dbc2568449084e13fc0a8822a822700340268cdf05b61cac0298ceb0016305c01c8cf520721a4c12594548117470c672405380a633940038ce91d3a00fc006872b009a337c16d84d71bde335a029c00719d2121c01f8045001a013466f872b009642a4670913519de4e749f14007800e00fe0488094800f335c003804d0759001e04a805319da002c60b800d0e56013466f82db049600fc1f88cf51fd6101c673800702263d4467584850115044e0898cd6800f013466f805319da002c60b800d04960b6c1148f290c5e1a1c36a80950e56013c003915d07f2336c26b8cd7034a33c424490a4812b00340268cdf00160dca029c00d009a337c16d800b182e092c395840b08e63faa026c00d0016305c04a82d705fa33d40918ced00a633a4130804c80a7164c04a800d024633b40058c1719e6099420a8233134d01362808cf30606002c60b93e1009a014a091c09505ea338417e8cf5001a1cac0058c1702ae33cc132812319ba1a247cf85b30b761a5c6758f630fe240bc6734123801a02540ab8cf30016305c1328043002607940918233223a339c20989a682470794006800b182e099404a82f519c20bf467a80a90086004c67585bb024640bc6738023078a33a42e7840d046626920abc3f5012a0bf467a848105ea0bec67282d701520034395800b182e08cc11d8237034e33ac0458ce700560ef420381572065069e67a848119c2019c181800b182e107c2dd85cf02ae26244d2840719ce) (ReplayFast.packedGroup 6 0x1c3e022870f19f648ea387c3ed008a1bd637a85bc8be314545ef851b0e1e2e4c7648be325ae321c67d85f50ba22d1c581853f15420e142f845bd896e14c426f86fd0e0a1d0473385b90b7a3832387c73316e62e6c5c992fe8d9b12dc96a86cc8ddb13c42008e9d09261bb428a8b788ddb13c42008e9d09261bb428a8bec8ddb13c402286e50dda3a7420084930a2a4bbc2e38bf91d3a1004249851501524bbc74280450e1e3b2426983cd17ea2f649ea8bf08e1f14541528e591cc22fd42dd8e070deb4b5c15546ed89e2100474e84930a2a088a372c0fb00451b6e2d191168a73175c29c46d58c0249ea369c51d1a311b462048c7c8d9f10c49e940b381664d7a366c51f21b519fe1c5867e8d9713c427544b9892212e2362c24321911afe021879a8d770624062469b80c633f234cc0411dcd1a4e2fb8f0a8d0f17dc87a46858be643aa340c5f91d0119fe2ec91c88cef148c37a467586aa2072339c51d174d198e1e284d28cb72db429a8b748cb33a748d184688c9b171c2e684951fd10376388864d01b919560ce93688ca70b2c9874651839e0ee2323cf411ece4ffc80f4643878e118c1f3463f86fe026404d8bdb1bfe0384845463785f2171482341aba0a606ac71e46358a4a0f549ca463187e21c5438b871f0e9a48a488a45098ab627842844629a4be1452312c535211d187e29a85f1872e3d6a2dac5d91efd05de7c681771fc507860d781e08adf148c8ba45598b36165c17e94068aa317dc828450b8a42053c2f8428f896a4364147850a8a830f3450f45398a524a22126c5f70499144e12383e6835706ac726450181e24caa255c3270652059c94944a78af6439423e44a588620f7c235449da0463c9c802449984860d248918655235912260cd81990ecd120e93f843b1d4112061c7806d0a5a39cc161447f8bea17dc5b342f189960bc223ec385067911ee29392d888f3149c47144719de6321a228c1f90d3e0cf2226c5eb21da1722214c8c117ce13c45e944278b6a4cf21fbc28d24010a4e72e82511be9097612e8292877f0bfc0da818d077e0ebc0b091bc87eb416c5b483d117290efe24b83bf01150fce2948f5a877f0efc1f9834d1eb10fce2d0818d032203841d18bdb0a260efc073814907261774297858f063e0ca427583c100460f2c1e68ef715762d645ea8c0326ae148c83443f18a4a4ad21e0c4cb148d0efe1c985dd227e168477c8822875b049c0cb8f648737127429c8ec2809f014c2c5910903ce0b2402743759dc20dce3b586b306ed0c5e1c7838914190c360228d66861717dc83f4309996a113465942ed99ee3592170c2e105da26ba178d23507d10bb64d582e1079e268a170d1b11355015602a84731cad0b36a1d834e8563075c777423184620ea41a7416981c205a2062c0c500f90abe2cf859b0bba295a152d30117410a562e682d3092244b212ec25104b90a4e12e824f04863212148c0910b464ac213ac02105460aa417c919684cb0f548c6426387fa165a126c52b0499094e2958926849b03b48284247803e0422120c48f217908de4de835d154108ae1158d1d02623122115c125025630c2112cba10bae2fc2111d32917d908861a78043190d08661938bee840308046a4812b18e908060998129189907ae1af886c83c33ab42a741dd8bf241220e3ce5f1c62185472d41aba0a6104465f41a781aa3a4a0d2d36d1a8d05e62fd84d3079a445a0abc5d1071a07e49d1828d239205e419e415189e2133a091c38f0bb649aa08cc38f0bb601b4296926c822717742e440d9851a0e5c1c3837481a30f3497040bd81ee426204ac4fb099d024e1c38a6a8123168c2c0408b836a153a044c29d0b99021e88483dd00af008c1508053886a1732028d2a9100d013e03d809b01923b1c152404da79a14ac2938bca8097438c011403fa6864cb45e5402b88ca11ac009c0c900f5003e2fb886a801b08445e0400b88c601fa003c013068600ac66f800d000e002c77d8cdd287e338418d91f48017004c1a1802b19be335c0058c17007e336c093800d0126001c0568ce301ae0b7c16c800f19ea338467483f1280216846759029226e4f9a009c02b19be335c0058c17007e336c093800d000e02b4009804b19c6035c16f82d905ba003c67a8ce119ca33a41f881eb081a4dc4026862f1f423362025c02b19be0034003804f19ca012c670943f19ba0d3477d404b809e33940158cdf0096335c0058c17007e336c0938007015a004c0f5804d19b23cdc0148cdd04d20b1410b404f800e0354676802b19be012c66b800b182e00fc66d8127001a024c04780ad05d64cfc67a804f0c5e4dfc8ad404da182422c84f402b807e003400982e705c23394670802b19b20644860402b99ae0d2400682e119c2001c04b8fb719da0b6c671804b0016305c01f8cdb024e02b47f68f371d4e00ac014863319ce337402b91a9082a33ca025c00b182e446c006800b182e014467282eb094e33d201fc00d000e034467182db05ba337c6728051001a001c0688ce305be33d416d8cdf0126335c0058c17001e33a401f862f283a135c26d80bd19e100fe00390af0016305c0688ce3001e33a42058cd7015a0362007c00d05be33d416d859519bd003666b8007015a002c60b800d0122003c01f8053215d003e0438ce30016305c125800f19bd00fe006800b010e)) (q (ReplayFast.packedGroup 6 0x2b4457089ef1222127c1e891048f9f47441a0877b21c61eb404881f1064226444ca8f7f13260e1c1c487cf11c20f444754995929a182497484d293273dfc1c383890f9e0a4447549918f4228724c7c98f064a0c8c08283410046493c10f46318c6233349a78e50931f0c9419181050046198c082831f06821dec10a896b8b62249e2cd8a1b0b2d1f8e08284ce8fc309b42cf47cf870e0e2446f47a18b8e173417c93648da30bdc12f4091820a024426946319e9a1b4466144e7965a127c59b409186422d641908105063e02443bd84e7131e0d6455e44e7924e0c84082834106460c7c19280910ef61e848718215061a0f340f887cf157e2b1c2eb85a3052218c42fe852f09ce2b0a3e7c5ff06b2264c4b589908f43008c3e787a10fc50246082892706420c7c19283230122265401187e10f9e1f8c83587a186b21e824cac105079a0c8487183e1166a1eb45038b2b16a6127c48e85f322090246493832116b20c84082834106460c7c192809116591eb6082924281230f340f885a30f5a447401190e3132a149424f86310122441c297851500d62c1a3d6c7ad13121f3a4cacabf13fe26262ff85d9052102462fa85250bae024414887230bfe1ae44f3838f1215249e1908105063e0d040f883250646201c5628b4f124e17fc1e68b290046438c1f08b33169625ae2eb8290924f041426943bd871a0ef247ed0830b7d228e40f8a7e90d7476c167481f86aa2b6a40eca7d06aa2b5a40dcc0518151da698f876915451d8e2e392da8d8f392c12a82e08c8311dc78245a793b20e1450045a58b4e16945c185a9138d0f6609a83b8877b140407884e284d7394c72d84091cc500c622a803108060ef432086c707b107961358e9127f60ee413581e5069a1d8a3fcc5c70ff1177e5fd85df17c1202e2fa85f7179d01be6888d3d00de36b23fcd1db05a10bb667b82ed19f211546bb47f184b646723f4c0890922412a3e1cab108fa2d3a3e0c389070a24223ddcbfb0a6a2f823d5c36115691e6e14d85c88efb0a74168477b841e0d02366c6cd126a149c5d4437d83620df464a42b39b86340c1598dc68ed314f454d4765869236da3b1c05f013608f23b0c04127311d7e2a285168ebb0e1446e475b871e28023abc0a501320c723aacc95033e027c3678cfa80cf019c16c8f548e9f01ec23447478e8e2ec42ed8a448e8f17642eb8a228e8b17642eb8a208e77177436a47378bea2e32376c6ed0e951cce0a884f10d961b941e284cc8e57475c4ac43758a660dd238bc5d315151c4614485c88e1f007c08746ff966e175c5a846fd8bce171a1bac14f06e91be610180228deb3afc08740af815e435a376c6f122d503b637693a901da03ac54b46ed915220dc078886e8db72d3c29389228d9b149429689508cbf02dc32f46c3a4962aea0bdd3750e2a17dc1e7849f061615840bd91028c93148c480461b9ee614bc93145f1962e174458d45e39176174445f45bd89921be423e44e38df20cf2212cab5247a30221e1d24512a909168f38385071a24820f6c1ef23b64de42cc419f81ca05b20cac3ed09e23a7420092ef092614540ca832303da07bc194832d25e2173c2d0824507862e7c0cf84e3160a109484890e689c713c474e8401092614540ca832306520cb497781ef0b9e07b497885a1048a0f0c0cf8b9f07da439c3a486fb084a0d545514425896e14f426f43c3a5e2168474e84010926145474283ed084a3b241e185fb0c121d2473584e315f22b4457f8ae10a664c82271c51509c60e5c5a18b45164a14cc9908b3089c7186c9698222878717f41e18609054a1d243a98e6b0df61c642de85351eee138c1a58df68b7b2b4c571906d0a6a4ad2212c5a11d3a1004249851507da10942fe83c30c121d2458485b906aa29a22dcce6b0a230e5c7bb4429872e3b92212ce9d0802124c28a85fb0a2210a4212451195f20d5454c44298a3617cc304874b08522b0c57e8a55070a4972214c51b153a18243a585f30ba2445c1e6930b06aa299c40288fc884b427455c43c38bfa12dc29886092122137a122c4f11d3a3a149778401013a124c0ca832303de0ca40f692f103d2173c6018245078648ec60592ef1d3a173c20084931d0a0fb402285f10a7e16f21e1c51517f1091628a8ec90b5e017c1228b0b10162aaa122cb8b176e127c12285310e660f0c4de4245893e4c846eb8ccb1bee09144e643c39be2374c1228cc4832b13c474e92ef0b8e06520cfcafb06aa2a6a0cac6ed09e2011420086e50242067c1e185fd032a17cc24980a925de0fb437a86ed09e201143728121033e0f0c0ca83ed096e17f42f9853d09be1bf438087050e821dbc8ac85b91cca144429081491f0625421e1c19517ba17ec20084931d0a3a742998b7126422e6476484d317c20f3436d419597ca3a7420084930a2a11bc1f68bff096e17f42f9851b0a62137c37e87010dfe1c143a0876f0e2e399c7c687f907863f8c2ad8195017e3b8436a82eb084a178c24f86c30fd219220cfc40108de12f41f686cd103e10a440d8c01096e146c298860109be1bf438086ff0e0a1dbc38b8f8d1eee1b5483b855b05d6067c05f88a28d9b3a7420084930a2a3a141f680450be212dc3878b930c021b3426f8bab0dfa3b245fe85f523e11c3e0228e9d1d0a100424985f101524bbc1f685310c021b343878ec9176d) (q (ReplayFast.packedGroup 6 0x4f6a00bc823000a1e0400b831f0d31005e00b80050212025c0338017000a04241b080050032010c12b914528661eda04bc7cd000a1e0c00c8043228a0ec41a7817c80cf1e04002c153008244fc2d08823012e201c20e87a70bfa18243a586f1000a074c09e80e7020639e43d24005904644fc2d0809702a610743d385fd0c121d2c378806701ce00141454067812e054c020806709e6050a20ec097227e006413b841d097a1fcc002c1050009107600c913f04ee025c41185a1100e439c3a586f1083a039c25ec3410009107673c87fa812f10743f98823227e168440380970b7217ec304874b0de2148c00c84bd062a09dc3cc87b106820e3c07384c925360f342c58810897b054c3d441c5876e04f204bc823227e1684022804309de14bc3b38393069e025a050c4b30aa1027e1db8144812f4cdc3e44019a276006204ac21505a900ee1d783b880370114020917d10ce16d46b640198076054c0228043008202844118095083a0714277852f097a0a1413e8019228a095c3154019813e025c00d801903b2134c9ae858307ce01e49fc8af2897b1e741b08770838b0c7c0e2879f06b61dc20e2c31f038a06a43bc41c58682084c25e81f1063e134c1e681c50d330d6c3ec41c58eee1dcc4c4877e812b028401d8153012a019e00287a90682084c03340a1904600ec0a9804500860104050841d038a13bc29782570c560d843ce93610f6d18ae02180410ee24d843bb425786b60d543ba41c5863e1f6420e835b0f0106a61ad87d0814300ec04f809700820014083810503b213ec0d287808077054c02280430082208c01d80e70142201c27981c503563ad41e68fa30b4209f43d293350de2001418f874b0351071602180410f461f943f382850bfa095c73c40a1808a13ac411803b038a028404f831f1d2a0b661dc825186420eba0e2c153002e043c08681d307721ea40218041050a16840e2403b9046054c0218041100e09440a1813d09e606e401d87a30fca0a1429185a10c561f442ff84b10a5e0b62315c043069e071616c8393265d00ee1288041028613cc403882302a60714020813d03a61e140dc82d900761a620e2c251008204f40e981b9028613cc403882300860a1413e85a11f46071431584bd063e0c8410982d90d321e3c3c987910f121e5c2ff83870bb2468234cc52f0a4e1a462fd84b08c57010c02082850b42201c41182d90a5e18ac651834e8c5718ac2939065227a12c2315c78f06aa1e32128c153008a010c02084fd1a3e1dc43bc828504fa3e8c0d541c5808a01046168d371a6a101c618415390460d8c0a981c50c56135c27985fd09ae201c0218041000a0d6499180e70d2239e437b87530c12099c1288c908d230c7c3e9462b838a054c02180410d2213cc1ac81450c561f54130824f26b60ec46ef469186b21f641af804526b60c7c27783930f7e14bc2d4876682a7054c34881c5838a0d7c18f87748d2310740028359063e1f5220ec4f12295054e34888070bfa135c04f8041002e00141ac8153064204140b3813d063e06e43e8878f0b52149c258852f0a621072348c8070bfa010c3bc85a9038a18241a792c70e9118d623990288c5b041c26741a983521822315c04100863244625933304920d2465087d507624d6a147c603072e39ba0e2c359038907262918533051d07163ee83630eed02160e480850389187e2038da68b7301041cac1d3072912f60218041062a12f22dac411188910fe27f843e89ab041c26a456d8bae18d229bc56d20f112f6107827c883b145c3eb43ef8a3a0a3a1cac10102790b6602284ee85171e9c3c287a50a56424a12bc5a10c59078e0208d3b188604a463641bb84ae32420cac1d514dd055e38e87270d621a443528156822f23bc1c689e281bb0e049b2406780a24c8c278800480a3048425e834101221f8c3bd832503e213c40338fe10d3206540218097013e054c403813d00f640840dc81e3022e1fbc47088170ffa1ed402885d90bea42ac87c8ea30806104429b853118be30bc06e8c20822f010c0f18116835317f42ff87d4822f20443fd87990f6217f41c485270b69019e3f184f101221dec18f90e30f5a019c08b85f30d9a0f0c1c481a914862c5c5f08bfb175e176c0a541a9871217cc2d1874515b62dfc5b8814b8c0a187a08bc31f0fc6438c3bd87ad09e2024449b8747022e17d46018b1f17d21814470861e822f02443bd87e321c61eb43a3893709e20c7c58c8bfd17622f8c5228b8512ae127c03692ab08ba16e436f40678ef60d0487187ad01060eec3f184f103e20c7c0488121047e1f3c49b874711c21c943158b19102a20645fe8bb117c629145c2895700da001c955806d093e117437186e90dae1a4420e841705860b04013919507de0b6405c828b1ec6019c0a58537072a06ec08b81a88c57438c1a0877b0f5a1f8c49b84f103e20c7c48c862b128a28cc5b98b9b132a2f7a48cc93713f62c4c5758919132a2b72315c5f501221dec1a090e30f5a238449b81f1132618ac30f8baa932b0f44036849f220d264e048861f17011c963a385eb132615ec39286e7132a2b743028b72932b24dc4d28605128a28cc5cd899517bd269649b89fb16262bac48c899580da127c1e8845c93272c643028be291c30e1c1c488f08f9f1dec87187ad0fc613c418f85f30f9e17f42ff8b9f15fa) (ReplayFast.packedGroup 6 0x149c402876b0fa1137e25985350bf6166c2cc83ed0bba137c7bc91588903176c24047d781fe008a126c4b304991f5618d83b88fa70bcc2cc47ab8f5622ea2efcbfb063e2ad42ef835f138d177e55a85df0fa60d8445d47d3846a16840e987bf17062f843e98bcd0206062c0c884cf09a6052432187d517e235c41c9851b1de11f562d085150ffe166a3e9c56f0ede1f467bd86d48f9f03f401147cd8a4a148c5c845df8bbe169411a85a10f06169411a85a10b32166c95d83fb26de35c22efc5a10b4a08d42cc85e50bba166c5fd89550a4e177c3dfc5a10f6308d43c145df97062fec74e84010bbe0f1424d849f08ca2eba32dc5a1046a0ae42cc8313063617941a783ab0155138e25980f109c6131230dc52b0aa116b619080668a6f019c56d8355064229fa1b9c389072e4b4c0a7837286eb0e241ba4509870e4a6a281c43d0b8d11fe32d85330a7a2dba211c0790319019e0338b8a857b0e5c73586b11dca14bc931837684a714cc8a7406780ce228a0bec35514fd05ae0a785210f61019e56d806700a24eca051c31520ea48ba033cb8b02d6019c0be8ace80cf019c129816b057a2b6c051847f0845028e0b58adb057a028c23fc3550d85028e0b5825300ce2b6c15e83970bf611fc28180a2857b05ac40e425382d6019c1c28a7e80cf019c0b5cb8b0a122da429b8253057a2cb42fd8b83125614ac56d85a508fe16b40b587c90ae610d48d2877a8b5b0e5c39f8f5b0d62186a29bc2bd08fe2cb42848b690b4a2b6c2d0842d0f920d6c44881d30202062c0a48f730d6e184c2918b7e8a132cb412982bd15b6108e87383970e961d9c359861a857b108c5c582bd0b4216945968387142a10b69eb820f062a0a1c8fe8f2a857b094c5968b8316d2439c2fd83870c22183c1bf8adb072e1d9c2978a1516be10b45bf425397160af4129847f0a1216b45968adb16d217ec3df8b79096a14da3dfc39716ee1efc7be8b7c8b5b142415e85ac8f631cfc3588f728b5b11fc56d85ff165a439c1cb874b0d660ddc3df8b690a062de2284c2bd08472cb41c4892a857b0af42d28b2d15b60e5c2118b6b16f61f3425a851d070e285c3ea877b0b5a1daa211c60308fe2da42118b830f622de2211c38706b628549eb8890857b2e2c15e847f15b60d641ad850921ce1d2c35984231646222c7b981d3020239f2211d0e70e961acc2ff8b2d072e3dcc0a48503111a074c21145038ece439c3a586f10a3a462c28185710d0914265b38b771346223c28e93d70f921a1215ec2bd15ba2cbc5bd8397070e285c3ea87d10ed50af656d85ff06b218243a587490ea639ac38c87cf0a120e1c3eb87d305791f5e4b1899d0f3a14e40e981012132266a3ead2d317011f465b584b5170a184430786f10e0a41cc8b583cd0fa2054a3e9cadb072e142638286110c1e2c8c59390730a7212d41e68b21165214cc28442bd870e184430787d316c6283c8398315041e420415e47d38fa64b4c5b247d38de245ac073877b25a628423e8c0e706111f3e5958ad716ee0e5c9698b7c8f7f24a45bb425384a61efc49247cd88fe2dac5c28add16f6180c3d8c4b50f611f262b58b828f7f14ac2908b628f6f17943dac5e701551ec628e8536891b1794897848d0b8d1eb60f782a88f2f1e5c1458a608f53040c92147a793d227523d2c28900a504560a781148f4707e423e479f86360c4c0554051820a01443c2479d8f3a0d6c1ac883c8f3b21cc1b1898086af0d5c56e45b5879a3a8a22ad3830211112e0958125186905ae0b585b516b90bb60ac877880370bb4095801b22da112c22a8c22808b01140c7479999a604ac6c14797870a0e2c4fe47938a363b1235ad2490d691e4695185148f1f0a0c7fd827e8f1b06c49884789871a0e3c4ea4005800a472a3c2c005131d1cce00287328df3001437c46e5800a1b92326c0050c9911c60028470895700142554483800a120a1e0c0050781090600282408f0700147ac4781800a3d0a025c00500951dfe002937c8ef300149754777800a4b9a3bac00517851dce002927e8ee3001488e4765800a25f23a3c00516291c9e0028cfa8e4b00145b0471d800a321a374c0051fc11b8e00292d68daf00148544699800a40da31cc0050c711a1e0028e9a8c57001474140ab800a02aa011c005004516e61ea88888b6b175c5af45738ba22e1a2b5c5d91429034e0028079213245544a380d3031d14de29b856b0ae61a1a2b6d1ed14e912f64d08a7a885b01e43a5904d0e3e41cc2f783cd0a2a15ec8aa842d03e2096416a44238202062a132c5ef04c9107629483d50ada17ac2f690f323190dfe29c91e480cf019c55e430980f2251c0c7841f25c9094e28e825285170e1c1c289d484af1cfc3ac928b0e061c641e6850883c70e1492941a980f20b4a0bec35514e905ae2eb8b8280af0f7402b4087800a021a0a9cb6b08462e12089c00516b6008a02bc00507ce41840b2805681470d5453c40978512044a033c35514c10116938819080870f74266404186fe05aa00dc309183d00662038de6802f1d946a68d50800b00143c080190146096402288230086005c1ad801b07620d3c3ec401b808206948a284cb0035005e00c8017008a208c03383b1228a041c1b087be80cf208c021834f0351011600c8005008213f403383b70349006e0f180450082351400d84030822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29561ac8844949f12dc29e850a91eb07b473848d591aa23641c388f482d70e240b54a47871a245a50fc527143b245c1aa890690d7291c4a0852717911fce5cc85d317c90a0643582808f9b1f343f98ba494371e141aa88f893cf279c1c3838513a1279e4f3838b149912862508a910a522a1a4cac99515ca14a457849b5961e148c57a49958a4a148c56f4971836a13ba276c1b509d91e163c285270a5a2b924afca1b15e2149c487490d8a4e149446548d5871e0e244e94785921a149448a45a9943a33fc4da41dd815208f20bec5dd2711024604881dd035e14dc0be895f0f0a1e721fbca15071e24aa0bec09102fa02440d78ada812316a40d785a112e202440069391143d02461fb801506de16844b881dd258a16a42f98a4f0122257c4ca8845136225b44c988d5037a3712527c1af10ee0fdc00a85a112e2077496286cd035e45dc0ee81af022e22cc2f987590e32293c1aa89e31516241c24f83f1220a14d41e689e1153d293e4fc8ae9122e127c1f891050a6a0f3458089e189e213321fbc3f712e207742d481af13c2257c4c5835b1089257e4af906b13fb0f8419187d693c30fdc0d7887790ee0d54553487790ee29721fbc97103ba0fdc444901287ef16844b881dd258a06bc3d488b30be6045c36687350e7e1c5435889e107ee2c424f0c5f30e7e1ac41aa8ab913c6036453843f7963627e452e891715d22b2c1fb83f10292053c2978517161125c62d181af162e07744fe80510cc105360a691631962103c65e493189e2010c41dc6e502a120e641d835506b620e241dc97106c220ea46fc5150a32151464a488984261e123d3d33d0ed507764f081dd001a16849c8930d126206bc2d4934483bb07745b489e103ba16a44dc85a10f4e07740d78af706aa2a520eec1af11122b6c0ee89e111be084c1ac89a69113222400a81dd13c216a40d788df0426270c4b6898b139643c44cb48899112291e295852312a1289696883ae911316844f081dd066616a44448e690b0d22262d481dd13c2222486e8213132723541c7896c91ef27e41c78916911316a44f085a11112084c4e188d502f626c49268726911316241e6888906811e9e10985868acf2e1c2ea8a1483bb07740d781170ace278c1c3801514e1077646f89e1035e07743d388f712622ae45278015155e43c45304931835e207a47bc1af03e216842c283cd144a29fa0eec1af0b52237c4f085a111ee485c0ee8ab91cd229744f189310a462aba498d28b155217cc309830b06b61adc073886d01b2074c8a18a7083bb0d841aa8b1b13f221f40e981dd0a462c420eec5d525162c2418580e72286062c565814903b923de2d481f113c206bc2f985a1242e289455c8e6914ba241c4f189310a56493430986b701b21b8c53848dfa1ba27823c4c78911be0e2c47b4117822e264c510c38f120d24c649881af14422894545890702f62aba512c355077a245a510c5f30aca0c2c19c89e31516241c96e8aae943f262c1aa930c943b14ac29188d089c70e342714a1b8a5649e250cc38f071623d2508c0e50a3123161c483871189283e1c7926093d3168c33049e193d227842d085a503db083c19081ed210928060d785a30a6d27fe1e78bae8f8b026c11987c493fb0d6c45d49e993c20c840d780670b46206c58b8a43179a2d448788bfa93c306bc4e6c5370b4606bc33049b786be29f24d7c5a1124e26ae1fe8726934b2e74512851d14691c5e38b8ab89343166c1e292f08ae715cc47d85271521266e1f0871c932b2dfc2d489c292bf084c4af42cd859a04f24c9c3330716045a4b9c5251eae1b521e1ce6b0da906be1e185a10b0a06bc4b982350b360f1495d498f80f2483a4c4d28d12f915962b28bc90a4a2e522b2c5230ac926061c58385022e00545054973878606bc2d082351e220cac4b9497d840e008a4b9c5a1254e008a408c5a11021257e2d085889253026c03e48159386148c4dc45df92da17544e541af8786168440881af078616844af8585272224a427985df00c21c7491a83c51d6a347c44845df835e13cc1e185a10b0e161438e83df078a20542cd81e5267506be1e185a110220f0c2d08585035e24942ef496389d60ff438e41af8b420f0c4af85870f06079411d8585272249dc19580230ee20c9c1a683c504c613bc24b8ffd2172258c09e81af03ae1afa4b1ca6d0e1d257e18f8fdf21ba0f0a3f1c7e3137124a61e185a10b0a12a4492c3df0e39246685192f482eb34546c881751b65228e1d5834e827f03dc09f488d80fa0b42444c0e70615208e7ef8586903b050c9fd814090331684962481789e24e3a40ac5a1102216841f284f3078a166c0f28e9902852046957871c8bbf0f9427e8f110bbe098a403c7051cc91ff62f990f88ff7145c24791a48fe714a45e247ef839a056c88547e78f2a172a3eec7dd07160e144b047e591560d843b447e38a4614a44d647dd92e60e1c4af47d9813228623e8c0b720511efe98b876a8f6b133c26683dd0dc91b0e2a781b30a31196e10d82ce8c9314742918b488bbf165427545738a5619221e1c5a50f7e0f0a26fc0e102d90f0e2ef85a30786224418f83610d850f0e2ef85a316fe169411a8b710be6168426f83c3064e2cb43e8856b0ae60c5432d848d1ab6166402c87b489bf16845bf8b71046a137c5b4853502064aec33182ae8fa3) (ReplayFast.packedGroup 6 0x2d9620081aa968b13e45a24b63944609e45a14b6196e624b450b8a0f170123ae58c88eb06152d765168b191489288e5118b5d16bf0c7c19083411d56033602f803b81360264066803a96bb288c9fd805f167b3a441dc8b0181360264128c31f04a1288e59e83411ffe16c459e8321160213cc0268b5b22be2b443d6872707be020c6828a1711e228b451f8a23141a0e240bd4ad1864216fc04a82cf15a201f25adc4f3013d2d2e53e8888967b2d0c19085b1063e085459e4b4995fe2d160d288c2968713cc19f8142967b13e47ff8d1f110f22a4443885d117243c443f4b3b8b62085480380a904b12cd63b883c7041a0fa2013c027191d289617f8a24966736e42058dba961f2dfc587892a91fb23f48b040279916100c6464025849e006600c84110816379200cc0191bd5001e0138025000d2cb664d8403193918c66478c61165a325a0a6c14d0c612cc6095822b10cd2cb67ca8ca8845710442038d6c81eb03d431986ad06da08ac098812b1a3503d66868b2701ea04ac68d822a9657380c64f80b318492ca60588c24964f343405780f5000d2c962548b23899a2c861ee872696373bec7c091210681088e994822296330f4c9339118928b22bc5ef81bd12892c561468a2c9627127c5db422397ba14f41114b0f965a2b6c1b98b78961702a47a24b07836a022c05483ae960b4e149cf4549892610043678548960712cc581461b80a2186c5e94b038a560e242a8405180a2404a580d2fd0b7e4b7a541c3d3150647da57fcead24292bf67ff834095f717dc35c872307a615e42f7907895f32be447f851d11f52be62958521151d2bd64f683c70a3114b64d6852d11a12bbe4688521137d2b261938ac78d9e1c72562c43102be008a560d08121fa455457981e7078e1dc43719247246d2afe2fe8f7e922b24542908b04957b17543424a598b5e16124a7cac1158a2b1c20e8abe927f294c52c841d14a10cee49f85230a56253a132c26506750c268b5918b01ce0c2253ec3df0e4d295e9e785368b7f08542df41d183a2422a25dc09900f903a625d80e88b7f0c94191858b05cb0f7c01140e9a08a16fc82082e501d128664ec852313bd28267ce900f05a927d62b18f1493e34934315858693db3b3c28b491f802a2cf248dc5270a562282488c3df1c2d034606890429113457c2c64885a1be22061f0872690d745543b88af290b3087c821485793da45ac4f8480b8baa4ef2228c38b08a106c61c38a1880a322240284041836201023f8c0290fe120262f9880a8d270dec368433b8bf20cea14ac2950b9119ee27f939289570cac25541238a5a048a10bc1e7042d15061e78692893b037c24e405588160152183c0b9060d0e462d792c486e30c7c0ef87270a820c841fe837102022b540e9839104ee1f841dc82ff0f1a0eba1c8c1d315aa0c843938f1104c608cc77d92d100750dc60ef832110d60dc4048839111da1d6c48d8c1911d515060ef83710a82040431ec1d3259515060ef886b06e21844048832107222444476875b0c12246c3a588eb0de216bc404854120d50e461ec81de86e343bc02841df863e1c9c50481df056b0ff40ffc4fd09d5077e1908adf123e1c9c01082a9141221ac04884f910b2220448d81df0b5e07fa0efc23f1c16360c0ef821303ff215c1ad89f5070e2b1a0efc17106660d046ed82b503be07fc33d839106e2364c80e81871b6a345c0948197005e18f2440ce77070e2b041ad888090b321641c3888506b62b22504c91f06422b7c08390df2086295c8358727099e198c1e3934d177a13ec277852f03662af40b749ef9ffe41aa48dc56915de019a3adc91b07121d6a48dc91b070e238a488c5fd0bfe27bc1c78910923f0c844358adf14f923b6476838f070e247a476ca09071223b256fc32115bd2bc62fd863a95df1844572d2750bda4a5a570c5af0b1121ae4358ae107b31dec190820f062a0b3c8ed86d107b209f2570c32115c12b8e03b93a0824f049c4554ae190d62b7e18a8ade95872b0c3934adf841e0b3c8ed820f04fa3f3c79590fb15a3026c12f47fb8796484c2cf40a7a34a110405390890ff50c3e119830f04fd2ab61e983d1112921ae60c886a94af438c39349598bba24862978ef681a3034486f486b863e39c404885fb12422ab4304874b0d6621ac4ac852315a121ae00a886a92b3295c57b492195be17ec7388091064214dc304874b0d662b4429285271242041c86f90430e4e0f340f890e305222eba490c92112b2245c06c88ee95bf39c45564ad39622149c48b4ad1947a2ffc58880d916992b3e588852315ed2b0e1fe859e927f2f1c293893e957b4094992826d055d2ab60488684921f243c295851d1225243e5778521121d2a765f58a9c8dd31f5c3748340954f0ff42754aa39c163f146fe4649934a2a8c5f5828d0c912a8e54e828d1676146c59e4a9d977e2f1a537c35914dd2a6e54a8385167d25861c3838b14e1231646288c7071e2582503c315050d21361c283611099260600a898086130f3418448eb91d624741c78a0691d70e1c1c488ea93032604441ca71070e278a42bc857070e220a54cd40709dd29f653e8921070e23ba53ec389071e282a53ac1d302791fbe04c87ee94df494452e42819ce20c8410783150501295e5e88a2b01b22cfa52aca5706b62952533c2cb2135295e4c5836310f9)) (q (ReplayFast.packedGroup 6 0x93c7e283650d5a18cc0578d070822342208fc58311d502c60588f1c816702cc124824f194102ce64882611bbd027e04f8349068a358204fd0951bc5009e05980270502027c27c8997023d0a0614084f50b0e13d419080b30502009c3ad83d911da0d04073833b103639c430d44f58166009c14084f48eb72d7c27ac75b18150a06059833b004e168404f827904f60c841a08a4f01ce1c9c56890b111ed04d609a80cc813f009c9fd805f063e01ee190803a804f009c0598a2309ea264a013ca23013e02cc013832106820a1c073831506e2256c5f38bd316ae4bf45814027816613cc04f8a230426083c140881b004e0c8440d8809067623b403386850eb22f9c5e9856f1801009e1078121047e0ccc1a183650d5a18cc58c82b100f5006600c80269447288c57e809f14461c9c1a080e706421684059833b149e42c452a88f791da23da52ac31515a1293e0f68c0a9447027c10981ed041e39c40f885a101660cec6038be717a62a0c5c449939326265e0488c0a93271e6445f409f8166027c2798fff1a3e22fa0cec3f70771027e27980b30666027c19d8b43063e0d0419081450646264c0ce892710360c342c4499381660c84476834101ce16842d88b4b11ef22cc30dc68512b62f9c5e984b30c35027e27980b3066623dc18f834106420c8c04f85b11036167204fc09f15a123de27980b3042a206c2d8808f028923ae86883e88d7b0e24527411f95fa08fc19981e504f2081410786451b6a360c19082a9025223d2059c11f06e202ca2a4c3e509520f1475a412799a6392c20284111cba12a493e8aff1d0a15246da86cf1b06049c73140b3823e02cc18f8a54814b026c05243f7961649f477f84ae814b02940ec40b3823e02cc1fb86bd0eb7048404883331d2207942798dfd1c4609243ad820f11d638e41a2832124362a8a475cdfd1d7a265c551475b83ca37f47488e2304924fec02f8099013a033c2a7933113850fde059811f07ee1af618f8321068204d401d837100bd0fde08f81ed016602442c182791fa208547ce831f08da17ec49788b31efe23dc1ac89928167047c1b88333023e0244059831f06420d0419183f70b3b2d240cec121026e40746c98d8319a6376c0ce825b0b3a388c0fe86bd1c1647d46fe459d87623e0471c8dc11bf90fde08f8371023e2d240f680b30682039c1908091169624bc35d8b5b012a162c45983cd0bf63dfc30491670eb50c061b28fc50d4e30fc7d08c588167048408f809106661674109821509e60c040a281cf03ae01ec669831f016638e41db8e2304c22c6447586331bfa1ab41a283648167345c1d88ebd1dfa388c7058a9301663e4c58c430189e6167410a811f0122160c5a481cf03ae01ec5ad8a23076a11b449788b30bf63dfc1fb858f0b260c8490d83010e4e0fec05543f7842a06ac1fb4a2383ae01ec254923924292726993859e8b3b047c04881ed16920dc4047c4f319a6048419983b71c4609840478d830a0e469c2ce408f9c4602e413081cf02420ccc156808f11d637f416d83050d2e1aac1b289978692360a475cefd23ea0c848108bad132d099e05c82db060a1a5c7b18f6725ed023e05c826106660d0c1b286ab0d5e360c34b8f47011e0c120f6c3710b61047e08f83411ffe047c4758587023e0d0418f8267064204d401d805f0e4e04e447589c904fe0ee417d91db075e07b47b58d0514952726189826f052523d66c1859d9bfa0d2455142938b32166c1fd85e884cf047c18f832100ce0d0407388eb1692073c0eb8137009a099c14382831f5e1c9c1fd8b690b2d099e2d28ddb19a6096c4e489ba823f23ac08f84f905264e44109832100c2486c46181a51a3e1e64085801f09f23ab457f89cf0802099c75a8c99142e0a345974293823e0a4c1b6cf2b0c8a2cf2149c11f118613e447581a526da347c085801f07d21e642d2820f11ea202427c804d14462d8208fc11f042623ac279836d00be07940678727249a2e2c60189cf176e127c149436d89e6047c106821311d605141db89cf152613cc2c2831f047a02a43939215078a3ad45c5411f82420ccc08f823f06da1aac34b820f25fa202447584f3009a2d9c0dc81cf03ae2d8403d859d1d220794190921b0e4e2d8c2cd8e9d1faa0c341fd854f0a2a2e4c72d840f1c9116760eb81cf09e61c9c2ce8285046602ac1fd84051d6a0f1c7e9851517264b322cec31304d202ac1fd859d16d30b8c75a4b6789e60cfc0a04b639a2e382c0598e229633334c0578d16823f23ac2d28b19039e075c9fd84f319a6047c7118261139d047e2d283b1023e0c848108bad16b12c662d288eb1632017c04c809d019e153c279933118052c662d288eb16c613cc026813d19a6388c0738261137626a44e4cb1913912d8e47585a5063e2d8a5b2c31d214616625b1cefb09e6334c6fe824f139d2d16243825891d72d141a088eb1ffd288e7568aff16c923ae51185af14462d1418f834101ce0c842d0806711d613cc0268b63026a09f48ed83d916ba3cd46824b63809a0d0407383b9028a1a4c9df8f6d1a0a2d72475cb45063e0c840338a230e4e0d0407385a106260c6c138831525fa2d8c0e780ab009a0fec3fd83cd11d62f3c3ad873696c709ec5a4c4f302892d16511821304f2083c7388b63168a06e427c8809009a2d247568b611186347c085801f07d2) (ReplayFast.packedGroup 6 0xaa4028802b09960f1c1e289fd07ba469403384a901063ad42d085b103da252c08a8d0507660edc138809f034a18ca08ac94b10ba28e44fd8a0d147e28cc08a88f081eb45ec622403b81aa009c028803b042e084c0ef8b251ce2093401580f505722c8c3938937078a3ad414040f581aa085c1098e71004e01440ef803b063e2c8c49b80f5050309ac5c2892d16e6285c5c0936d0bea283a07ac02b004e085c0288727078a035401d8b23010616841e68b25049a084c73881df047e0ccc19f8d1f01ea22bc45e88c1181a312c65f84dd09b227d2126c31304d209dc1498726842f009c01d80d5049a00ac44083330b4a16c428391a71526085a126c0d5004e00ac44085b10a0e1f4c5b242498076009c19f84d0804b00641248025193a327c2018c9a81ab009c06a824c80c70c7c26685b100c505ae2fa816a849b0c8c190805125b60934167869304be02941dc424d86461c9c18f805115be0c447c093c30526417c2d842178f3223d20b4c47f0a8e398a06ac0d50055049e24f889a81ab0854013805115be16c418f8063861a249a01ec3dd0fad00ee013803180a213ea015c02700a24c22013c02b01aa3db4018803d0682009c7ff8139063e0c84755803b06461d8411f85b3024e3a741e38433087210f42c584ad00ce05a41dc83931d9a022c2e480631a0a17742d082730b3a085c39c8e0882d309ec137859a824f035401383210f410356018803d068200ac0138fff0272048418f83211d5600ec1918761064a0c549df922f077243048d5839320c216fc06a810b232e2c1c03384650bba0f14031823f0b4209cc0938169042e38846c0883f1b21085e77c8b9282d3366c6ac8ded1be637ec6c3855709b614145eb4127908237d201ec02b007a0db2047c09b04a100f60158031041e3db4102821304f23a4411f802709e6023c09384a907d600f474e8727077610f423f85471cb639247318e5308e60fd42d5403d80b200f4393412780b20354234810b88661c9a06ac4af0916465c393408f9d2213cc13c8059041e08141098727011e12a41f5803d1d3a10f42a38062807b0f2c1fd803d0ca2193201ec7650079023e21991970dfa17343db82a3074e1942015c08f15fa023c0188027063e27bc102820f01aa00ac29b87c9112624b45b98b6b142e0e3c12640d587d20f1c2e686fd06420a8a015c1270062083c04784f913de009c08581ab1d3a00ac06a828502d23ffc68f416984da46d41254127811e0c7c0858aff07720c841fb410b811e2bf40478031063e09dc1348f85040a084c18983150636009c10b84f9066605a4756832100ce3ad4200801f078a042c1408d1f024d085e0188027011e0c7c189831b042613e40d2826b02d2085a135c5371125085e27c82771d6a3a7410b41278496487409384f5081e332210bc5cd064242e20b4d27d05c61e042e3408f80622d0c3938027011e09f45a481d7039e05a2047c03116860c7c3938323064a0c840138315243a08340cd82170506019c279808f03563a742ca85ce842f009c0188b43064a0c8c1908315243a08340cd831f0e4e019c279808f03563a742c785ce841b162c0cdc7710b9905a63db82330b8e04d621c80aa816312b424587810b9d023e25482e3232d00f676685cc8063023c030808f004e00c409a81211f3a4fec74881e500be0ee404d809d019e1f64279803d0b4a16149c88727003e0f1c22f82171ff9018e111826a807b398c9988d171c4639746fe8db5033611d403182db007a02c2018c08f0b6200c409ac31f06820c8409a4031804e05d42b485a1011e04847ce93fb1d22079402f8fd1041a160c39380990fb211b4279892f003e050408980e702d200c41ec847f14b63882018c59d105a210401882db1086100c6c58ff51add210e6c48ff51ad1210670d8d791b1a20fe16d8ff4905b20b412480319a1e384c0188e18905b092470d459d9bda37a42018df488bf17248d389f12445023e22f808f15f9117e047831f06660d04190832308be161c2d2859c88bf023c1918325004e16c42c587710b8e1bf42f28b4903ae073c05541759d3a03562c785c6811f0c8441680d5004e023c0ba9391041a23ac2c285cd064a2cd20bac82d011e13cc2d28cd30f322114130824f1c4637f418f8efa811f20b42798027028603e40479391041a161459a812d8b9a171c17c82a2811f035441685a5011d0356416802709e62d240d2812d272208342c280d507720df476685cd0b923a7483e8c1d0922014c22f808b02e903564168027217248942e6831d1d3a035475a8890825b13cc5a481a5105a16946698db511da0ee4711839306fa09846c98843108220fc096908c91db0ccc85c831f1df623d41278dfc90e70534033482d905a13cc2d88215041a009c1db8b4310e61724475c0a5054521ce2c880b31ffe347c422482d969220b42d88583063e085419184f9004e0ee40d28ecd1dfa0fdc2e680b31d3a06ac41e482d9692009c85c84f90b622cec2c185cd063e3a740d58fff236e186a125ce4b1c86105465b41bb83764534641824b1b9106ee6ef81bb1b7920266418dd50816373a3adc96f12ce3ba44b2463390fe21ec415884b071e2af230dc83d11260d64439417591563ad40ba882c89eb02bc1a490ad1af10a061408c9086030d2418043d9933e267477489a8850337a42088df4815f))) (q (q (ReplayFast.packedGroup 6 0x37e478b8ccc804b009411f802b0952006c1998321006a0d04835877b064a0fac03380830e4e0ff41e5814d035609b43f084fd0c6e04f409087df015d00d619f801b050e09f41198593052609441dc4025812a0c8c1928321068200ac49784a900360ccc07c8121006a08544d7872707fa0a0408f8025273608f40b483b905ae22cc0dc84ef0a5e023c0d18b8b06b22b6a0d1c4d7007a03d41a381a3023a195c36086af07420da42fd868509620e1c4f9408f918a22cc4978685139d009600d8095068200ac1908325064603e401a82150e4e0ff4140811f0796020c09084a9158618dc047802509de14bc1578b8a811f12a44d380310032380c33e8f671e521a5c3178b27165500d625485b10b4a0fac03380270502249c0478a9307fe13948fa823d0b2a04f404d85c90fbe01f4220826b006a10441308e14806b32ec61a8c63198e309c01a8cd484d7387c1308ccc81f3006c27e80bb89d60ff40114027895216941f582e1004e00c47234095805602ec19f872706460c8407c801b07fa0a042d8829307724e7c13582ff012a12ec1d742939d2a13aa135d355041a035205dcfff005712a400d805104d602ec190906b00ce00ac7568b0b077100ae1a0872707fa0c94102877b064200ac1368e050466098c0a687711ff900ae192832100a22b0c269877111be00ac1dc87a1014a17a2015c02b0e4d02ee1358321067e09f411980bb05aa1aec03e8fdd077102ee1358321067e09f47028083050e1c9c00d84a9066616bc1fe82330b22019c27584cb0176094401e85c903da03d41a389fa84a313bc0da825084d7092c135428187fa249a135c24d124e0c34269424d868216c42c184d284970cfc191801b0fae0ff427589270996457a10bd2af0c5502be00c80f5069202bc180420989ca18a20fec2ef0db9060e054809d063904ae6d8840b1b55049e75a8fe7011d00f6093803d080e104471441279c4e32942058e24811b023462741158822102c70740d5960a13ba05dc2b7017610442058e0f1c0207f46e540bb856e327c70181fd056502c62e889c68063270c24f89b080572b0c1fe91bd09dd009e29b89a8803700ac018801b004e02c40c881411f9d02c60e986448063006c01381011d560184795831b0772006c5808f2a8037006c015c03109e5006e00d80b114fa0c7c01580d51a3d00ae00d802701622c841f483c7078a049c015826b01763ad206ac01b004e02c459083e9078e0f1401581a5030614642d6854704464b3205dd27d1fe24b3428a88aa81630c7c013801b016218b401580bb024e152410981148177006c01380b10b0e00ae00d802b14fa00ac0138127003616c418f8b230e4e0f1c05d820f01aa04ac00f802103360c8413a412b83da005444388be81ab009c00d802b063e1c9c1e380bb067e347a05dc0bb034a0c842d8812701aa0c5413883b30f42027c0f6887e81ab0c8409390810f4207b446140bb8682039c19080670e4e2c8c0c181890a3216c42d083b7245e1e8413a81ed1a0a00fc5ae8a488057009c00d80b10b5e006c01380b10c5a0f941e281270b060c7c254802b0c3620240318cc904b62112015c027003602c42c1834101ce18b41f283c51d7e2e3c3b88127063e0c8425485a1034a1aec0c183b7012a14643d0802d055234143ad80d51012095401540b18c5a0faa015cca11c36102c70c401b804e049c18f802b0e4e006c2328e171d3a151c0d5847f1cb633446c08e491ca602ec09586348037006c01391410e4e162c109802b022a06ac74e83fb067e347c10487ef0a9e1452015c01b004e12a4125927d22821c9c10b801501620f2a00dc01b049a023c18f802a849b009c99d802709aa006c125840509360c7c29b826b16e62e0456e8b6b0966148c29a89f6849712a474e848708d6092603a84ae8037009c00d812782024e9a00dc027063e1c9c093801b08ca455474e843303560054033401b824e0c7c00d802b03563a742c785c7067e07b468f88c28037049c2d8831f0642019c0d58e9d0b1e164c2e3827d03da0c5418d83b300fe027c00d4127804e049c39342178866465c23580750f6d049e2548321016211ac1e580751d1102c693e84a9003e10c4230842b02de47a2047c24b011e103c2088cd2811f33242098e5c811b35f42088d6a807b329c2018ca8805714dc5c54027804e01440158f2b0132018418d80cb011e0ee201dcdb50252360a015c03d0076009c04681270056085c18f83210682161c1438323061a1c9c033921d09960c4c18d83dd01623ad210bc03d011a009c015821f042e049c01d80510f8a0c84115cde10b99087e1e38726842f00f4134802b011a1c9c1e2859a8163284c0584127841e281a046c03d007600ac046832506420c8c3b881270f4108262a380631156396a093c3150b8e164413e408d804e00c419f84ce80c7049c45b403d804e00f4046858700560d042658062811b0d0401385b113fa162a01ec027005600f4440821e807b009c046802b007600f401884ce811b02341244169a3ea03fe2c885c8807b009c26580ff042a08242d2803d0ee212a41f38cd3078a45a404491a502d1077e21b80aa8037119c575801b10fd05ae603895b16ae05ac5fb41158f3a26a406ac79d01aa224a07ac867045603d2057cb31015d03563ce83568077009c01d83230682035418f83210e4e) (ReplayFast.packedGroup 6 0xd5e4ad85271801045664f811516590d2660585d118110d164ae852718050d064788527147d0cfe21885190a2a2a940c38ff108d1068e5168afb1489054e0d18152864b17d47d54323976e2f545c58541180503360668bb6862f0814011430d94921cdc52243018bb62eda17fd18b17290bf65fd85d71751018e031889085e70e4c77c42df85be3c4a177c21300450b86281802285b317644fc42d796a2176450542bf90aa149c41342b78bae184a15ad2a3272d0ace8bf82939b42104430f4287906e149c45c42758bba455a139c529251d09ae2e48e050b3109763db85c680f701ec525425b911616e444742518bb228f2115c6fd0455093e04d88ac83db07b42c0424da4aa11aa125c393264d090e0b0843d0a3108ce7178e37081632ba10fcbd3162a2d0210bc1fd1811085635c830b20f21c8c886421384ea041a09dd2b702760642107c43d1edd081621e83ca83ff32b471a840b1c5907f62eb8bb683bf4f1416741a38346077c5e741eda16e206a0efc3cf07a62ec20d1c3d107a62e5a0cfd0e302164f4421b91d2833b148c417419b9136175c45d41839c6232ac2058e2a82d70f4c6d2410b803e042a0b4d2950aa1047e3678022821710f49e8410788661732080cf910a2d03e604583b881a310ec81240cd87aa2f5204ace6d03be1dca047c3b7031902363a28a430bb62eba012c02510b501ee2ec8c08808b292c6058b5918062c7c8788bd4804b176445d401b863e0094022801b00c23e740e981010321006e012801b0e4e01ec02c8ad51d1e0794788407b804a1914795809b01320c6c16c4045804a011403d80250036084c83583230ec2023c09c808d09d5023e7ff83e10b150116012808f008a01ee9fd807b00bd0116012801b041e0c54190877b06463aac3b083b9008a499416a93bf16162b8c7e786d707fa04e4276408f811e406c012808f03ca006c13c8f110e4d023e012832106823aac066802506821c9c755832100360114047827f07720bec1d783fd12e1023e02280250e4e006c3348f10808b00941a087271d560c8400d827304f62b0c1dc83fd05fe0ebc04c900909d9009618f8025003601140478885042a450456a8727078a07fa047c025072a0114393808f003616c4140408f804a006c1078315085a410c04740458642009402287270036221404a81d30569025601280450e4e007c00d80d10772067404a81910f1a062c1d78bdb0136244403f40d1804a011400d80d1068241ac77d8ac305e6194c0c840d1804a0114393801b012b221408082b4811b0c342c54045804a0e54022808d0035023e13e859303fd01161908325008a009400d810721be410c42c821f16420c345de899109de06cc0b79025011e0a149928e0504560bf42e7408f804a437c186832100ce087c42c90430fc2023c2f3822a811f168401290df164207b49b783b90372300c04787150e3e0344604408f97462eda022c08f008a0252057c9ff1799025619f802500361c9c53a82b4808b009400d810721be0c8442c8b2107ce0f1c189831b064a299c3b98044811f009400d904315aa023615a87268093192415f89a4804b0c7c012402b91c20c5c4914027838a13f2012c01b13560094013802b0092006c1928321124e07fc2d885830c560f2c36784330856023c12c808c811f006c047939f0ca21534277408f80364b447b784ee811b249c2d885831f0a11b2040c5ff234101264938b4b0b6100ae013802518320c84033802b041e0814192872704ea01242cd85970466020448c810b045502060a68b3503360202024c321041e09d40f885a10fc2177402485cd12320206851874e80930c843678c19083e10cc1b88e71181223f40b58b1c8057306400d832100ce0ccc1a0832506460a4c0ff872709de1d543678e8b011a0c4c18a92bf243a00ac02485970336501a015c23f04e202040cd802a811b09f41dc823301190206189827100a3501c2cf4027803626ac013802500a225ac19f906e80a3417c4b54049829a16b2013c051004a2c8c590918100363064190802700ce0cfc1e5843308562b7c024808104b209c40a640818466020457f819c81030204277808d836a0eba040d2a50771012613e859f06262a62012c31f004900d60e7813c805704840574025803626ac0124027864a0c8c3744025804e0c84012831506360204254802b006a30641f58872806b006c190831506360c4c11f84a9066616bc13883eb00ce4d942cf81ff02421c9c3fd84ef015e06cc3db402b804e009400d832500563bec13b877e8057009c00d832506461ba42758321004a0c4c18a93650636020411f84a906660d042658ae10796019c0a685a104e2167c00c85dd09221fec055843d03260ecc1db819f007a1a6c9c083450d061e14356836506ce3bdc87387530e3200ac23a919f009202fc8bf402b8c6243fc58840278056009401383250646071407c4027867e009c015801b006a162414083e4806b006c4d580250036009c0fe93c30b420c8c19080e30952167c2c58771006a0c6496d87b709de14bc2a28b0f0b3e177404682af012a023c5db849f1805025612d824f1665023e6408243191d023677b89ce806b0bcc0c1921d1ff9009e01580250b62009c19f825d06463e02015c02500a22c6c1258341064a09344938217064212a42d28067061a023422580631a7e)) (q (ReplayFast.packedGroup 6 0x24ca229c45312aa14045e6436984ca006c0138ab484cb009c50086470036009c324831506d20e3487389350e9609944a04369804e006c3248369004e36142eb82fd2326439c5ca8935166e1d2c078869f0de24cd42bb847c8c9324bc04684dc8c8f006c925801b097518de00d86368c7f17b455a425b955a096a31bc11719720912282c50512ed18d600d88768b2b16544814633a3c620e41b1885e889717642eb87310895117e308845e8a27133c28984cc8127281404942e786960b9a318c7e10b6105ee294817a878303f41e0462f80363f6a285c3890a1518b6224867a8c53260408b44e38a56138a312c6010c490b9e1738646808318fc020462195c2457a22ac455099d187e9c68778897712ec54545ed8bae2a2a2f4c38d070a231a132c5290bae1c7c1324595871a0e1448e454b8c1e0dc49c386fe85db0a74044838320961244176452d8e3e2ae44018a7e89d3177482544bb955e107454a44579cd6183c17e86ff162e0af458b859517e1105e2eb852507e2127c1e888030a6614d422b8fb5082d12b63f78161020109961ea826488bf13d4887878888b73abc27742a99336133214ac4910b3d051e3b8851480df17749b1402780de0aa4013852d052a1c741f0888880df01bc1548027003643740a383150632222402f83cd171e117c96d907d08b629d427e84a91a3e018c6648dd5275a34f222dc06b0aca061c28c84ab21ce1d2c37086f108b512ae38b835f0fe9117e193852c852b16bc11a8ae108be26820a3c14700df14b4037899b0b1501be14a858b05520c6403e800d00be0ab4296834300361bd40e284fd076e01ba250c0e3021d117e2d7823525f60c4c2cd839587fe17a2154c0270a5a0aa4167858b13360e52220cd5b0206074c1958ed4872b2e3c1f283c5064e476c9bc859e855314b418e88890a5a266c2c5802711660e54296801b21ba2e3c00a82a9063a11040ea81d300fe13f468280730d0a1f741b1835f109101ce03987e2888333041dc844100fe428c1f283c5273d110675f8b8f031a0f940b78771069a0f1428a93850b3d0e562968027072a0b3c2c5899b171e0c9c22f43958a5a0c7444484410729029e05384d28883266c29643958a5a006c0138327036222cc86e8369925e1a120d8c8d503620e343ae431d8b5e4dda163c02307fa13ba14ac52d004e0c9c00d90dd1166083636680a4838f23e41af8394837713c42744147804e006c86e88b30be6439c3a589810aca1cd209dc1390275050e1b0897481830e8c8e640a5848a1a12013c52d0b16266c5e0802680e70d7c25040278b16161c296801b171e3afc0528a09004e03040398295058e0edc2568ebf171e050c3b88ab30b8e4e348dd8591069d050e75f814501af04340c8407381a20edc2798145021a28a40c8815b00e503068fe858b05aa41f42e387b70167073466040278a5a161c00d80a50b16282475f83cd21ba1bd49e380b3063201f4169802702da0edc9028621028e2194873874b0bda1bc41af84ba804f0c6403e86f5055a030401384a90686050c037854b1a3e0d3c0318591038d01be2548c2900c601bc6bc40c187561b5c3db843b0b8d02ce2c590dd05aa031483e83b90496171a052c58b1d7e2e3c29680a5244a0c74193921d223e1732052c52d0b1602cc29680a50b163afc5c7832701ae030427e40d7814a14b400d83270fde162c75f8b8f21ba035c030861f03aa1edc2e48e0503761f8c1b487dd0d09035e19380c1841a29b2052c58b1d7e2e3c296801b21ba1bd404184a901660c9c0529225063a487404c85c902ce1774490851681670c9c22040a58b16029427e8d5b095502962c383270b6618a403080d7014a0a8c2e48d050b22350c0598d311a7a34a469780c10d11035e66083b901ae3b34315c7b70b9118a6193861f03ae017c0a1461f87720836766820c8c37163c1af836883d707ac4224441971e11042f285e722560a8c2e6445d92f625e43ee91a088b70bfc22d845d0c3610841528bec8c374b8c5ff45ed8e96173e37885aa8b73090c37145ad879a2b8217fc2ff1741034673691fd01a2120c3bc8299059d16ae7b48a948103220c040459d95222a1c53d83cf24b516561cb92d28127024c4ef458f93c6176c5454589930a294a25dc8cb11920f3c25d45578036140e5378502871f27741c788fe8aa30e341c2890a8a930e341c588da8a83078c530452d80362f04296854106be29722a0cbc1131614b600d835506b225fa283d209130e25ea282c35914a1140e4c5835512fd029e12380a689f32a548b58aa881032a54557808114b9136e26d890089eb13d41c6838b11c513d64ec838f11f513b6276838d0716209a276c849071e20a2272c4db11d20e2c48044db871e136a26ec1170d09136e1c689de89b3325408044d583de4d5490e83b889a30a7414a44bb919e462c46644ad8b1e3a342e3407380e61edc170445fa5b624a4155444b8bae17644f544418b92171c15180a9225510b651e85231455104e4b4852312c902c605889ca882310bc055436d86da271a202cb4d166e2d4420e8b3e8803234c46888cd083a232a1fbc9b3234226fa1ecc41f0b990f1e4fc85db15d10e862f9866b1efe1bcc2f685fd0bfe13145764395921a14b21b8c5d715d10896112880486db175c4d8436992da176c4d843678a36233a180c3011495) (q (ReplayFast.packedGroup 6 0xee40a4835921ce1d2c29b86f10e0a0fb493e8465083e1b041aa85d687db0c4c3cf8dff085e119424585ca875f1e347ba93b5075d0bee02480e709d20bea16cc69306aa0b6217dd0e701031d2c37885f109f1012643b80870102062c0a4819100d600542b48e7106b214dc965804907720e4c512878d075e0bec32b80470c521d9c87387510db21d2c35985691ce21a142cf83ed0832106c1bb83d30aa6247a1d0d24102dd0126873874b0d1a005418189810d0a1554024408190ee039c0438015074202041dc839316163c04257846d08ca061c3b3852f27b2431232bcfdb04f9020604380150ad239c41ac80810aab39b449e879e874315a429b808701ce00542fd86090e961bc41d083b916163c0458384af08da061c28b85f10bad0e8627985690242039c04380151ce20d6411f9231130202041d0855502b6051413d826f1b06382c6fe8fa71b2515560a290970f3e3a4413d826f013e4ce46da8e631bb6155458643598a0e16242fd8359234102062fd86090e9615a47388087002a17c404043598fba0d644f345f18de20d54228885684bb05bc0c68ed10c8609722f3c0bf1f11168e0ea81cd062a43f414c80ab085e251c5798777232e0fa2176c2ed0ef9154618a83b88a933dd487e42a1a32e1724150802288231edc20845398bca179c3db869900ea14e4939816e8a7301d41f49108882317242e3829f082113d62a68f6f276113a621a805303de04b2272ca6b14ca0724534438f8042086a1b8c93b0ec90bf63cd82e0857b0dc42fa8569132a253c1c2873484cb2ea429c8bc882ef29ac20b8a62810f021c064c5a30ad214da043c01b04ca0bf41aa8ab9010e4ae415e80c90bf6439c34291170e961d4c1e687050e3221dc5578907155227840bb8a9e85fb021c32b8551057b09942b485d115720d542f842658036021c13282bd06aa4ae487386850e9239ac2748116857b09941aa80870bb2278c274876d0e9a439a132c265010e17d417e865705790bf613282fd08be0b6217ed0e70ea61c640438b1105b2140c5848917159641dc18a91e106e90af6342854908be0bf2064c6bb010e24e406482650036439c3a587490e0a39ac22f82bd06aa1a4c342838f09ca13d425a868288bf0a7408386e2857b17d436640c9810e006c87380c90e9239ac376835509d105960a786728193439c3a580870bf606c4064835515f21a4c7bf40c983620b6448792f2810f006c281845f003615a413282bd00ae021c1aa8ab902f247542fd85f521ce445c3a58749079a21dc4838aaf101639ac26689e10cce04dc54f831526363dda043c265057a117c2b480570cfa18443934057a0ba418402b81651d26032404345898b120d549d5445f88be1aee35d835500362ae42fd856914ae2a5235dc95f0cfb15a42f8801b0aa317ec33e8f7e88bf099415e801b0dfe0d542b986bb0aa217ec8738f7f08be1d2a37fc265057a15442fa895f0d9b0b642a4c01b0bf6439c7bf874b0a92139447993bd13a10af62b4801b0dfe0d5436691d5014a184415e46cd84ca1bfc1aa801b0d9a29c237fc01b05fa1bfc393c5690be217ec5698f7e8dff099421a85150a5e3bdc2ee85c68ddb006c17e86ed14ba245c57b80f121ce1d2c34f86f1067a15dc28046ed92be1a1215ec5fb21ce3dfc15e87488dd3454c26084508d9b0e5c13a8ef88d832c2481f8af68d7717642a889e280af015c76346af8f3624c2356c1f119711a6e21a93d1003a04b2349c5d913c5199e33381170e691a26308860f14f2443c5474683a71201bc8804551886a02221c7c38f071a0e3c1c588e685fb154417e467d948e297232bc9150a4e195a1b3caef0a4e0d9a33dc67b0a3614844a8467b97da149c4a446698cd2146c29088e88cd328d429388e68ccf28f429388ee89d3241c5548aaf06e64e242748a708caf146c48941739272241c5548a95155e45ac299867302e615722ebcaa90bae2a5215eca71057a4ae2132c56904c9175e1e9918a84cb09942eb835515d1055e0ab916084cb175c132464d9fca08722ebc537030207c42fd85d707a20a42324c41f2201191e20f82890b99114e37690e6863f0d7c55a418188a60c9c2298181063e09121c4c8fb0712299231bc35f10c51586543835f135906060c0802708a60c7c1b681c70aaf06bc342454b93860d7c557450593860d7c8ff436d8c7e0d7c1b644578a0a0d7c1aa898288a706042ab42fd949a0e24479419b86c2066a0c0c181035e009c00d89cc8303060400d802708a60bf455a445388a60c540138181129a1a148738d850e9248bc8c991ab08ae14b611a827c88a717ec0138181129a02347bf41818302114c31b809088a70604229838d12a224d41c690e70ea61c643a886d90e961b8438f84171255114e00d8a8b21ce1d2c0c0801b0c6e14b2132c01b151506060c085a3035e009c29b422583f23a7a0c0c6cd21ce1d2c35982650302009c2f986850bae02346c28935062a464c16786ff05120a6c1b092010a96066c0a4814f1ab608943998100880b0d8444c4265803623e400d85ed0d090606013826503020da40d7801b06aa27a456b436980362ad20c0c265004e0da40c082fd871a25520c0c36904ca24bc0138685011a361417e922f062a464c03582cf080a0a24873874b0ea6199c35986f10e3247641c983b9037215842298b910302) (ReplayFast.packedGroup 6 0xb541678e2300ee3e7412a8cd304ce0c1c6fe82dd04721afc71c848d018113ae13f82fd0ad2471c08784f310390bf602e821b03020bf427583b30442007c87183dd064e1b3c0b681370a8e06dc3bc842b88560fec1e544eb85fa356c16a82cf00ee13ac1dc871d026e438a275c3a307521b5c246825e85fb010c17e421b8ad209fc194821a89d3123405544bf83a64a440818f9d0279033e7ce805f019e11b2155c35f0bd109fe02e81af047e0c546ad827f046a0c9c9bb82b9069e07c402c83a9097e1e0c15684f3041a37f41558e0b15e21ce225fc31500ba0ae411a834f072601649bb81f11ab606bc09f820d0bf6182431d874917ca47cc5ff44bb867e1be2241c3b51b6910062b483eb07ea392a13fc22d040609fa1eac78304721cca17ed2f104721ed205cc483012a1dd202ec0b900b907ae0f5836306c225fa179d1eb0b91072e2b480730302074c1b68e9f0bf60bf431d80e7066e2ae48fe81cb05e50bf62b4836d21ce1d2c38f857b0bde1bc474f84c51535072e0e5818b0f6e057c17e42f38ad20db4873874b0e3e15ec2f785810e9239ac38286f1005a3a7c54d83d5098a158419b86831509041e219841d020d09962d4835f0ae502c6058835f23a9047e74f84bb06be0e3420040b98172006c0d78569046a047c17982650146110610183271ae20eac19582b087830dd410181ac877f042487142f38172047c1798375846a028a179c0b90ad20bcc107c3150166080c6b883a906561c7410782c707fa1dc431884eb07821a1c0ea908a85e7080c08f8569035b0c9c6b883ab06561c7475c82c707fa067c7b78630823f15a41938235062a08c46ad834f06560ca40d682b121020b3c08f825f056b13d416342b18df20b1c1fe86311ede1a1c36781d500ee0efa0d6c569062a356c09f83eb06520cac1188327035a083c8fe82cf0156097c9c682c6841f1be416383fd0c620f2c1079406835b0c546ad813f06520cac118801b030209e437c810f058e04f41fe81d704820f2a09fc23109e21b2c15883ff015502e605c81ad00f204fc00d856909f60c5491790fd04b7080c04082bd03a30c9c8e68d70835b04fc00d81af035a13ec0e8836109750746254856907d6096c0318e42835b02e40d78569046a35c41c9930b07ce0f144e4413f817206b403c81d1062a29b40e993cb245e13cc1d19099031a080c09f824b97b60cfc01141d184f609e484041ad817215a418a80b314da0ea41d18235065606b40e891fd059e083412f41d189e6074c98e41ad94da0e8c1d48103033a110410684d307ce0ca412f83c5028e0b3ca038630833b040c0e840b9803606bc0d680b9046a0c9c1368d710ad2067412580a50bc60d848ea424b84964eea136c4fb0337010c38e40b9835a0d0c0c0826d04f20c9c05c819a841b1edc9dd419b8036066c0c081f1035e067417940b980360c5411f82ad0ad213ec15a87e50a8e37ec7108cd105b602e47588304835b0c54106832706560dd40d684e9040612fc08f893889d30c9c18a8235059e1b441a744bf803606bc1018279021e029408f813d0ba206e42fd822309622ffa0d6c4f3046a0cac6ad801b277606b43db81d7021e04f21bac20d064e2b1c33d83151ab608d4195841b064e2b1c00d81af0ad20d3c1c980a50ba21cac5aa8bf506ea2ffa20dd3bb0f6e2b8c22586f885e7106c74f420d830209b4193801b035e0bcc2b48d8504190bce18a8d5b035e4eec2ee87b703ae0bcc3ea448b9232484c23341ad846a0cac00d80590f6e043c0d644579e9e11920d6c141035a0d3a225c10707ba10cc20ec2c908d50996873874b09760d84132889b083a229a0cec57306c2246c0ce8832885f1a7c38f85f50afa0cf425f8740833715a40cd85ec8837006c1224419862a48bc8fe82cf0796062421c8cc10dae0ee2208c6e307ba10cc23243ed80f249a484c43af8f6e4ec2121c24304250dfe219802286b34a0c548429185220a8217dd28315b22a4216cc01b0091032692381128093032402442bd80f2168c9374049809221da040c0430e8d012602480870ad2074c04082bd02063b7c84585fb027a182402f874b062a1c7c1dc8f75059e07c426983cd254216042e68d84857b020425d808106aa17ec57b837f15d10206024808703a6140c03c818d062a15242a8404990ee021c02487a905f6021c02482d903a6112c04082bd07720c4c18d8483005a439c342874b06b212ea15ec049057a0bec04383930b720124225802d21ce1a143a587491cd60d6449f86f10b3a4b4c344408180920af417d80870bf6182431e80e70dc6090c0404359866e17c217dc0870092005415ed0e909760d5415e42d98a0e162420e8456809321dc02480870206074c948818b00ea0b641d782d90092021c9488569260e190c3d042d98092021c08185fb05b24aac304874b0e3e445c2c08ab906aa4a62171c0a9085e0d643f34049810e01240e988768093021c17182fb20c60122148c15d01ee062a024c2d900920f342b485370bf6439c148874b01020ce42e742fb85c601242b4821307d10b8e04385691ce201241e685fb222e26047bf8ab906aa26d2024c877010e012417d82e30322062c03a83af82b21042171c2fb010e012407b82a10bba0bcc37183b908660b8c2324359885e122c23242fb809213a42b4808700920b6417d818b075e))))) (q (q (q (ReplayFast.packedGroup 6 0x2abc28d8aa882d706bc87382250e9503ce01d802f035e05ac079868513c600ec0178327109905ae193804b035e00ec0e592b302d5072e1b0838b0d0a225c202851f116105e6123871c80af08e455c404b807600bc0d7804b03960c9c0d886850d3605e415f836100ad05e60d790e70e961cbc1128ab902f2469420f9041051a29c20e5c04b007600bc0d783270396087442d836113c50876873874b044a2ae4112896114e20a34359872f2082107c28c814906f105de27d805d86520202025c03b005e06bc19390e70e961d443a9871f0dc21b6438c804b0d0a024c02e884d13ae274c20b828a80bb439c3a987190ea21b643a586e10e3e0e2c1c381770f2d012e0d790e70e961cbc2fd802f064e00ec07982250096071402e8ab9051a41042278a8a838b0c9c38e843d0f4103ce079836113be14944eb40f390aa1494427404b94d61494531403b803600bc01d80f30095036e0fc8072811b0d9c1af92b880af236429389de807700ec02581af21ce1d2c01785d90c1a1a4c515856b07a6071201dc569005e047c025803b024206bc02b832721ce1d2c38285d90c1a036c2ec856904a20b5c5189359146d015e025802f0ad2087404680571ce108760178569023e00ec0a081f5846a228a0a0c10102ce007c38e40db91d223743c588e50f0e036a025c04b007600bc0d7814112721a1419381b0828306bc2fd802f064e0ca40d886850ae605040fc81f512a214ac51341f58a4611e20a0c92f0c760cec21a812c809700bc01d81af0096050495c84dc82830c9c0d790e70e9606c497982250cd1012e017803b00960c9c0d781b10d0a2b2447c404b835e439c3a5802f0bea0894333403b807600bc02580f38bb21a4c1af896c80e717d4350404b8076074c01781af009617ec873874b0e3e1bc4382807302821a1407981f513ba27640e489de83eb06bc01790e70e961c7c37885fb02821a14079870503a60e1c19384e481e70d7c1c580f312c905064d282fb0c221c7c1af915308a20fdc260934080e706bc873874b009600ec017832700e61a143ee835f02d6276409dd10f0f2d036e87387530e321d2473585fb1eee14d436a83990962156c866928480e70c9c0d785fb009600ec0e9802f0ad201cc06d845d143207d455c805322ae084c29c8e051145036e0d790e70e961c7c017835f0826454c22884c11371012e25f803b809600bc0d785fb0076183c30685d90d2628ac873874b038a15dc2b8842e807717ec025802f035e439c3a5803b064e036c3428797221e169c10d850914c9036e11883270ad2025417d802d134a1c7c0e981af08a2454c0fc80e7079a18ec53a82cd153a01641d582e301550256118832901b603dc011821d012a0c6c11640db8652074c53a814102760874121403b809608fc090803b01b503ce19a83372221036e0d7868521ce1d2437d874b0bf605c40178343064e024c0b585a720e60f5c12a836513b61aa477485350c96036c0794255870a0cdc7748a0282d72584342403b835e074c025802f007626942798ae706b2439c3a5845101ce050201dc04b005e10b402581af0bf6074c11f8171024200bc1a184f30aca09541b2803b0d5619c454a852314f602140b542558c2206bc87387491cd61d2c346871f0bf6074c0fc845122a618ec07384c1032201ac16082c305120c0c0298a6d1772421c5e340b1846a02c2121c2311cda24f42aa80ab045b0164296404b82e2048401781af1dba17ec87387491cd6012c30685d904a215ac51887b30f5e0e6c7bb85350daa12c476182eb0945012e01781d30bf6040c76e81af21ce1d2c3a4871f1cd6012c12187a9045a007419384d3059a0f341c98ecd222e15e43b3844d145e28ea121c1d3009606bc873874b02063b74166822507261da43b3404b83a6040c0c592911dba15a4269815f0c8614543ec807f0652012a116c10303a6062c025822d11460c9c0b742398bb221e2112c71f08a24a7c8a9421b8bb20e2c11241cb84861c720e2c71f0de2130c26485ef22a1047e08f83291261047e76e862f0301043e831801481633ddc1c9834e80bb18243a5871f222e454c55c403b8ad20f3488b8ab904860fa2017c01b005e02c401781eb005e017401d82ad0f6208d411f81af068635c427b8e231bfa0b6c1148f670d2e3e64241403b857206bc3d8864509f609b401d40cf86560efc38e40b1862a07aa01dc03b0952018c72e402f80ba00bc0d7832906561c74163895904c500be10d827f00ba02c40e9817102420ab40d780cf021e13cc08f8079005d047e2798400805f36d46ed8d17076600bc9438e38821f09fc2b481af00ba02c410d80cf14da42041d184f307d6072c3638e22819f074c081819d23b902c613f805d038a0f540588181019e0c64195810f023e1de41ff8597092e13ba08fc1cf23b9033e1938d5b05aa0b3c03b87830d7e12348ed40b184fe15a402e81c507aa09940d781f1238e043c0678319058a3a44193813d0162073c31540cf84fe15a402e81c507aa471c087811f071e0fa40f882651ab6033c0eb823906520d3c193865b0476097c24686be847306bc1d183a909d202c2067c0cf027902c62b480b11d3e0aac2a0890515ca0e2208fc1f104ca06bc2b4836d023d071613f805d035e0bf4275818109e608e418c83b304421c3c02f81c48473376c09082ad1ab6) (ReplayFast.packedGroup 6 0x46f47e341478a8e2e4c254819d09f6396a084c7a11d1a3952068c31b0f3e1edc9a3402f805e1c748718225067d00be6b885f50ad207f439f86b107560e4c193802f038a083c068402f820204940a485dd005e0ddc5a389731671012e01580250212012c0a3415f86fa35c20a3c04d007e48cc0a380d79cda24f406b80ab0752090a06bc01b1da2075403a815f01ad090e2aa893d0772075425782430a320614234424388621c720a3c03f1ae20eac02e8125846a167c74e82430a2901769b7849709221452025c0250096092201dc569013601742b48235003618bc127803a813708d400d83130652020401dc03b05e21c741fe87fa8097042412a802b003600942b4804b050e026c09283c10f610496012929d06ae15a419387ad1fb60d0436d81f9028e0a3469381251a9d026e27d84550fb2078479581a4809705dc025807927921c72025c01b1fb615541938235065209f40408fcf1d2e3cac0c6809b02be012a12ac025044d082610484cd1fca0f143ba425180363f6c11a825104fa3cac851859e84a308d4736831b06261e7c14a8772821300ac01281090ad2006c01f9233009a084e15e832704260fa40cd4109804a00ac08442499806146c5fc42438926153a113cc030a4a2eda084c5690212089c116c71d044b0ff42198224844f4b0c49b81c506ea083e10787b0821308d4194832b003613ec26684cf0e3a04243b88043078a4b0c3c8859f154a17942a7422587ba0f2a10ec4d301fa0c5a0abc433128d03ce0fc8156805703cc01541db871a25720e5c7c114e60e3449140f3804a0c9c00d808596b20e1455d405980b227941c38a7280b30e2c1c28a0c80a32a045978a17125a07e4078847c80970bbc01182c707fa0142015c025005601641938235114615a40428bd500362aec60180f316b2012c03d81fd069202544ae8c950a0241843778bf90e06059204ac315046a0cac4518d7106520c9c84082b10f05021611a801b2466013401f8095048611043c14059810a00940158569065600cc0e58c03004a2f5400d8569157603cc02c83490095072e18a804d007e074c03c908109760642042c02b004a048411f834306d61aac33886a70c9e006c2fa856909e601ec5ea80850e7e19ac73586fb0de6072c8fb83d300962a820e5cb8116e63ddc73c84b30a6a180489184e0810b04842b4852b009a148c0e98ab1147e02140fc862f1b2d00ce25483eb09e600ca0e0c7bf0da9067e0f88ae28337442417182491d8d03ce43a8bd481273a7432c846a80b308d42918be927763b042ee83c30ddd012e2fa830b06720852019c153033a390a015c033004a048411f834306d61a9c794804b0056016418a8d5b01f6039c11a832701262b2420d894b01e604e40cd40f38ad20d2400d824502d5016618a8d5b047e0d0c11a832701261364254819d044900ae01980250096067c02c832701262b244a58d71075200ac11a856900f6039c07981c102d604e4266416b846a006c15c816b04f9070695f81c081e7006c1e683dd01e6015a0e0c48b0b3e3a745a28466833f01640b3c327027f084c38e4059809600cc0128093038212a40ce81ca806701640128121047e0d0c1b586a71e521aa433c804b043a0c5409f815121c60ab411f8343046a0cac56486f90046151c5c981db044e34b40198dbe827f356c11f83430952067411a8327027e0cac0b3819f044b151c5c98df71c3a0b6c114419f833e27b210ec03b009600940ce84a9046a0c9c0e5832b114605440b381008437417421a87d91d261d3a02cc151046a228c9dd87b703ae016409e41cb824208fc1a1836b0d4e3ca411a8327114606ec5c985471bee4e047dc82271c66381c0ed8ecc838308d419388a309b106766018b13171505ae2d081f1151201cc55c41478ac607e430691a50db6107c146857f23f504ee82e915700a641843ec81b3000903ce2d092ba81270ca436583fd0dc9015e39b856900ae0c32025c5690206012c0ce81d3062a4f2c0c58cc114da0e8c1d480ab09a64d347f283e717b6198c0a38497027a0b848e682cf1d1e07942cd404b82061ea401dd0e30e3900be1bb8b4e804b006c017804b0d2600bc01d804b0ad20d84012404b81260c9c07981af21ce1d2c025802f0276276488789d48277439c3a58685070e04ec53240f381262abc049804b0e51024e025803b005e06bc1b0809301e6086c42888530d0a0cdc22940f3934a07e42fd90e70c761d2c3a48a9d0e3e1c142288e6b22a615ec26085ef113e1a0c4504093809600ec01781af064e024c10d884d0d09024e1b0802f01262144291885481270d840d781f901262284873874b0e3e1ba2049c02f035e148c29288950bf618ec4528435065204b2025c093009600ec01781af01e64ae40b581cb0382277446c85fb0a6606f425841cb89b61a120e0c04b012606bc017803b01e64ae4510868482d713b434240f386c213b40b580f30cd21a120b5c9511162148434240f38436146c29388308127012c01d802f035e03cc04989e306c2214c42a851b0a661a14761884d0936104400a409381e6012c01781af21ce1d4c38c816b01260054208849b15522abc28d8ef4812700ec025816b035e439c3a987190e9239ac3a5802f0686072c34285090126218453487b90f7a4e2483b90cd0a660704244876705d640aa0e5c04b02d6)) (q (ReplayFast.packedGroup 6 0x1692015c527029e14349ac85dd0e1a1adc9b34025804a2aec19380a7005600cc02681d3000e00942b4806b0c1e07f41a489cf18062f545ac8079213207dc0c680e7067a052434e87030d6219cc1bc87a517f101ae053802b006601340e98007004a01ac919803f01b601e484c81f701ce022c2918b4f0f86129c35185630e4601cc600408b9682022c25386a30ac61c8c5e980738b020f34884406b814e00ac019804d004a074c00389cf16b207dc1c28ea300e648ac066404da796040c00380250ad2134c2d88fe5033a12a498a8d3f06723762019c007004a15a4035804d03fa0d244e78c0312ba2f548f7832703ee2d6423e869d0e0605940198bf8809b0c9c012806b009a001c0e589cf23de07dc039406b804a00ac0538007016a0d1403540b58ad2183c0fe8349139e0c9c0fb8ac716b225746018bf9029e14cc05a869d067a039c0a885b10a8e37746ca91c702d902d6381861d1f1a17743578be880d7009403581db016901ae003802503ee273a015c0251576033c05380d3005600940e98007100215a403d80d100d603ae601852317a9036e4e28523137501ae54485f500e61ae4751866b0eb2039c34786f30e16300c6058bd5019a06440e4806b17f21e9433f40d1804a15a403d8a3f145a148c06840d3819e009406d804d000e034a06dcd012581034e400856900f647bc03940d18346285a067c02515760c9c00380a7097e034c0128059000e033c06d80590ad201ec06840db8db60d5c079895c81a7001c05384bf004a016400380d3019d035e4ae850b17f1034e2b4807b01a2252c49b822d0435034606d929f0471033e400856900f60d0405ac073253e3a8a053c0a7004a01da053c007004a273a051d15515e60f3420f868a81430e3423d407795760d74461407195620d7445c406585d63c8202ec077015501463948aae80970ca4399402f849a12a2003c01b004a2aec0038385004a0c9c5ac402b804a4a02003c051000e00bc025802b004a15a402e831501660d24193806503e202845ea85f50cd61c8488680e70036085413983cd00e24ebc077889c80e301e4069894700e2063c05483a0814307c42fa866b1da6006c050808b0bea19ac76987590dee006c185916b067a0f349d780711555022e54b847d1681019618a908100c901c687e80792102251c0f38ac5031d01760288007005e012c015801b004a01c402e8bd480e300542b48e710bea19ac76987590dee006c06880711cf2022a050c01b06560432045c56900ca13248b583d316f6035c5b94071952e2d043d18a2c80a300bc00d802b022200940768051055a0c5427e8235047e0d0c6958d3105b608a47b386971f3201c46914051800e00bc025802b004a0c9c00d84fd01da0444028821f0f5a34ba003c02f005600942b4800700cb13f40a983eb033a12a47214007800e00bc015801b0ad20af40b3405da74a2aea003c02f0056006c0128111000e03b402e815f20c100ce830905d03663252003c02f003600ac088803300960094076800700bb13f402ac19d095234f2003c01b01da0c9c088800709fa348c195809b00a20c541948cc1056901462fa856900f619ac1858ed307a60142003c01b01da044426b85b3047e3ab411a84fd242a34f4695832b00ba0ab405187390c8a1be46978c3307760ff4164800700aa34e202ec32706561f7c6908065046a34ac75692151a7a06e400d823f0bea15a403d866b1da6034487c81a108ea35c41a183ab0762076469880ad016900ce012802f0ad200cc015802f0116017400d85690425022e012802b005e13dc00d80ed022201c4691809b128a012c04581fd0141026e4548bcb037a250a045c02b005e009427b801b01da04440388d23128a0174025905d01364e34045409b8ad20ee418a807b01422f52038c3b51ae10176017802b09ee012c01285f50ad201742a38b93013636cc0a3807100360af403d87590dee1c0438580a711522eec094860109c1029e1f78169025e22d204dc05d172617d42b481470372168c03d810880bb13dc00d811101da151c5c98d4080af0dac7998f2c805f0c9c017403b848e438a017c02f009600ac012803b00ae006c06740578ad20d2402e805700360c541ba81f10f62168413c8a8902d62ae446080eb12b5015e11a8057003605e42694057803615a41e6864d00ae16843c7405d828e006c053815f15e900ee017802b00ba15a40bb809b007643f4840820303a1020627d8080835b0b4416a81e70181032e1a783b923b60614168405d83ea00bc012804b0ad20d242fa866b0e4200ac02e8147033a032c18a83750f6207c413c85a1151205ac60088c1025e42aa065cd7106520cac10c83b5031a0b1c757807e80bb15a41a4805d041209443d883750b4207c454481ed176a0f445c4405d824a01746b8402f805600bc19380ca821343e460140d1956228fc0fc87c281970cac19482ef04da089437c8374805f07d419381c5005e00ac01280cb028e0ca42b480d106ea06b43d840d182121e848de8e8d09dd032e012802b009600bc0e28147046a03440fe83b903b2032c142827d0b4207c475c85b509a50716017832702161c72017c04b004a15a40178d7107460ea41d581c5076a0cac0b783290e3a1a640c582ef04ba112c1fd8418838b0094015804b1ae20eac017823506560ca40a382c70a9a) (q (ReplayFast.packedGroup 6 0x2b60e385f3015a00c41af90e70e2e1d2c1228734815b071c2f984bd21ce139c3a581e30d3e1cd419e8716811b072c0ce92df126e300c79885f9157501f600382a90652001c050807d015a00942a38055064e048405a84cb02721b9426f85852592033c0688223076606dc1a787790b2611bc1e5841f095202342a380b301a6332c6d78e450fa2393a069c2450bf6152c7bf8609054a1fcc403874a81a3151c1a183b907260d3411184a901a21d9c0ce40d1999637dc6d78e1d0e7a35ea067c42b00ba0c4412c80f280bb33041dc81ad0752017205ad24f0e3902b62d980250a8e048402a82ad0e3a266c957862102ea041c1e584a90872134c09c80b11146167c056877909722e4c3b4847f06be006408a80310e72099c64b40b18b220d3417940ad895202b4157819c815b332c6fb8e451c9e47046bd407d800e009405081cf03ae04dc058906f00fa02d40568220816b028409b924f000d02ce254819d199639147278407171502c610687b70476171c09a871c815f082c2c540ad876206b2050c0d1000d01c62828070811b02344a540958fca2e4a003c055000e034c06d4055804a0034050800700aa02b40588edd012a0fac3e684a9035e08fc01282ad062a074c536839317f6204c4078b83175e3be43b380af0736127c29d8e1105be368a058c095014206040f88007129a02b40d78055064e012c2ca86850c7e2e0c5e68955015e0ef204ac055004a025402a80ad065224c400380a1035e009418a8d5b04620c9c2ca8bfb156a2d445e6895501e2035c8738bf10e9624f434f80ab033e0cf2056c0cf0143009400680da80e742040134055804a00340508055004a001c0398bfb17c22e0c5d78c090a4a127c18a8a6d0bfa1eec1c9908e80e7001c050894d17f62e0c5d78c090f76127c03940a180aa00940508079062a074c536922f213206341d1820301ee092a050c02500aa001c18a8d5b01420c9c0568bf117f62f3455a895501ae2d42056c3270281028601280552476001c0508327158e02b40588bfa815b2f8c4ab8b5306921af45f940a1862a356c11a832b08350156012800d00aa00940038315016602846b88393015a06bc77c87670bba04943f240ad97622ff45f1819d0a4a1892050c025062a13ec02a90fd04b6420202ac025015a02d427b81110142084401380ed00a90286003923b019e085c5fe8be312ae2adc45e85350141033e00387aa816b02b401280b50422483c01384fb028e11543ec807c816b02b427d8512815b09b40128315055a003408884f7047e001c1a188351a6208d46b88d2b07560b6c1148f670d2e0c147cc80ad2291029e1ae8a8a81371e9c30c408b89ee04440768d411cf2078404d8d2280e301c44e2406b846e22ba012c08b004a033c053811f021212f40358523009615b2035c0250116029c08f8109019e0c9c00380b50252159c035861a8253029c01283270f2e155a08fc3630285042631b883c819f009404580a7019e12f2079d05f07c6194c23640cf814e009404580f30a4615b400380250116033c05a40f3814e00940458109035e03cc193879681e717f40798a148213267c1af8a76816b26dc4d1408b811602d2079c535157e1d9c77b84b11d86176c1758489017e11dc3f587ed0dd502d600380251705029e5c58025804a029c2a580a7000e022c5fd40a7804a06bc07990e70e9607ac05385f3064e02d4084811f0e6a012c094411f8bbe0d7c0a989e28213009407980a703d60c9c00380d300d611c401340b58fba25841af89e280d706bc40b810900d60d3c19483931d9a02d2084cd630b0a249483d40f38116029c01281af000e290c55a85fb06c20e2c45d8327065208c408f82a3179a46847388d71072602d699385c8814f00940d78007014e034c07984f3021204a405a813b1fbe009a094c523102a0d7c54a4109835e17ec30487530e321d2c378854704462b9c1f88e630ab602d40ba8e530212100c17f40b58bf618243a98629016a3dfa084ce530806249472440f3800e009405380cf01a70c7c4e340a7804a08d405885af014d02c60d785fb0c121d24735800701622f8205ac0b51dd615bc51840b58baa2f442b78be4804b300c55d85f9004a03cc0038c0900ee292c1c581f301a604241938b59009604a40e984d5025e4bf4605828d219e02d473a412f80a61734180841f064504a65ea8a4b071617e44ae91ef02a211f42de8bb70d4a0f34309804f25f9034e0038c090a46089c0698bd482132fa4525838b000e30242fc812f01a604a206bc0f101ad009612480f3047e2aec03b8a4b17f217e4299838b004a2f5433b8bb7064e042409f92fc81af059476c916a804b009455d8bf90a6617e40dd8be9096e12fc4ae832716b200ac97e80d682a7175455c41518bb605ea097c5f914962fa40978bd5071615bc3b787590daa09d497e412f8bf2292c5f4838b025306741808f24821312d412b40f381e6273a07fc2eb207103ce04580da81df1bbc20f8e6b20e2171a06dc0071811034e11f8fdf20bd034627d82a8819f3f7c066d05f004d02d61c9830314d90136218804c814f26842c2408b8b5e4bec11a859b092a022c451879e811708d42d7832b0b36262418e4073835e3b0a035ce0501fd013670b8ff10a29001e00d80068067211c4e288d71dda26f2012c7571ab5001e01280070ad2) (ReplayFast.packedGroup 6 0x374202bcc5f20aa311200bc01700ae02c402380b31889015e0528c80808f11cc7868f2f07f1005e7b280b7000600a40e180170ce23e2c7a98d571aa63e946aa403d892602ac3fb81b3011e01fc2c38456803300440e983150636124c3cf81b3028a023c3ff90148023074c0908315063608fc247879f036a06cc047800b08c20044023814500ae09c40458047273a0a4c00c80f50cbe00f202bc1d3091e1e7c0088047028a06cc0478461062a0c6c005807f0626161402b805d00ce4e740a6405d9c0a01742e2829080cf123c3cf81b3036a0e0c18a831b011e002c008858500ae08d40334057808e006c7ed82828023074c247879f036606d40c580e7011e118418a831b001601fc00d8193083e05c4002801100ae09ec74881390b1a027c05ccb1f00922c5a05ac40f0115015e18a817103a6107c247879f032606d40d9831b011e01fc00584610316039c0028011024208fc02b80a50166310461e8c390d8a3c8c78640b38166314c62d8c571e1a0b9c33840b3815a3c346358dc118d102966478ca918923704630405783a6123c3cf831502e2107c0c981b50366006c18d808f00fe002c230818b01ce00140088121047e02946478ca918923184640834b04ee015c2c280490cc102960b880b104ee0292058cc7f18f230ec62a85e718cd029614185850c5d004622481211df609bc13885870022320461d8c5518ce00de0568f0c802300446668ca9189200dc65a401180223c3463b8c6b18da30e401bc3470aea2c5a008c6711e8200446568c4f18c6037c81140118ce21b247a0803718b630dc62e90230022466a01bc66f0cba19c4364852f015a310c01b840f233615d400880a4815b19bc32e86711e82037c32a815509ae029e27f8546814b0f6c369815481430754055409587c64c1a046c00d0b5e4b143d4408b8116006c53f408b9716001440f407d896e14f4808407393820a742c584d100a64f1a038c315042201ca031c20b004501860f480e50ee1017e1cb862480bb0054153405b87ba0f2c1fe930a80ab17dc1f9404b80f2129483793c10f9d00d61c585f90d4100c63a587490e0a39ac341402d886a013c83189470335009620a8409194d001e24b8fc6800b006c0168007004a00d401880050b0e1e0c38e83fd09de156402d861f069a29b201ac0550096457c02a8025000a00b4018871d07fa0f2c277805b091e00d43bc843d01aa29b202dcd5b03660b2c047404b800e00b40028031004a01542c18a090b060f3476e8a7501ce012c1f2802707fa067491984ef0a5e300c2ad87150de213245ea404b87be42041d9822080630094003803124ee00b42c2804b1336022a025d24d0e3900c60128055005a001c002805b015e457c030805d095200c402584fd0656332408680231a7a0ff409881ab0119012e0128005000e00b402a805b22be0174057832709a603f401183fd0796017c736821d00961de4031859f09724dbc16881890771018e11d91db127602e202fc05f1146167c0b78491032a1edc221405f847613bc4068eaf048202c2018c07100c60674018811e80bb01e48aa8947005e121418c81d500ba49bc225871c80b7001c0028025005a160c02d899b171e022a02dd05f07da0edc8404035879613bc247854c8063018c24f80a7006100b60038005006a13cc01681d300b6161c2c289a103ca051202dc02d000e0014012805500b63e7402f8f870746074c16a81ad0322082c747858302ea03dc18b8d0a80bf29b418c805e80b7001401a84f3267600b2025c0af00460fec21b83ca805b00d42798007000a009402a804b0952016c0168061024e0694046402d80aa01840128005000e00d4025805b095213cc0b88343005a0ecc0d280631b5a386c6bc8cc904c23e2c00183ac805b01540128007000a00d402585a1005a016c279817100fa056c1958a2880fb0ee425483430ef206941a7846f00c6164c2c88dad1c6235e46648e5f0d2a02dc7c582eb00123c82016c4a909e602542a3802d19a2396c099806280b7001c002802500aa00d402584a909e6075402d807d0b0a3afc08681271a3e0236084889280fb001c00281cd006a01540ea81b9004a012c19385a1005a0ed41db834f020208ec2c880cb030a02ac21d87f8805b01c404a8147005a1a42025c07924de01e40ea83b72102082c1958925005e21aa01ac007000a028408180b48067493405e806a800b0094003804b006a01dc01a80330096001c02a802500fa0014444808d1f3a079402f8e9105a20cac1a780c100460b1c1fe82051d5d023638e83fd0e1e0f2c277813d091e073c0eb8779111a1afc39240058dea3afc19383e50ee20ff427780050b061e0c13185590476079424b9313027a356c0eb80aa800b3afc3b8858703be282409e81cf03ae0314002876280fb012c03e8032811713f475f80ba806b00cc025800700aa01f449283270e3a0ff438786cf0856116c277805f006a153203ec4fd12c501de5c780ae8067012c02a84f30066128402a881c80d749dc011403383d601c4035853501161bc438a80770065012e003807d00961c74123924e80fb001c02a807d10221c741938ac91336042c92784d91112039c1d592d103e2023405681c709560292056c4a9039624dc0ce92df016602b460940b38cd63b4c19e8aba815b185460a408d811a071c0568ec30a95)))) (q (q (ReplayFast.packedGroup 6 0xc4014406f926200ea018c121003600c2034c12100cb00fc1a9835b00362aea02bc0051172178400d886880ab0aec19e40518036012a027c7b72095012e00282d90b8100fe00d8005007e21dc52f403f807a0d8401f403d800a21f2018c0050c664844002803c805b07c42d64029800a18cc437867510fd004602789e3005a29c40258a9500522aa428e80510be6001452e8397219e2ae455785fb0062004490c8608809f01740068050805b012c5578051005a2ae454a8029155212d40028a5d0bfe013c3a5876b0c124b241e685ab0dde1c0c341404f800a29742ff804b155e01440168ab900522aa454a86f10b560f3496480310c1100b62f985b301222abc0028a5d0bfe18243a5802d13c600544058906805b012c2d98091000a29742ff86090ea61c643a587050de2140c014805100e205ca014c04f005a00a438b809100962a5455791a10bfe001452e404f805200b4028802700ca18a2016c0510052009c032805100962a540148a8b0a52163c4f1804f153e12cc02a802d0d0901564b084ad022d013e4f180290b1e012c54a8a8b155e013c29785430a8a0014281879f00aa25842dc811680ab17ec294805523c21ff2027c05100962a540148a8b13c62abc013804f000a140c10380c9120e0544045404f92c2415c08b404d8112082c197843d004500b690c90788053013421a805100a600b41ef871d0a321b8c0f78028809b0244028844900962a543e387cb009e015c4838573155e0c9c52e8069153e01340b1875e80d3439c3a987190e9239ac7bb853525da47e42b7839d073e3b0c86681be80cf0a5c1d28382809b1b8c1ef89110862013425290251765015e019810e809f2ae4028804b152a29c40028a5d009e00cc4f190f1155d013e538800514ba024455c804b0ae609148738685072e1d2c2138ef8806312d4018404b80a2013c025818100ae0196108805c80af015c02ec0050a05015e045804b120e013c54589e300da020c02b8aaf093e12a42d78d1280af013c0258181120e2abc54585f3035e021c55a92c9079a29fc986849f042244144f1404b80722ad402780050096140c00687a8809f013c028c0391569013e1f18aaf00ca015c0278aa900a20172032c0950095015e8378ab9120e015c02eca9f102e012a02bcaaf0a4e0f8c96485f30bfa18243a5875310161c644f193c100a22aa429a8eed0ab621b424d89110dc901462fe83e325921e4c92b849b083e3b22025c00510ed012625a8308808f1b0c2a34041800a2b3c075801b06aa014201fc005163d00e60028048806f090431c8af2806b47bc55d4033806600d42c1894722aa121490a8079006a426421180e100c612940198583128e108c8aa848504b243f42578041077100d60d49081076e426421180e10b160f7c0f78022806700d403c9277249a00cc37192da80674934035803321320384211403380660edc87e40338066263c85d81d5249a01ac01a82c5006e02a417b82f5152600e4223804b065613f404f898a807b18cc4e74039895e2bca01bc6e3243d00d62df8035006e426421180e1007206a42c5829b05c900e62c1815700c500de1db81d5039a420487e85830532251c3c09154806b01e4962803324de0edc0ea81cd21fa1edc1d786bf0b3100ce0e98032805303941984025896e1a0200cc603072e094a00bc533241601bc311401198564b4a004c28907b2143a001c00508490006004827b002209c42d0800106260c6c0e9808b034e14bc18a801b00060acc1e68019004a3b743b9813d01ce167c2ee85af1dee005a012ca75020613ca00ccda918e6102c6d640098032074c04581a70002000c0048025081a102463840259b4e1054637401983a6022c0d38001000604ac63b8db504de3a4409c83b31b3a36646a58d250932367a001c0030031005e801807b007e005c014855d0e2a1bc42648a97004a28b2014cab1147e009619a8034802f43e41858bca8003000413d800984de166c001ce9104f60c4c18d81a700220c5401e40018766022c0d3812102e208fc00b846f0926125c0048039016e00940cc81c31eca19c43368001000600a47a0871b05d6408c0238d7e804b002401c8017092e124c0e9808b034e004409081710466060c09e810309e6135c02b81971abe102c6ae4009802e125c249846f03a60c4c04581a700220c540908171027a051434a810309e6135c0048ccf198a32a402e806905d6061c5948f2080131a5405f8037032e3c34338866d1e82046c08e80090e3600941a38232804b0ba41758025191209c40ff4037988e3144620806900c9005e0e983130636022c0d38011024205c418a823f0fee02ac0c981b30032051434a84f309ae005c01b805700ba02fc786866d00ce311c07f8c4080cf19c47a0811d015a0d1c62d405d99523124630849d20aa325c1b7879480af08fc7b280b7000600a40e186710cda3d043a180471abe03fc6bb4047881610546a982771ae500de11980371eca02dc00181c30ce2011c7a0840b204635d2023cd7f015a363a01bcccf18a200dc632401783a60c4c18d80ab028a1fdc04584f309ae069c00883150366023c03f84650032064c0908171047e4b443d0836f0dc60eec1ef862f002e09c402b804700ba312482a8c6080bb3d9420680291bb1015e02b8f6500ba00a46e6405d9e1a19c47b184150fe2) (ReplayFast.packedGroup 6 0x860278065017200bc09680ff00420c9c04a40218a66008400185630bea019a017c04f016600ba032c29d00ca0e0a027c0ff065a008400185f50292001402780b90ac601c40408533012a037c301807c810300c49e5808080fb12d476b90d280e302e428d8533012a019e301810f0842404403e84b5022600c406f404f82b20a7449d804e8093146c024403780ce065406680610482123c0c68765247e0e0a017c0790036108c0c78067032a023c0e98037158200bc1978071021902ce14e807921fa0ecc17640778a6603fa010c0210256055403b848f019901de0958067032a02ac3b280e1065e0cb41c182c9019a1dc42c540218066048c01989c10172055c01080a700622704019852f0172043c06f8057017a1c240594021938202e401980770062001400684a90246047408784211cb2050409f815b0152008411e80be82b712440a041578842043a03bc03300ee0c9c0198123138202e40ad83cd02ae043a0adc1230952003405c810f01be108402b8e4102b607740a0415b884218b47208141092202fa0abc42101661b7c38180ff2416037a0aac12b00c1054e3818e6b01fe044c0a5841f0e76171a026c0ff009a412a048c4b3098d00b6016809082a31ad406c40b7816e000a0a6c56300720c920a5c0ff1cce044a0a3c149019904b628d851f0215007609e812d019a01ac00e9350828b038c882408b8806022a0a1c4ff0a99050627f8442827f13fc22240cd8a32033209ec435019904ee0b180cc826f10f40664135886e0332099c431019904c62a180cc825f1514066412b82c2033203ec60100f904a61f083ca81f3148c0e0401f8bf2007c60840f5820e149c07f404d8bba0132075c533051d032607580f9029603d2037c02100dd007e00f80c880e7007c0394085803e021201ec01f0079049e00f8226806b007c01a4059803e0162092c01f23dd048e00f819c8243007c180411f803e085a03dc01f00f5011600f8044823b007c95e411b803e0d2208ac01f1041044e00f8be88223007c5cd410f803e2eda085c01f1755042600f8952820f007c4ae4103803e2712080c01f147d03fe00f8c0281fb007c5ac40f9803e266207bc01f146503d600f89bc81e7007c4f240ed803e2422075c01f1319037e00f8bd481bb007c96f40d3803600cc9e5804a8197007c97e40b9803e302a04ac01f163d024e00f8a4a805b17e43358ed3061600b419e4091803e302406b830a811b14bc043d05d0199007e002801e80e30f74371406b8a2a0332030c5170199015e1e7808a80a739fc7d48622809b12dc36a876b0e0a1924044402982920a2404790fc804f024c2438bb2803f007c06d801b009a014c01480270082015c00883550d0a00342af40278036014c0138057a59e2ae2013c01b004e0d54008402780a6009c02680db0bf6003400d801f0052157c7bf80871622025450f40298c5201c4008838d1439009e02980db0036013401382110052005408b801b009a036c02980270052084400a8a1b1166007c34240298036036c029804d00c2007c013821100d622cc034808d0d0a286c3d48057005221ea046c0690bfe0d547bf886d0f52286a035c06913ce06c41aa87a910d90186029804d01b6009c10888b3003e006c02086290d09014e00d804d003e036c0458a590bf618243a48e6b0e961bc4008835516220f34030804115ee014c99a8501019a0cdc48b868500e2419c1e3406180220d5458880870be6032c1f187a913f22ba450d811700c1007e06d801b009a17cc04585a10122437496480d504220f34008835513f20e2c588801f0a36014c57b8819011a2ba4030c0df1439014e345918b083e1bbc2e38e6b02f9000e00d8002809b013400d83550171013616c8368803f033406e801f22ae014c075806a803f03740269277001a16142c380ed003e3afc07980d30a2a018428b40d39fde1ffc01880d281e7037400692770b0a03b400f871d124d03b60118771022600149c68281008d037606d80ed01ba4abc95380f310760352079c0ed01ba161c95780f30b0a1b8c030822a81e7161c07680dd255e1b8c1158e9d0876145c2cd8269214a03e2076c587249a10d4371822a81bb41ec37e85cd01ba1462075c5c51421038e1e8808a81c3073491340cd97f2033400d8aa881bf176c24f910524321a1201cc0390e0d036e02e80b081af0f4c04540498a66012206ac069007d03160628640801314843588703029e002490040d3899e13349cb80e30ee103463ab8650819f006c008405d803608fc02e823f00e5033600292f88197084406640bf8792167a01fc03f017e230a039c01100e602c2051c5f71ff1012602480a30e2a413a064ca8d121201b44f240c5800a209400d87cb06aa1f6a060c5f5056d01963f4829d06e101461bf846480633b74018801b1dba012e0258065118500c60068030807b0d2496f803325f900a6028801b017e030401e80050052003442540c18bf616cc04891e4807b1acc06080d90079030600285f310160ab42d980bf1056005443840bf86aa006c43640b1803602c2059c51f016502f628e900c8023004455d40bb8bca4ec205bc56903d902ce2e98acc816301744e740498de21c1402440ad8232191c09140a5872e3bc2039c00506a22c7a026c04d00e501ae926806a813f158c1924087800a18d2018c01b0053)) (q (ReplayFast.packedGroup 6 0x1bdc00981131cf20c8401a401381be17dc020800901fe1cfc381800b005a001404a8603002614cc25a920b083e022402980b88027002c016804101be17dc00486130d4a000400381f10036004401a833c801703f406f800b020e03fc2fb804100121cfc38181650e6a1dac30986b7000a004c04a400b81fa010400580df0bee002430986b7002e01e40028095270e00a47b9401781fa005c0028044802f037c2fb800901fe002c02583970c060064015400b800a002400d80df021e14a40088023001603fc15685f70e6a1dac30986b7012a180c00b801301fa014400381f1005d004e7b9801d0851002e06f810f0a5217dc00487590dee008c00d801100ae004c07e8005012a180c30986b7072e4e1c04b800a8027000401681070026044a011c01b021e037c0118003001217dc29486b90e460fd43ac86f7245a0042011c0b900ba006c058800d0022037c2fb8009021e14a43ac86f70c261adc0498005006602540f880d9004600ba019c09301be043c294800515c202541e680d901fa00b47608112805704f42e385cd0bba0a2404d40218e2202e200ec1490a5e0182004c0090242017408f800d0161004e07880908013002400185d10172037c03d80d70036004400980fd0042041c1de86ad00e5004e00480030ba202e403d80ff0036004406f80d70c1a183c0098107009201e409e84690936012c07f83970c06023484740138a020ef4377800500e607c43588095062a4c649c340098056041c06f80130c1a183c00d8011006a00cc0168093019603f400e84b5029e0024332869d00aa05fa019c01b001a01ca015c0230066000406f803d01fe00ac29980652416107c115858b079a462c3778e6b00b50196385876f00b710a4025c005012900ae09e87a08047000407e40138026044c01180fd007a041c06f84b301fe02e42ea80930c16001404a86050642004401a8e7909c61bbc0f887030c4e001c2db91008047004c05c85d50126044c2df803d01fe037c01a8e790dde001473585110129004e08980df004603fc015813d0b8e177400983cd01f1004e09e85c70b9a0be42c5804b08d637840008012805703fc089853101be1834279805b079a16140ba81530e26156c045802a80b7044c76081530ddd00ae08e80a71ca5008e019811308be16fc08380fd0022019407f802b027a1734066805b01ca008a032c0af041601da02dc3df083a42c2027c10b0246051201bc69d0e06052a013ce9d08ca009c254402f820e043c06f8035071a29040514007800e04ec1d38383053a02e4144832100220cb4a1a802101ea033420f87710b1600dc00140078dc6001c1909193017200440178003059e008407a82890702033420f803780d2477a003c327062a1de409a800700d500b6000802c802f12d400b8e7a805b033c00780df024a0ccc08b80f500e600b400280950c0603fc00780df019e049407a80cb006e12d429986d301de1312025c13d08c900de0908087027a04bc09880651e11003e027800e8063027c05c400fa0b2001404a801b006200dc00785a100b602e402584cf0086039c371826b0bba005407e86030d3a0e5c87b405b80b600c4049405b803600dc00184cf01ce181c008404b954e016a018c037001e169401b800f0b42006c02580670062133c26680430f6a03ec37c822f240e01dc18783950b3100c600d8011006203d401b8003001e168418a810f020e0e3406086a5067a07c4932406781ce133a007c0d513c2019c007807d04060f3400d84f1006203d40f8803700061ed403a80711d4501f627884cf00ce00dc00d838f03d21b92037c0f3220a03b2033c03700ce006c02589e1079a3b7403780f50006003c498807701721cdc371824480ef0a6c16984630b99003e01b801b00963b7407a89e1079a000c007807b00723a8a033c0d513c2006c76e807500e2019a03ac037023d01c60088069871a041a033cedd01ea0f3401b80030e6e02e49a68fe5000a3a8c19893c70071016e8e78037806e013e27880d4806f133c06a803701f627841f08063006e27842c1810501f60f844be8822806f006c017cbc100e50056007800300720cf4008400f80b2005408b400781521b740034001800200bc02740018042048401b802f01be014400080cf02920e2c03b800e805f006c00a8021005e0e449a4905e805f008401f40178eb21c2c00b40158042005402880030bb217d401780cf071600dc07f81530a361cfa01fc0690f5200fa017c01b00963b740108015005e014400185d90bea037c00080cf02920e2c02d841f00cb0e042e6402f825600ba02dc51d244101460108092802f17ac00b404f800203fc0108015000a05740a480370a66037c04a86730c061c2c3b786170bba0a8201bc12b009d002e049801107164352000c021002a000404e800b0176442a005c1d301a90006010801500ca00dc0c6800108c2002c061804f00ea10fc1e480990286107c0c580e709de04743698201007e1ea406f400b865a002c03f832f00a10006010801500ca00dc0c5818d009e019c0a1809906420e9c03f86e3065e016c08680d100020ee2033c067004200541bd85cc80cf008400a8065006e063403380c70771019e010801500ca00dc0558765036d019614f93b50705013e0108015005f00bc3714037839a0282017c13701990086010812b006d) (q (ReplayFast.packedGroup 5 0x6c008800b01fe025428d837301d6029400681b90292108c083400b8002001400d8059000e000c07f85f9012a006401783510161001e00080fc8007000400d8009000e016400580f5002a004c05c80cb0022005c1e683e3029a000a00bc0f50012004c06585f90c261a9426980e7067a07c482f800303f2024a00ac00b01ea000400d800700b2048425481230106007c00e400b800e002401f8009001e4c2c1e680010036001c00283e30006004c05c80fd0126025401c8150800f006c00a800b000d005607a812701a60022003c001000a0024003800d002a004c08d40158012003c83793c1271e009c27d81330dc90036004800f024603fc07e811300be0252003c001000a006c00885f9000e000c006802c800f006c00885f9000e048c00e40078012001c009c0bb002d001e00d80110bf2000439f872d0c261adc3358005001202e42b1857f03e207dc0158315059e0a242e180fd083e051c9004001800a006c004800f000203d400a80110042117c0098023004a001c03581f10fb23a4c76484650006046c1e68030804b02e400485f9000203d4014905f0006046c2b1866b0012003c0898025012900a6004800f023a02e400080f503e20cb40138003023600c454480ff016a3cc2013c009001e0f8c837938f004e13ec09486e48047002400080150042117c009801b00220ab407a836f001e107c74e86e30776010c01d90e30266039c09c811d0d2a008c82f81f1006e0cf2011c0b90bf2000c08d80230e7e39fc0fd872d01d1008e05c85f90012000c08d85632559008600d800b0042005400d80110bf2412c2ee8089001200049e3800f022603fc087804d12e604dc08f832f00c5008600980dd0172006c00a80110bf2000407a8009001e184c335873f0d4a1c84381811300423b8c087402180360044004800703e20cf4073807309a600341e680b6803b002400781131e4a03fa00ac01b01b600bc010923b0002045c07a86130d4a00740738014803b007400490e30dc5007601080db0002006c0178003247603d408b8033024600a4011801d01c6041c01c80ac8067006c91d80030202013c084402981ea00240078f2501ed008606d8009072200bc11f801b0002045c07a800f000a14fc08980ff022a00440498095020e043c29a85f91782188c2ee81f1023200a4010402f801204841c8807a805b0174015c009001e0324081402980da1d643118f5b02321204373839f0b76031422c402381ea0074071803103f201ba00ec009001e0444792810a802f003c09e8047010d002600480138036002e0088085071a0e2c02881068013002c00080ff0082037c2fb80090eb2) (ReplayFast.packedGroup 0 0x4800f0226001c0018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33559 : (runProg 6 (evenMask 217) (s33559,get4 s33559 0) p33559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h44 h56 h63 h64 h66 h69 h75 h89 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4637 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z5225,Z887,Z887⟩,⟨(R Z1813 u100 100),(R (R Z5848 u112 112) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7660,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z297 u69 69),Z4816,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1019,(R (R Z5361 u100 100) u124 124),Z1019,Z1019⟩,⟨(R u7 Z1996 7),Z6801,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3501⟩,⟨⟨Z478,(R Z4945 u112 112),Z478,Z478⟩,⟨Z1177,(R (R Z5478 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2304,(R Z6942 u44 44),Z2304,Z2304⟩,Z3722⟩,⟨⟨Z678,(R Z5090 u100 100),Z678,Z678⟩,⟨(R u89 Z1490 89),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨Z2586,(R (R Z7287 u44 44) u75 75),Z2586,Z2586⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4721 u56 56) u120 120) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5265 u56 56) u120 120),Z917,Z917⟩,⟨Z1879,Z6724,Z1879,Z1879⟩,⟨Z3319,(R Z7727 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),(R Z4861 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,(R Z5388 u124 124),Z1067,Z1067⟩,⟨Z2045,(R Z6835 u44 44),Z2045,Z2045⟩,Z3566⟩,⟨⟨Z546,(R (R Z4976 u56 56) u120 120),Z546,Z546⟩,⟨(R u121 (R u89 Z1268 89) 121),(R Z5521 u100 100),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R u62 Z2358 62),(R Z7064 u44 44),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3778⟩,⟨⟨(R u7 Z720 7),(R (R Z5131 u100 100) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u32 32),(R (R Z5729 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2666,Z7461,Z2666,Z2666⟩,Z4134⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z5299,Z971,Z971⟩,⟨(R Z1920 u69 69),(R Z6755 u75 75),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3384,Z7803,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),(R Z4899 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1101,Z5421,Z1101,Z1101⟩,⟨Z2154,Z6866,Z2154,Z2154⟩,Z3611⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5018 u56 56) u120 120),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5549 u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2423,(R Z7167 u44 44),Z2423,Z2423⟩,Z3835⟩,⟨⟨Z776,(R Z5170 u124 124),Z776,Z776⟩,⟨(R u1 Z1675 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2741 u61 61),Z7499,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4278⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4785,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u28 Z987 28),(R Z5328 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z6774,Z1954,Z1954⟩,⟨Z3446,Z7847,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5455,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6889,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3672⟩,⟨⟨Z635,Z5059,Z635,Z635⟩,⟨(R u28 Z1410 28),(R (R Z5661 u100 100) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z7261 u44 44) u75 75),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3877⟩,⟨⟨(R u1 Z823 1),Z5204,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5804 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u63 Z2840 63),Z7586,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4665 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z5231,Z895,Z895⟩,⟨Z1824,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1824,Z1824⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7682 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4838 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6809,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3519⟩,⟨⟨(R Z487 u66 66),(R Z4950 u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5485 u56 56) u120 120),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2316 u61 61),Z6977,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3738⟩,⟨⟨Z689,Z5098,Z689,Z689⟩,⟨(R u62 Z1510 62),(R (R Z5703 u100 100) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7373 u44 44),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u51 51),Z5273,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1897,(R Z6731 u75 75),Z1897,Z1897⟩,⟨Z3326,Z7777,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R Z4866 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),(R (R Z5394 u56 56) u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6851,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3582⟩,⟨⟨(R u28 Z552 28),(R Z4996 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 (R u89 Z1276 89) 121),(R (R Z5525 u100 100) u112 112),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R u62 Z2365 62),(R Z7091 u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3795⟩,⟨⟨Z728,(R (R Z5136 u100 100) u124 124),Z728,Z728⟩,⟨(R u96 Z1584 96),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2686,(R Z7470 u44 44),Z2686,Z2686⟩,(R (R Z4178 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,Z4768,Z159,Z159⟩,⟨(R u28 Z975 28),(R Z5308 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,(R Z6759 u75 75),Z1924,Z1924⟩,⟨Z3390,(R Z7812 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),(R Z4909 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z5427,Z1108,Z1108⟩,⟨(R Z2162 u44 44),(R Z6874 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3635⟩,⟨⟨Z599,(R (R Z5033 u56 56) u120 120),Z599,Z599⟩,⟨(R u28 Z1349 28),(R Z5559 u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2449 u112 112),(R Z7199 u75 75),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3858⟩,⟨⟨(R Z784 u32 32),(R Z5181 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z7518 u44 44),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4792 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,Z5332,Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),Z6780,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3454⟩,⟨⟨Z450,(R Z4930 u112 112),Z450,Z450⟩,⟨(R u7 Z1148 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),Z6894,(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,Z3679⟩,⟨⟨(R Z647 u69 69),(R Z5066 u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R (R Z5669 u56 56) u100 100) u120 120),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2560,(R (R Z7268 u44 44) u75 75),Z2560,Z2560⟩,Z3881⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R Z5210 u100 100),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R (R Z5814 u56 56) u120 120) u124 124),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7608 u44 44),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4497 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4682 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,(R (R Z5251 u100 100) u112 112),Z903,Z903⟩,⟨Z1831,Z6081,Z1831,Z1831⟩,⟨(R u62 Z3193 62),Z7707,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4846 u56 56) u100 100) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5375 u112 112),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z6814 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3534⟩,⟨⟨(R Z492 u66 66),Z4957,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u96 Z1210 96),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2321 u61 61),(R Z7027 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3756⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5104,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1521 u32 32),Z5711,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u115 Z2646 115),(R Z7392 u44 44),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4743,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z948,(R (R Z5282 u56 56) u120 120),Z948,Z948⟩,⟨Z1902,Z6743,Z1902,Z1902⟩,⟨Z3353,(R Z7787 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R Z4876 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1078,(R (R Z5401 u112 112) u124 124),Z1078,Z1078⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6856,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3589⟩,⟨⟨(R u28 Z560 28),(R Z5005 u112 112),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u89 Z1282 89),Z5533,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨Z2402,(R Z7124 u44 44),Z2402,Z2402⟩,Z3805⟩,⟨⟨(R u71 Z745 71),(R (R Z5145 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1640 96),(R Z5741 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7481,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,Z4774,Z163,Z163⟩,⟨(R u28 Z979 28),Z5316,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1931,(R Z6763 u75 75),Z1931,Z1931⟩,⟨Z3424,Z7825,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z368 71),(R Z4914 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5445 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z6878 u44 44),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3647⟩,⟨⟨Z615,(R (R (R Z5039 u56 56) u112 112) u120 120),Z615,Z615⟩,⟨(R u28 Z1396 28),(R (R Z5574 u56 56) u120 120),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2453 u127 127),(R Z7206 u75 75),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3862⟩,⟨⟨Z795,Z5193,Z795,Z795⟩,⟨Z1724,(R (R Z5783 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u62 Z2777 62),Z7550,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z269,Z4799,Z269,Z269⟩,⟨Z1003,(R (R Z5337 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u7 Z1981 7),Z6788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3471⟩,⟨⟨Z459,(R Z4935 u124 124),Z459,Z459⟩,⟨(R u71 Z1163 71),(R Z5466 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2272,Z6898,Z2272,Z2272⟩,Z3708⟩,⟨⟨Z652,Z5073,Z652,Z652⟩,⟨Z1455,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1455,Z1455⟩,⟨Z2566,(R Z7275 u75 75),Z2566,Z2566⟩,Z3978⟩,⟨⟨Z864,Z5214,Z864,Z864⟩,⟨Z1787,(R (R Z5825 u56 56) u120 120),Z1787,Z1787⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u61 61),Z7618,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩,(R (R Z4541 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4687 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u66 66),Z5258,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1842 u44 44),Z6717,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7714 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4852 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,Z5382,Z1053,Z1053⟩,⟨Z2024,(R Z6825 u44 44),Z2024,Z2024⟩,Z3550⟩,⟨⟨Z514,(R Z4964 u124 124),Z514,Z514⟩,⟨(R u96 Z1222 96),(R Z5497 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7038 u75 75),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R Z5113 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1568 63),(R (R Z5722 u56 56) u120 120),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R u115 (R Z2661 u113 113) 115) u123 123),Z7409,(R (R u115 (R Z2661 u113 113) 115) u123 123),(R (R u115 (R Z2661 u113 113) 115) u123 123)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z958 115),(R Z5290 u124 124),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1909,(R Z6749 u75 75),Z1909,Z1909⟩,⟨Z3372,(R Z7792 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4887 u112 112) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R Z5412 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z6860,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3602⟩,⟨⟨Z587,Z5013,Z587,Z587⟩,⟨(R u28 Z1302 28),(R Z5540 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2409 63),(R Z7154 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3824⟩,⟨⟨Z758,(R (R Z5154 u56 56) u120 120),Z758,Z758⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5757,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2731,Z7494,Z2731,Z2731⟩,Z4257⟩⟩,⟨⟨⟨Z184,Z4780,Z184,Z184⟩,⟨Z983,(R Z5320 u112 112),Z983,Z983⟩,⟨Z1948,Z6767,Z1948,Z1948⟩,⟨Z3430,Z7834,Z3430,Z3430⟩⟩,⟨⟨Z387,Z4921,Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z5450 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6885,Z2204,Z2204⟩,Z3656⟩,⟨⟨Z628,(R (R Z5051 u56 56) u120 120),Z628,Z628⟩,⟨(R u28 Z1403 28),(R (R (R Z5584 u56 56) u120 120) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2469,(R (R Z7223 u44 44) u75 75),Z2469,Z2469⟩,Z3873⟩,⟨⟨(R Z806 u112 112),Z5198,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1735,(R (R Z5793 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u62 Z2790 62),Z7559,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,Z4807,Z293,Z293⟩,⟨Z1012,(R Z5355 u100 100),Z1012,Z1012⟩,⟨(R u7 Z1990 7),Z6793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3489⟩,⟨⟨Z469,Z4941,Z469,Z469⟩,⟨(R u71 Z1171 71),Z5473,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6911 u75 75),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3715⟩,⟨⟨Z657,Z5078,Z657,Z657⟩,⟨(R (R Z1472 u25 25) u61 61),(R (R (R Z5684 u56 56) u100 100) u120 120),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2581,(R (R Z7283 u44 44) u75 75),Z2581,Z2581⟩,(R Z4002 u100 100)⟩,⟨⟨Z882,(R (R Z5219 u56 56) u120 120),Z882,Z882⟩,⟨(R Z1791 u51 51),(R (R (R Z5835 u56 56) u120 120) u124 124),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7625,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4639 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z891,Z5226,Z891,Z891⟩,⟨Z1819,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z1819,Z1819⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7662,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4820,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1020 u92 92),Z5363,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1997 7),(R Z6802 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3503⟩,⟨⟨Z479,Z4946,Z479,Z479⟩,⟨Z1182,(R Z5479 u124 124),Z1182,Z1182⟩,⟨Z2308,Z6954,Z2308,Z2308⟩,Z3733⟩,⟨⟨Z679,Z5091,Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2602,(R (R Z7288 u44 44) u75 75),Z2602,Z2602⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z4722 u56 56) u120 120) u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z938,(R Z5266 u124 124),Z938,Z938⟩,⟨Z1885,Z6725,Z1885,Z1885⟩,⟨Z3321,(R Z7728 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),Z4862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u69 69),(R Z5390 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2048,Z6837,Z2048,Z2048⟩,Z3568⟩,⟨⟨Z547,(R Z4977 u124 124),Z547,Z547⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z5522 u100 100),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u62 Z2360 62),(R Z7078 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R Z5132 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1580 96),(R Z5730 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2680,Z7463,Z2680,Z2680⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4761 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z5300 u56 56) u120 120),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1921 u69 69),(R Z6756 u75 75),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z3385,(R Z7808 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4901 u56 56) u120 120) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1102,Z5422,Z1102,Z1102⟩,⟨(R Z2157 u44 44),Z6867,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3613⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5019 u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1341,Z5551,Z1341,Z1341⟩,⟨Z2438,(R Z7194 u75 75),Z2438,Z2438⟩,Z3837⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5175 u56 56) u112 112) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1678 1),(R Z5766 u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2744 u61 61),Z7507,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4282⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4787 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z988 28),Z5329,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1957,Z6777,Z1957,Z1957⟩,⟨Z3447,(R Z7849 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4927,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u7 Z1143 7),Z5456,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2214 u44 44),Z6890,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3674⟩,⟨⟨Z641,(R Z5061 u100 100),Z641,Z641⟩,⟨(R u28 Z1414 28),(R Z5664 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u57 Z2512 57),(R Z7265 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3878⟩,⟨⟨(R u1 Z827 1),(R (R Z5205 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,(R Z5805 u124 124),Z1755,Z1755⟩,⟨(R (R Z2848 u51 51) u56 56),(R Z7601 u44 44),(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩,(R Z4414 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4666 u112 112) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5232 u56 56) u120 120),Z897,Z897⟩,⟨Z1825,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1825,Z1825⟩,⟨(R u62 Z3188 62),(R Z7683 u44 44),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4839 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1028,(R (R Z5370 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u71 Z2013 71),Z6810,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3521⟩,⟨⟨(R Z488 u66 66),Z4952,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5486 u124 124),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2318 u61 61),(R Z6978 u44 44),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3739⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5099 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7379 u44 44),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4736,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u51 51),(R (R Z5274 u56 56) u120 120),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1898,Z6733,Z1898,Z1898⟩,⟨Z3328,(R Z7778 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4868,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1075 u69 69),(R Z5395 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6852 u44 44),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3583⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5526 u100 100),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R u62 Z2367 62),(R Z7103 u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3799⟩,⟨⟨(R u71 Z733 71),Z5138,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1585 96),(R (R Z5736 u112 112) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2689 u51 51) u56 56),Z7472,(R (R Z2689 u51 51) u56 56),(R (R Z2689 u51 51) u56 56)⟩,(R (R Z4179 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,Z4769,Z160,Z160⟩,⟨Z976,(R (R (R Z5310 u56 56) u120 120) u124 124),Z976,Z976⟩,⟨Z1925,(R (R Z6760 u44 44) u75 75),Z1925,Z1925⟩,⟨Z3413,(R Z7813 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),Z4910,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R (R Z5428 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2177,Z6875,Z2177,Z2177⟩,Z3642⟩,⟨⟨Z602,(R Z5034 u124 124),Z602,Z602⟩,⟨Z1358,(R Z5566 u112 112),Z1358,Z1358⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7200 u75 75),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3859⟩,⟨⟨Z785,(R (R Z5187 u56 56) u120 120),Z785,Z785⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5772 u112 112) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7539,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z4793,Z247,Z247⟩,⟨Z999,(R Z5333 u112 112),Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),Z6784,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3467⟩,⟨⟨Z452,Z4931,Z452,Z452⟩,⟨(R u7 Z1149 7),(R Z5462 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),Z6895,(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,Z3689⟩,⟨⟨(R Z649 u69 69),Z5069,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5670 u100 100) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2561,(R Z7270 u75 75),Z2561,Z2561⟩,Z3882⟩,⟨⟨(R u65 Z849 65),Z5211,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5819 u112 112),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u57 Z2939 57),Z7613,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4501 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4683 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,(R Z5254 u100 100),Z905,Z905⟩,⟨Z1834,Z6581,Z1834,Z1834⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7708 u44 44),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4847 u100 100) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,Z5376,Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6816,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3545⟩,⟨⟨Z500,Z4958,Z500,Z500⟩,⟨(R u96 Z1213 96),(R (R Z5492 u112 112) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2336,Z7029,Z2336,Z2336⟩,Z3758⟩,⟨⟨Z705,Z5109,Z705,Z705⟩,⟨Z1553,Z5713,Z1553,Z1553⟩,⟨(R u115 Z2649 115),(R Z7393 u44 44),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4744 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u115 Z950 115),(R Z5283 u124 124),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1903,(R Z6744 u44 44),Z1903,Z1903⟩,⟨Z3355,Z7788,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4880 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5404,Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6857,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3591⟩,⟨⟨(R u28 Z563 28),Z5006,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,(R Z5535 u112 112),Z1288,Z1288⟩,⟨(R u63 Z2404 63),Z7145,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3806⟩,⟨⟨(R u71 Z746 71),Z5149,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5747 u56 56) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2719,(R Z7483 u44 44),Z2719,Z2719⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,Z4776,Z164,Z164⟩,⟨Z980,Z5317,Z980,Z980⟩,⟨Z1936,Z6764,Z1936,Z1936⟩,⟨Z3425,(R Z7827 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z369 71),Z4915,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5446 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z6879 u44 44),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3649⟩,⟨⟨Z620,(R (R Z5040 u112 112) u124 124),Z620,Z620⟩,⟨(R u28 Z1397 28),(R Z5575 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2456,(R Z7208 u75 75),Z2456,Z2456⟩,Z3863⟩,⟨⟨(R u96 Z796 96),Z5194,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1726,(R Z5784 u124 124),Z1726,Z1726⟩,⟨(R u62 Z2780 62),Z7552,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4330⟩⟩,⟨⟨⟨Z287,(R Z4801 u100 100),Z287,Z287⟩,⟨Z1006,(R Z5338 u124 124),Z1006,Z1006⟩,⟨(R u7 Z1984 7),(R Z6789 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3472⟩,⟨⟨Z461,Z4937,Z461,Z461⟩,⟨(R u71 Z1165 71),Z5467,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6899,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3710⟩,⟨⟨Z653,Z5074,Z653,Z653⟩,⟨Z1461,(R (R Z5678 u100 100) u124 124),Z1461,Z1461⟩,⟨Z2572,(R Z7276 u75 75),Z2572,Z2572⟩,Z3982⟩,⟨⟨Z875,(R Z5215 u112 112),Z875,Z875⟩,⟨(R Z1788 u51 51),(R Z5826 u124 124),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7619 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4713 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u66 66),(R Z5261 u112 112),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z1843 u44 44),Z6719,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7723 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4856 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z5383 u112 112),Z1056,Z1056⟩,⟨Z2030,Z6831,Z2030,Z2030⟩,Z3551⟩,⟨⟨Z515,Z4969,Z515,Z515⟩,⟨(R u96 Z1225 96),(R (R Z5503 u56 56) u120 120),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 Z2351 62),(R Z7046 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R Z5127 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1569 63),(R Z5723 u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R u115 (R Z2663 u113 113) 115) u123 123),(R Z7419 u44 44),(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R u115 (R Z2663 u113 113) 115) u123 123)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z961 115),(R Z5294 u112 112),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1911,(R Z6750 u75 75),Z1911,Z1911⟩,⟨Z3375,Z7798,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4891 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1095,(R (R (R Z5415 u56 56) u120 120) u124 124),Z1095,Z1095⟩,⟨(R u57 Z2102 57),Z6861,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3606⟩,⟨⟨Z590,(R Z5014 u112 112),Z590,Z590⟩,⟨Z1305,Z5543,Z1305,Z1305⟩,⟨(R u63 Z2411 63),Z7158,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3825⟩,⟨⟨Z762,(R Z5155 u124 124),Z762,Z762⟩,⟨Z1659,(R Z5759 u124 124),Z1659,Z1659⟩,⟨Z2735,Z7496,Z2735,Z2735⟩,Z4258⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4781 u56 56) u120 120),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u28 Z984 28),Z5321,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1949,Z6770,Z1949,Z1949⟩,⟨Z3441,(R Z7843 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),Z4922,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,Z3663⟩,⟨⟨Z629,(R Z5052 u124 124),Z629,Z629⟩,⟨(R u28 Z1404 28),(R Z5655 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7224 u75 75),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3874⟩,⟨⟨Z811,Z5199,Z811,Z811⟩,⟨Z1738,(R Z5794 u124 124),Z1738,Z1738⟩,⟨(R u62 Z2792 62),(R Z7562 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4809,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1015,(R (R Z5356 u100 100) u112 112),Z1015,Z1015⟩,⟨(R u7 Z1992 7),Z6794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3493⟩,⟨⟨Z470,Z4942,Z470,Z470⟩,⟨(R u71 Z1172 71),(R Z5474 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6912 u75 75),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3716⟩,⟨⟨Z663,(R Z5081 u112 112),Z663,Z663⟩,⟨(R u89 Z1484 89),(R (R Z5685 u100 100) u124 124),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨Z2582,(R Z7284 u75 75),Z2582,Z2582⟩,Z4014⟩,⟨⟨Z884,(R Z5220 u124 124),Z884,Z884⟩,⟨(R u115 Z1803 115),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7627 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4610 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4642 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,(R Z5228 u112 112),Z892,Z892⟩,⟨Z1821,(R (R Z5857 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u57 Z3034 57),Z7668,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4822,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1021 u92 92),Z5365,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2007 71),Z6804,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3505⟩,⟨⟨Z482,Z4948,Z482,Z482⟩,⟨(R Z1203 u32 32),(R Z5481 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2310,(R Z6955 u44 44),Z2310,Z2310⟩,Z3735⟩,⟨⟨Z680,Z5092,Z680,Z680⟩,⟨(R u62 Z1507 62),(R (R Z5696 u100 100) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z7303 u44 44),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u51 51),Z5269,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1894,Z6726,Z1894,Z1894⟩,⟨Z3322,Z7769,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),Z4864,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u69 69),Z5391,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2053 u56 56),Z6848,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3570⟩,⟨⟨(R u28 Z549 28),(R Z4992 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),(R Z5523 u100 100),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u62 Z2362 62),Z7080,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3782⟩,⟨⟨(R u7 Z723 7),(R Z5134 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1581 96),(R Z5732 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2681,(R Z7464 u44 44),Z2681,Z2681⟩,Z4150⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4765 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z5301 u124 124),Z973,Z973⟩,⟨(R Z1922 u69 69),(R Z6757 u75 75),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3386,Z7809,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z362 71),Z4904,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R Z5424 u112 112),Z1103,Z1103⟩,⟨(R Z2159 u44 44),Z6869,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3620⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5027 u124 124),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1346 28),Z5555,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2440,(R Z7197 u75 75),Z2440,Z2440⟩,Z3840⟩,⟨⟨(R Z781 u32 32),(R (R Z5176 u112 112) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1689 65),(R Z5768 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,(R Z7508 u44 44),Z2761,Z2761⟩,Z4290⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,Z5330,Z989,Z989⟩,⟨(R (R Z1971 u110 110) u118 118),Z6778,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3451⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4928,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u7 Z1145 7),(R Z5457 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,Z6892,Z2220,Z2220⟩,Z3675⟩,⟨⟨Z644,Z5063,Z644,Z644⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5665 u100 100) u112 112),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u57 Z2524 57),(R Z7266 u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3879⟩,⟨⟨(R u65 Z840 65),(R Z5206 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5811 u56 56) u120 120),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u115 Z2863 115),Z7605,(R u115 Z2863 115),(R u115 Z2863 115)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4667 u112 112) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5233 u124 124),Z899,Z899⟩,⟨Z1828,(R Z6013 u44 44),Z1828,Z1828⟩,⟨(R u62 Z3191 62),Z7686,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4841 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,(R Z5371 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3528⟩,⟨⟨(R Z490 u66 66),Z4955,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5488 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2319 u61 61),Z6987,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3741⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5100 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),Z5709,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7388 u44 44),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4739 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R Z5275 u124 124),Z945,Z945⟩,⟨Z1899,Z6740,Z1899,Z1899⟩,⟨Z3337,Z7780,Z3337,Z3337⟩⟩,⟨⟨Z334,(R Z4869 u112 112),Z334,Z334⟩,⟨Z1076,(R Z5397 u112 112),Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u120 120),Z6854,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3585⟩,⟨⟨Z557,(R (R Z5000 u100 100) u124 124),Z557,Z557⟩,⟨(R u121 (R u89 Z1279 89) 121),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R u62 Z2368 62),Z7104,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3801⟩,⟨⟨(R u71 Z739 71),(R Z5141 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z5739,Z1591,Z1591⟩,⟨(R (R Z2691 u51 51) u56 56),(R Z7479 u44 44),(R (R Z2691 u51 51) u56 56),(R (R Z2691 u51 51) u56 56)⟩,Z4198⟩⟩,⟨⟨⟨Z161,Z4770,Z161,Z161⟩,⟨Z977,Z5313,Z977,Z977⟩,⟨Z1928,(R Z6761 u75 75),Z1928,Z1928⟩,⟨Z3415,(R Z7823 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),Z4911,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),(R Z5443 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z6876,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3644⟩,⟨⟨Z605,(R Z5036 u112 112),Z605,Z605⟩,⟨(R u89 Z1378 89),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7202 u75 75),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3860⟩,⟨⟨(R u96 Z787 96),(R Z5188 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1712,(R (R Z5776 u56 56) u120 120),Z1712,Z1712⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7547,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z4796 u56 56) u120 120),Z267,Z267⟩,⟨Z1000,Z5334,Z1000,Z1000⟩,⟨(R (R Z1976 u110 110) u118 118),Z6785,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3469⟩,⟨⟨Z453,Z4933,Z453,Z453⟩,⟨(R u71 Z1158 71),Z5464,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2240 u75 75) u123 123),Z6896,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,Z3696⟩,⟨⟨(R Z650 u69 69),(R (R Z5070 u56 56) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5672 u100 100),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2563,(R Z7273 u75 75),Z2563,Z2563⟩,Z3883⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5212,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1765,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z7614 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4503 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4685 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R (R Z5255 u56 56) u100 100) u120 120),Z908,Z908⟩,⟨Z1837,Z6685,Z1837,Z1837⟩,⟨(R u63 Z3231 63),Z7710,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4849,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R (R Z5379 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3546⟩,⟨⟨Z503,(R Z4959 u112 112),Z503,Z503⟩,⟨(R u96 Z1219 96),Z5495,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z7031 u44 44),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3759⟩,⟨⟨(R u7 Z707 7),Z5111,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1565,(R (R Z5714 u56 56) u120 120),Z1565,Z1565⟩,⟨(R u115 Z2658 115),Z7395,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u115 Z952 115),(R Z5285 u112 112),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1905,Z6746,Z1905,Z1905⟩,⟨Z3357,Z7789,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z338 7),(R Z4881 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1081,(R (R Z5405 u56 56) u120 120),Z1081,Z1081⟩,⟨(R u57 Z2089 57),Z6858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3593⟩,⟨⟨Z583,(R (R Z5009 u56 56) u120 120),Z583,Z583⟩,⟨(R u28 Z1299 28),Z5536,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2407 63),Z7147,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3818⟩,⟨⟨(R u71 Z751 71),(R Z5150 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5748 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2723,(R Z7484 u44 44),Z2723,Z2723⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z165,(R Z4777 u112 112),Z165,Z165⟩,⟨(R u28 Z981 28),Z5318,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,Z6765,Z1937,Z1937⟩,⟨Z3427,(R Z7828 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4918 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5447 u100 100) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6881,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3651⟩,⟨⟨Z621,(R (R Z5044 u56 56) u120 120),Z621,Z621⟩,⟨(R u28 Z1398 28),(R (R Z5581 u56 56) u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2458,(R Z7209 u75 75),Z2458,Z2458⟩,Z3866⟩,⟨⟨(R u96 Z798 96),(R Z5196 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1729,(R (R (R Z5786 u56 56) u120 120) u124 124),Z1729,Z1729⟩,⟨(R u62 Z2781 62),(R Z7557 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4334⟩⟩,⟨⟨⟨Z288,Z4803,Z288,Z288⟩,⟨Z1008,(R Z5353 u100 100),Z1008,Z1008⟩,⟨(R u7 Z1986 7),Z6790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3473⟩,⟨⟨Z462,Z4938,Z462,Z462⟩,⟨(R u71 Z1167 71),Z5469,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6900,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3712⟩,⟨⟨Z654,(R Z5076 u100 100),Z654,Z654⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z5680 u100 100) u112 112),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2576,(R Z7277 u75 75),Z2576,Z2576⟩,Z3986⟩,⟨⟨Z877,Z5216,Z877,Z877⟩,⟨(R Z1789 u51 51),(R (R Z5832 u56 56) u120 120),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7623 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4714 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u66 66),Z5262,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1844 u44 44),Z6720,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7724,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4857 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,Z5384,Z1058,Z1058⟩,⟨Z2035,Z6832,Z2035,Z2035⟩,Z3563⟩,⟨⟨Z518,Z4973,Z518,Z518⟩,⟨(R Z1231 u120 120),(R Z5504 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u62 Z2354 62),(R Z7048 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5128 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1571 63),(R Z5725 u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u115 Z2664 115) u123 123),Z7421,(R (R u115 Z2664 115) u123 123),(R (R u115 Z2664 115) u123 123)⟩,Z4126⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4756 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z964,(R (R (R Z5295 u56 56) u112 112) u120 120),Z964,Z964⟩,⟨Z1914,(R Z6751 u75 75),Z1914,Z1914⟩,⟨Z3376,(R Z7799 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R Z4892 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1098,(R Z5419 u100 100),Z1098,Z1098⟩,⟨Z2136,Z6864,Z2136,Z2136⟩,Z3609⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5015,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1313 u25 25),(R Z5544 u112 112),(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R u63 Z2413 63),(R Z7163 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3830⟩,⟨⟨Z771,(R Z5163 u124 124),Z771,Z771⟩,⟨(R u1 Z1663 1),(R Z5761 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2738,(R Z7497 u44 44),Z2738,Z2738⟩,Z4259⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4782 u124 124),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u28 Z985 28),(R (R Z5324 u56 56) u120 120),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1950,Z6771,Z1950,Z1950⟩,⟨Z3443,(R Z7844 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),Z4923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R (R Z5452 u100 100) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6887,Z2209,Z2209⟩,Z3668⟩,⟨⟨Z631,(R (R (R Z5054 u56 56) u120 120) u124 124),Z631,Z631⟩,⟨(R u28 Z1408 28),(R Z5657 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7258 u75 75),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),Z5200,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R (R (R Z5799 u56 56) u112 112) u120 120),Z1743,Z1743⟩,⟨Z2825,Z7564,Z2825,Z2825⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4810 u56 56) u120 120),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1017 u92 92),(R Z5357 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z6795,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3498⟩,⟨⟨Z473,Z4943,Z473,Z473⟩,⟨(R u71 Z1174 71),Z5475,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6920,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3718⟩,⟨⟨Z675,Z5082,Z675,Z675⟩,⟨(R u89 Z1485 89),(R (R Z5687 u100 100) u112 112),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨Z2584,(R Z7285 u75 75),Z2584,Z2584⟩,Z4018⟩,⟨⟨Z885,(R Z5223 u100 100),Z885,Z885⟩,⟨(R u115 Z1805 115),(R (R Z5841 u112 112) u124 124),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u57 Z3021 57),(R Z7628 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4614 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z894,Z5229,Z894,Z894⟩,⟨Z1822,(R Z5858 u124 124),Z1822,Z1822⟩,⟨(R u28 Z3080 28),Z7679,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4824 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1022 u92 92),(R Z5366 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2010 71),Z6807,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3506⟩,⟨⟨Z485,(R (R Z4949 u56 56) u120 120),Z485,Z485⟩,⟨(R Z1205 u56 56),Z5482,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2313,Z6974,Z2313,Z2313⟩,Z3737⟩,⟨⟨Z683,(R Z5095 u112 112),Z683,Z683⟩,⟨(R u62 Z1509 62),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z7328 u44 44),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z4053⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4734,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u51 51),(R Z5270 u112 112),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1895,Z6729,Z1895,Z1895⟩,⟨Z3323,Z7771,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4865 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1073 u69 69),Z5393,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2055 u56 56),Z6849,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3581⟩,⟨⟨Z551,(R Z4994 u100 100),Z551,Z551⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5524 u100 100),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R u62 Z2364 62),Z7083,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3783⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5135 u56 56) u100 100) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1582 96),(R Z5734 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2682,Z7469,Z2682,Z2682⟩,Z4154⟩⟩,⟨⟨⟨Z141,(R Z4766 u124 124),Z141,Z141⟩,⟨Z974,(R (R Z5307 u56 56) u120 120),Z974,Z974⟩,⟨(R Z1923 u69 69),(R Z6758 u75 75),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3388,Z7810,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),Z4907,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z5425,Z1105,Z1105⟩,⟨Z2161,Z6872,Z2161,Z2161⟩,Z3632⟩,⟨⟨(R Z598 u92 92),(R Z5029 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1347 28),(R Z5557 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z7198 u44 44) u75 75),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3854⟩,⟨⟨(R Z783 u32 32),(R (R Z5180 u56 56) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),(R Z5770 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7517,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4791,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z990 28),Z5331,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1973 u118 118),Z6779,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3452⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6893,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3677⟩,⟨⟨(R Z646 u69 69),Z5064,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5666 u100 100),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u57 Z2525 57),(R Z7267 u75 75),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3880⟩,⟨⟨(R u65 Z843 65),Z5208,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5812 u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u115 Z2864 115),Z7607,(R u115 Z2864 115),(R u115 Z2864 115)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4681 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,(R Z5250 u100 100),Z901,Z901⟩,⟨Z1830,Z6029,Z1830,Z1830⟩,⟨(R u62 Z3192 62),Z7705,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4843 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,Z5374,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6813,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3531⟩,⟨⟨(R Z491 u66 66),Z4956,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1209,(R Z5490 u112 112),Z1209,Z1209⟩,⟨(R Z2320 u61 61),(R Z6988 u44 44),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3754⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5103 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),(R Z5710 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u115 Z2645 115),Z7391,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u115 Z947 115),Z5277,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1900,Z6741,Z1900,Z1900⟩,⟨Z3351,Z7781,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R Z4874 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R (R (R Z5400 u56 56) u112 112) u120 120),Z1077,Z1077⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6855,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3586⟩,⟨⟨(R u28 Z558 28),Z5002,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 (R u89 Z1280 89) 121),(R (R Z5530 u100 100) u124 124),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2401,(R Z7114 u44 44),Z2401,Z2401⟩,Z3803⟩,⟨⟨(R u71 Z740 71),Z5142,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),(R (R Z5740 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u115 Z2696 115),Z7480,(R u115 Z2696 115),(R u115 Z2696 115)⟩,(R (R Z4241 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,Z4773,Z162,Z162⟩,⟨(R u28 Z978 28),(R Z5315 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1929,(R Z6762 u75 75),Z1929,Z1929⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),Z4913,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5444 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z6877,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3645⟩,⟨⟨Z609,(R Z5038 u112 112),Z609,Z609⟩,⟨(R (R (R Z1392 u75 75) u92 92) u123 123),(R (R Z5570 u112 112) u124 124),(R (R (R Z1392 u75 75) u92 92) u123 123),(R (R (R Z1392 u75 75) u92 92) u123 123)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7203 u75 75),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3861⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5190 u56 56) u120 120) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1723,(R Z5777 u124 124),Z1723,Z1723⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7548 u44 44),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z4314⟩⟩,⟨⟨⟨Z268,(R Z4797 u124 124),Z268,Z268⟩,⟨Z1002,Z5336,Z1002,Z1002⟩,⟨Z1977,Z6786,Z1977,Z1977⟩,Z3470⟩,⟨⟨Z456,(R (R Z4934 u56 56) u120 120),Z456,Z456⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R Z6897 u44 44),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,Z3707⟩,⟨⟨(R Z651 u69 69),(R Z5071 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1447,(R (R Z5673 u100 100) u112 112),Z1447,Z1447⟩,⟨Z2564,(R (R Z7274 u44 44) u75 75),Z2564,Z2564⟩,Z3885⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5213,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1770,(R (R Z5821 u112 112) u124 124),Z1770,Z1770⟩,⟨(R u57 Z2945 57),Z7615,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4686 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u66 66),(R (R Z5256 u100 100) u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1839 u44 44),Z6713,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7713,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4851,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,(R Z5380 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z6824,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3547⟩,⟨⟨Z512,(R (R Z4963 u56 56) u120 120),Z512,Z512⟩,⟨Z1220,(R (R Z5496 u56 56) u120 120),Z1220,Z1220⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7032 u44 44),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R (R Z5112 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1566 63),(R Z5715 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R u115 (R Z2660 u113 113) 115) u123 123),(R Z7407 u44 44),(R (R u115 (R Z2660 u113 113) 115) u123 123),(R (R u115 (R Z2660 u113 113) 115) u123 123)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4749 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u115 Z956 115),(R (R Z5289 u56 56) u120 120),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1908,(R Z6748 u75 75),Z1908,Z1908⟩,⟨Z3359,Z7790,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4886 u56 56) u112 112) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R Z5406 u124 124),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z6859 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3596⟩,⟨⟨Z585,(R Z5010 u124 124),Z585,Z585⟩,⟨(R u28 Z1300 28),(R (R Z5539 u56 56) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2408,Z7153,Z2408,Z2408⟩,Z3823⟩,⟨⟨(R Z754 u75 75),Z5151,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2725,Z7492,Z2725,Z2725⟩,Z4254⟩⟩,⟨⟨⟨Z166,Z4778,Z166,Z166⟩,⟨Z982,Z5319,Z982,Z982⟩,⟨Z1945,Z6766,Z1945,Z1945⟩,⟨Z3428,Z7830,Z3428,Z3428⟩⟩,⟨⟨Z386,(R Z4919 u124 124),Z386,Z386⟩,⟨Z1129,(R Z5448 u100 100),Z1129,Z1129⟩,⟨Z2189,(R Z6884 u75 75),Z2189,Z2189⟩,Z3654⟩,⟨⟨Z625,(R Z5045 u124 124),Z625,Z625⟩,⟨(R u28 Z1402 28),(R Z5582 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2463,(R Z7210 u75 75),Z2463,Z2463⟩,Z3868⟩,⟨⟨(R u96 Z801 96),Z5197,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1732,(R Z5789 u112 112),Z1732,Z1732⟩,⟨(R u62 Z2789 62),Z7558,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4338⟩⟩,⟨⟨⟨Z289,(R Z4806 u112 112),Z289,Z289⟩,⟨Z1009,(R Z5354 u100 100),Z1009,Z1009⟩,⟨(R u7 Z1987 7),Z6791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3475⟩,⟨⟨Z467,(R Z4940 u100 100),Z467,Z467⟩,⟨(R u71 Z1169 71),(R (R Z5470 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6909 u75 75),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3713⟩,⟨⟨Z655,Z5077,Z655,Z655⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z5681 u100 100),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2579,(R Z7278 u75 75),Z2579,Z2579⟩,Z3990⟩,⟨⟨Z879,Z5218,Z879,Z879⟩,⟨(R Z1790 u51 51),(R Z5833 u124 124),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7624,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4715 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u66 66),Z5264,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨Z3318,Z7725,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),Z4860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,(R (R Z5387 u56 56) u120 120),Z1064,Z1064⟩,⟨Z2041,Z6834,Z2041,Z2041⟩,Z3564⟩,⟨⟨Z519,Z4975,Z519,Z519⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u62 Z2356 62),(R (R Z7049 u44 44) u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5129 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1572 63),Z5728,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R u115 (R Z2665 u113 113) 115) u123 123),Z7459,(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R u115 (R Z2665 u113 113) 115) u123 123)⟩,Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,(R (R Z5296 u112 112) u124 124),Z970,Z970⟩,⟨(R Z1919 u69 69),(R Z6752 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4898 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1100,Z5420,Z1100,Z1100⟩,⟨Z2145,(R Z6865 u44 44),Z2145,Z2145⟩,Z3610⟩,⟨⟨(R Z594 u75 75),Z5017,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u89 Z1322 89),(R (R Z5548 u56 56) u120 120),(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R u63 Z2415 63),Z7165,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3833⟩,⟨⟨Z773,(R Z5165 u112 112),Z773,Z773⟩,⟨(R u1 Z1672 1),Z5764,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2740 u61 61),Z7498,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4784,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z986,(R Z5325 u124 124),Z986,Z986⟩,⟨Z1951,Z6772,Z1951,Z1951⟩,⟨Z3445,(R Z7845 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),(R Z4925 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5454,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),Z6888,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3671⟩,⟨⟨Z632,Z5057,Z632,Z632⟩,⟨(R u28 Z1409 28),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2478 u64 64),(R Z7260 u75 75),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3876⟩,⟨⟨(R u1 Z817 1),(R Z5201 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R Z5800 u112 112) u124 124),Z1744,Z1744⟩,⟨(R u63 Z2839 63),(R Z7584 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4386⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4811 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1018 u92 92),(R (R (R Z5360 u56 56) u100 100) u120 120),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z6797,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3500⟩,⟨⟨Z476,Z4944,Z476,Z476⟩,⟨(R u71 Z1175 71),Z5477,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z6928 u44 44),Z2295,Z2295⟩,Z3719⟩,⟨⟨Z677,(R (R Z5085 u56 56) u120 120),Z677,Z677⟩,⟨Z1487,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1487,Z1487⟩,⟨Z2585,(R Z7286 u75 75),Z2585,Z2585⟩,Z4026⟩,⟨⟨Z886,Z5224,Z886,Z886⟩,⟨(R u115 Z1808 115),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u57 Z3022 57),(R Z7639 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33559 ok33559)
