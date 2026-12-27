import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s29085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929076) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 7084387488397454164012) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285399777292) (lf 1103478676064174106) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 958573)) (node (node (lf 352267) (lf 1035944471588290644) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 139646433148980) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610245066955) (lf 134705074077790) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 1252047977422446598) (lf 954848888546983964) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12819161239) (lf 8486529200181396406336) (lf 12819161239) (lf 12819161239)) (node (lf 57731139018789) (lf 8560081960708442816524) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 103914386186389) (lf 94564442800168) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691389089) (lf 1103469878763061256) (lf 106115691389089) (lf 106115691389089)) (node (lf 140203773452463) (lf 7969849215037097885734) (lf 140203773452463) (lf 140203773452463)) (lf 9060401163))) (node (node (node (lf 1204359) (lf 136348770959412) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 9150539918246993887276) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569923) (lf 1103492970118201376) (lf 14698569923) (lf 14698569923)) (lf 140204243271870)) (node (node (lf 385041) (lf 136348502523990) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 864793388808405050) (lf 4228243495) (lf 4228243495)) (node (lf 6510321693) (lf 1103512763877933126) (lf 6510321693) (lf 6510321693)) (lf 3309867)) (node (node (lf 12416458901) (lf 85767678754844) (lf 12416458901) (lf 12416458901)) (node (lf 11585104751532957909018) (lf 1117009263874277460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731273252903) (lf 8560262109091584475156) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 2214846491) (lf 981886979388424232) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1103466580496564236) (lf 14161633475) (lf 14161633475)) (node (lf 811059) (lf 972881985465417790) (lf 811059) (lf 811059)) (lf 1116978478555529244))) (node (node (node (lf 4630618117) (lf 1035930175722176523) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 8486529189186280128556) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 1103512761596231716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 3288473609) (lf 125351037239307) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 981886979791339578) (lf 35737416605713) (lf 35737416605713)) (node (lf 140202699612319) (lf 6125039683181291503624) (lf 140202699612319) (lf 140202699612319)) (lf 3391803)) (node (node (lf 50031738724379) (lf 8043645193033766928412) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 139646433230934) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66527500738601) (lf 8560262112390119358490) (lf 66527500738601) (lf 66527500738601)) (lf 3342697)) (node (node (lf 14966579355) (lf 1035944469373550632) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 1103472078591655956) (lf 56630687883331) (lf 56630687883331)) (lf 958565) (lf 119852807553035))) (node (node (node (lf 188423) (lf 1035933474257109003) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 981890277923356724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769429) (lf 1103509463463952426) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 46732801187861) (lf 1144039658738401380) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 8412670166292385923136) (lf 1532083) (lf 1532083)) (node (lf 15504023779) (lf 7969849198544423469064) (lf 15504023779) (lf 15504023779)) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 8412697168098940895260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 1035953265466703968) (lf 140200686117039) (lf 140200686117039)) (node (lf 15168258218) (lf 1044936279626416164) (lf 15168258218) (lf 15168258218)) (lf 3539321)) (node (node (lf 12953329821) (lf 139646433230888) (lf 12953329821) (lf 12953329821)) (node (lf 15637979273) (lf 1103473178237517846) (lf 15637979273) (lf 15637979273)) (lf 17114783975) (lf 954857684640038923)))) (node (node (node (node (lf 155659) (lf 119855827861556) (lf 155659) (lf 155659)) (node (lf 29139809902627) (lf 9150422824656682041388) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731147) (lf 1103490770692259866) (lf 7449731147) (lf 7449731147)) (lf 2007229)) (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 1144034160575987764) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 999920078253867210) (lf 1103490773108179006) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522845)) (node (node (lf 1302679) (lf 1035913683047612444) (lf 1302679) (lf 1302679)) (node (lf 1107986675349635222) (lf 9372062987713613070400) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 107598678076771388835266596) (lf 8191327223218675843084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135)) (node (node (lf 121506840682645) (lf 102258474123304) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118384) (lf 134702523547656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908913) (lf 8191327237512327004198) (lf 1908913) (lf 1908913)) (lf 774704900767711243))) (node (node (node (lf 1335435) (lf 864793392096739386) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 1026915279752052780) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933972254741) (lf 1103473179177041956) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 647199) (lf 139646433148939) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 954865381355978810) (lf 11879702695) (lf 11879702695)) (node (lf 14832853205) (lf 1103512765085892696) (lf 14832853205) (lf 14832853205)) (lf 3522861)) (node (node (lf 14564139157) (lf 1035913683047710748) (lf 14564139157) (lf 14564139157)) (node (lf 105015911211163) (lf 9371972926716181774420) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 891813891356016662) (lf 127008828350631) (lf 127008828350631)) (lf 3490145)) (node (node (lf 2080595991) (lf 1116994970222805032) (lf 2080595991) (lf 2080595991)) (node (lf 6778560579) (lf 134702523580428) (lf 6778560579) (lf 6778560579)) (node (lf 2007267) (lf 999917876880851032) (lf 2007267) (lf 2007267)) (lf 94567060045864))) (node (node (node (lf 9463472261) (lf 1144016568389681163) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 9371981911925203976236) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106488855) (lf 1103486373450989606) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 1812111379) (lf 136348502524000) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681310224) (lf 1026922976333529146) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 17047478430) (lf 7969732104954111623176) (lf 17047478430) (lf 17047478430)) (lf 3522875)) (node (node (lf 85232590831888008332066826) (lf 954848888681562140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1117019159478976598) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638257893) (lf 8560036935707285307424) (lf 15638257893) (lf 15638257893)) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 125351037157416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736550504384708614) (lf 134702523645972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007269) (lf 125351036780555))) (node (node (node (lf 1237127) (lf 1116998270033264704) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1144019866924613684) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885013) (lf 1103490772168654896) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 10182981059645083369476) (lf 1117019159478976523) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 981890277923536960) (lf 12550824083) (lf 12550824083)) (node (lf 1892579) (lf 8191327221019652587528) (lf 1892579) (lf 1892579)) (lf 3293511)) (node (node (lf 18143888236565) (lf 1035913683048071196) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325179) (lf 1144040757645852768) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 828759099599880230) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 2885984291) (lf 1117019159478976552) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874094915720) (lf 1103486372377247766) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 13872496543863466164312) (lf 94564442800139)))) (node (node (node (node (lf 548899) (lf 6442876939) (lf 548899) (lf 548899)) (node (lf 29139809902597) (lf 8043645201829859950636) (lf 29139809902597) (lf 29139809902597)) (node (lf 1728595) (lf 1103472079396962336) (lf 1728595) (lf 1728595)) (lf 69826438225983)) (node (node (lf 80999653353768227677749252) (lf 9060483158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 139646433230900) (lf 1433647) (lf 1433647)) (node (lf 999919527894007962) (lf 1103490773510832196) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173)) (node (node (lf 12416376981) (lf 7822194192156302082076) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 1117009263874195540) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004484) (lf 828750302298767380) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3342681)) (node (node (lf 121506572181645) (lf 6442876968) (lf 121506572181645) (lf 121506572181645)) (node (lf 869298094524989600) (lf 1103492968507588616) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1007735) (lf 8560289142783976652842) (lf 1007735) (lf 1007735)) (lf 837755296490422283))) (node (node (node (lf 1597603) (lf 102263641784378) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 981879283209945132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102762974726248130400518164) (lf 101166076616740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260675)) (node (node (lf 1302663) (lf 1035947767908483083) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 8486457139288823463994) (lf 12819226795) (lf 12819226795)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 14564139145) (lf 8043618171436002656284) (lf 14564139145) (lf 14564139145)) (node (lf 846779546229620890) (lf 119853210615894) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8781695141208057757862) (lf 8191246163922941165590) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 6375596055) (lf 981890277923356712) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 1103490769752735756) (lf 15369543875) (lf 15369543875)) (node (lf 2023635) (lf 8191327250706466537534) (lf 2023635) (lf 2023635)) (lf 102263641554984))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 102260353220660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 65427317907479) (lf 1103503965637296166) (lf 65427317907479) (lf 65427317907479)) (lf 3244301)) (node (node (lf 3422773267) (lf 139646433230859) (lf 3422773267) (lf 3422773267)) (node (lf 12953460909) (lf 9150611983537613340730) (lf 12953460909) (lf 12953460909)) (node (lf 1585320401457348696) (lf 7969741112153366380552) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425)) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732696719070832476190) (lf 1117012562409160794) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1908965) (lf 8191327234213792120864) (lf 1908965) (lf 1908965)) (lf 3506547)) (node (node (lf 53330676293661) (lf 119853210615848) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277897) (lf 1103492969312894996) (lf 13356277897) (lf 13356277897)) (lf 8121147495) (lf 126453166161960))) (node (node (node (lf 9740061023700435124228) (lf 116557561380948) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416781) (lf 1026937269984591924) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232909840411) (lf 1103509463866605616) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 117108525670547) (lf 1144050653250650119) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461588500) (lf 1116998268757917760) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1859747) (lf 828743704692031500) (lf 1859747) (lf 1859747)) (lf 3391821)) (node (node (lf 18143888187405) (lf 9371972895929856196636) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588751483038) (lf 9372063007504822370404) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13503584176538181550126) (lf 855785095410728998) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506557)) (node (node (lf 6644097059) (lf 954857684640104492) (lf 6644097059) (lf 6644097059)) (node (lf 14698504387) (lf 1103500666028621846) (lf 14698504387) (lf 14698504387)) (lf 1121531563521933528) (lf 1035922479140667403)))) (node (node (node (node (lf 1204357) (lf 126452897726516) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 954857684774584364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839151123) (lf 134702523744288) (lf 5839151123) (lf 5839151123)) (lf 14093884496544365527102)) (node (node (lf 94567463469188) (lf 125351037157387) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449485359) (lf 1117019159478976564) (lf 7449485359) (lf 7449485359)) (node (lf 761947) (lf 1103512763743715396) (lf 761947) (lf 761947)) (lf 3162411)) (node (node (lf 12416376969) (lf 9150359765465805717532) (lf 12416376969) (lf 12416376969)) (node (lf 34638576115755) (lf 9150566961834990714964) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 8560036929110215540756) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 8117414157133615939724) (lf 139646432870440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1044909888595886088) (lf 5033746499) (lf 5033746499)) (node (lf 1007715) (lf 8560181059691454447664) (lf 1007715) (lf 1007715)) (lf 85770967367708))) (node (node (node (lf 1409359877) (lf 102263910301754) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 9371927868729675431980) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330671253) (lf 1103492970386636836) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 1140957193) (lf 1144034160575987723) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 102261024538682) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701903) (lf 8559955857719852957704) (lf 69825498701903) (lf 69825498701903)) (lf 3473717)) (node (node (lf 972878684649324680) (lf 9150422815860589019164) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107357) (lf 1144034160575987798) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 828753601236353050) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 12819112095) (lf 1144019866924613672) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1103512759985618956) (lf 15369543813) (lf 15369543813)) (node (lf 1728691) (lf 8191327255104513048646) (lf 1728691) (lf 1728691)) (lf 116557292929064))) (node (node (node (lf 13221798021) (lf 105559559241739) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 1116994970222805044) (lf 11611234467) (lf 11611234467)) (node (lf 1777753) (lf 134702523826218) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 9372062984415078187066) (lf 3557187619) (lf 3557187619)) (node (lf 1585320401323098144) (lf 7305703361494888349704) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522881)) (node (node (lf 120407194820755) (lf 1026906483659030556) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117051) (lf 9371972930014716657754) (lf 140200686117051) (lf 140200686117051)) (node (lf 15235375275) (lf 6494019616045590200356) (lf 15235375275) (lf 15235375275)) (lf 3424633)) (node (node (lf 10625756967207516225552) (lf 1144034160575987752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15637995657) (lf 1103512760522489876) (lf 15637995657) (lf 15637995657)) (lf 7986798679) (lf 139647037456424))) (node (node (node (lf 1188972292932182022) (lf 116554675683339) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11068532857727317475340) (lf 6443155508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584816600607743361050) (lf 134703329247300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244315)) (node (node (lf 954848892909928580) (lf 774704900767809564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577454265) (lf 9150566950839874437184) (lf 16577454265) (lf 16577454265)) (node (lf 57731139264549) (lf 828750301761896460) (lf 57731139264549) (lf 57731139264549)) (lf 3539277)) (node (node (lf 10478164980977407000588) (lf 94561490010152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028256) (lf 1103458883646619656) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114718439) (lf 972878685722574886) (lf 17114718439) (lf 17114718439)) (lf 3408255)) (node (node (lf 15235063971) (lf 1026915279751774252) (lf 15235063971) (lf 15235063971)) (node (lf 7315431437) (lf 1103469879971020826) (lf 7315431437) (lf 7315431437)) (lf 1040507) (lf 102263641554996))))) (node (node (node (node (node (lf 155653) (lf 116553870114827) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 837764094462738476) (lf 15235113123) (lf 15235113123)) (node (lf 1495254456089477132) (lf 134702523695130) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 893021)) (node (node (lf 614411) (lf 1035944469373550603) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 119853210615860) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245066907) (lf 134705745166440) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 10256777031044682629126) (lf 85767678656540) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096216887446) (lf 9150611986836148224064) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 107598678076773038304280644) (lf 972878683977744396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539285)) (node (node (lf 121506572230805) (lf 1026915279751708712) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691323553) (lf 1103472077786349576) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958121) (lf 8191210143922015158310) (lf 1958121) (lf 1958121)) (lf 126452897726475))) (node (node (node (lf 1335431) (lf 139647037456436) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 9371900847131911159852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1103500666699710496) (lf 14698569875) (lf 14698569875)) (lf 140204243140798)) (node (node (lf 647185) (lf 136347495612427) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 8043645209526441345082) (lf 7449468967) (lf 7449468967)) (node (lf 761941) (lf 999917872384557144) (lf 761941) (lf 761941)) (lf 3391789)) (node (node (lf 14563942549) (lf 981870486713958428) (lf 14563942549) (lf 14563942549)) (node (lf 11585104751532957843482) (lf 1144030862041153620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 56631493189671) (lf 8191075027137100775446) (lf 56631493189671) (lf 56631493189671)) (lf 3375457)) (node (node (lf 2214846487) (lf 102261024309288) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1103469879031496716) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 972886383511928902) (lf 679987) (lf 679987)) (lf 1116978477548142603))) (node (node (node (lf 2483200005) (lf 1116994971229945914) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 9150611975841031946284) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834291348) (lf 101166210785318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211529)) (node (node (lf 3288604689) (lf 126452897726560) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 8412697184591615311930) (lf 35737416572945) (lf 35737416572945)) (node (lf 17047478490) (lf 6493974564656153624584) (lf 17047478490) (lf 17047478490)) (lf 3440955)) (node (node (lf 50031738740763) (lf 8412580074508629049372) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 1035953265466703958) (lf 1564735) (lf 1564735)) (node (lf 1621361843598311524) (lf 6494001599448057430048) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162479)) (node (node (lf 12819095703) (lf 1117009263874179112) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 1103473178103300116) (lf 56630687948871) (lf 56630687948871)) (lf 958549) (lf 9060483112))) (node (node (node (lf 319495) (lf 1116998268757737479) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 105559559241780) (lf 1417261) (lf 1417261)) (node (lf 1549291054346977364) (lf 134702523875376) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3178773)) (node (node (lf 46732801122309) (lf 1144039658134208523) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466531) (lf 8486457142587358347328) (lf 1466531) (lf 1466531)) (node (lf 1876195) (lf 8560145008904202862600) (lf 1876195) (lf 1876195)) (lf 3211591)) (node (node (lf 8043618171440365453450) (lf 9150566931048665137180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200686117023) (lf 1117018059967332448) (lf 140200686117023) (lf 140200686117023)) (node (lf 893029) (lf 8191327236412815376420) (lf 893029) (lf 893029)) (lf 3187075)) (node (node (lf 105563922088092) (lf 1035953265466703912) (lf 105563922088092) (lf 105563922088092)) (node (lf 1908953) (lf 1103475377260806166) (lf 1908953) (lf 1908953)) (lf 2089207) (lf 94563771711499)))) (node (node (node (node (lf 548875) (lf 119852807651339) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 9371783753541599313964) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 1103500666297057306) (lf 6375989319) (lf 6375989319)) (lf 1810621)) (node (node (lf 1663115) (lf 1144030862645379156) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 125351037239348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 999920078253867162) (lf 1103500668712976446) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 10671546515) (lf 1116978477548240924) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287171734) (lf 116554675699796) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 107598678076773038304034852) (lf 8560262104693537964044) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178841)) (node (node (lf 103914654638221) (lf 105557411659816) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118368) (lf 1103486371437723656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15973810352) (lf 8560262118987189125158) (lf 15973810352) (lf 15973810352)) (lf 85765396856839))) (node (node (node (lf 1597579) (lf 864793387331960843) (lf 1597579) (lf 1597579)) (node (lf 10846892702916925472774) (lf 1035922479141011500) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 102762974726248130400632900) (lf 1103475378200330276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 119856096346202) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8043735281518988918842) (lf 12819243183) (lf 12819243183)) (node (lf 14832853149) (lf 1103509466953613406) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 12416458889) (lf 1116978477548339228) (lf 12416458889) (lf 12416458889)) (node (lf 855787295844221098) (lf 9150621005030519259220) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135805189808295) (lf 972878684648833046) (lf 135805189808295) (lf 135805189808295)) (lf 3514795)) (node (node (lf 4228112411) (lf 1144016568389681192) (lf 4228112411) (lf 4228112411)) (node (lf 6778691653) (lf 101164466003980) (lf 6778691653) (lf 6778691653)) (node (lf 2007251) (lf 1071975470918910040) (lf 2007251) (lf 2007251)) (lf 94560953106443))) (node (node (node (lf 10000343173) (lf 954868683179196480) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 52232641470487) (lf 1103489671985922086) (lf 52232641470487) (lf 52232641470487)) (lf 3326217)) (node (node (lf 3422724115) (lf 136347495694347) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 1035930175722487866) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690051161) (lf 828753600028393480) (lf 53332690051161) (lf 53332690051161)) (lf 3162431)) (node (node (lf 85232590957989897477251082) (lf 8043735265026314502172) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956079) (lf 1144040757645852758) (lf 69823350956079) (lf 69823350956079)) (node (lf 16712016103) (lf 8560081971703559094304) (lf 16712016103) (lf 16712016103)) (lf 3359091)) (node (node (lf 1318945) (lf 126450683002920) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 1103486372243030036) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007253) (lf 125353654517800))) (node (node (node (lf 1368199) (lf 1144019867529101376) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 116554004594740) (lf 59926403964965) (lf 59926403964965)) (node (lf 2040025) (lf 1103492971191943216) (lf 2040025) (lf 2040025)) (lf 3211543)) (node (node (lf 10182981059645553156100) (lf 1117019160754192486) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1387172460461703204) (lf 105559559422016) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504007363) (lf 8560262102494514708488) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 18143888236557) (lf 1116978477548699676) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866527) (lf 1144050653250650208) (lf 140200551866527) (lf 140200551866527)) (node (lf 69826438291535) (lf 7010555472807673069606) (lf 69826438291535) (lf 69826438291535)) (lf 3416479)) (node (node (lf 6644080675) (lf 1144040757645852712) (lf 6644080675) (lf 6644080675)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (lf 1693419988264583272) (lf 1026915279751708679)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328918580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 864785692898099244) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839167571) (lf 1103473178908606496) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118)) (node (node (lf 95118293049477) (lf 9328918614) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1035953265466703924) (lf 3288719403) (lf 3288719403)) (node (lf 1810525) (lf 1103500669115629636) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 10805764233) (lf 8043555121041219354652) (lf 10805764233) (lf 10805764233)) (node (lf 2039993) (lf 1144030862041071700) (lf 2039993) (lf 2039993)) (node (lf 1099005867797004452) (lf 6494001592850987663380) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359067)) (node (node (lf 6936696433977169445004) (lf 125351036878888) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1103500665089097736) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 1044936280431722544) (lf 974947) (lf 974947)) (lf 864776894657298443))) (node (node (node (lf 7158066364012550996100) (lf 102260353220619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 8412697176895033917484) (lf 15503581351) (lf 15503581351)) (node (lf 117112149942421) (lf 1103486373316771876) (lf 117112149942421) (lf 117112149942421)) (lf 3285391)) (node (node (lf 1433735) (lf 1117012563415990362) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 9150539925943575281722) (lf 16040452267) (lf 16040452267)) (node (lf 53332690034775) (lf 8559919828922833928200) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 828750302433935496) (lf 837755299040804892) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 855786745484361882) (lf 1026940568519524438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076843046387410583718) (lf 8191327228716233981974) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 6375858207) (lf 1026926274868150312) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1103500665357533196) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 8560262132181328658494) (lf 2023603) (lf 2023603)) (lf 102258474024971))) (node (node (node (lf 13221601413) (lf 105558888153099) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 981886979388424244) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 103367511432038939215151174) (lf 1103509463195516966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260685)) (node (node (lf 10134659219) (lf 1035953267681312868) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 9371972912422530613306) (lf 105564995961004) (lf 105564995961004)) (node (lf 12986944728738600517664) (lf 8191102041038283653128) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408193)) (node (node (lf 102814874558611) (lf 9371900838335818137628) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 1144034160576036954) (lf 12953575611) (lf 12953575611)) (node (lf 2040041) (lf 8560262115688654241824) (lf 2040041) (lf 2040041)) (lf 3252619)) (node (node (lf 53330676293649) (lf 1026940568519524392) (lf 53330676293649) (lf 53330676293649)) (node (lf 1777863) (lf 1103500665894404116) (lf 1777863) (lf 1777863)) (lf 8121147479) (lf 136348502523944))) (node (node (node (lf 1188959098322862084) (lf 981901273039798283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403915789) (lf 1117009263874179124) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961290) (lf 1044931878828441648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326231)) (node (node (lf 14295474325) (lf 1144050653854679160) (lf 14295474325) (lf 14295474325)) (node (lf 12416606375) (lf 1144019866924793920) (lf 12416606375) (lf 12416606375)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 85837127537679366701088780) (lf 9150620974244193681436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 9372063008604333998182) (lf 1581121) (lf 1581121)) (node (lf 1958119) (lf 882806693175001126) (lf 1958119) (lf 1958119)) (lf 3539325)) (node (node (lf 11208532131) (lf 94563771777068) (lf 11208532131) (lf 11208532131)) (node (lf 119860392116362) (lf 1103503964563554326) (lf 119860392116362) (lf 119860392116362)) (lf 1121531563521933496) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 126450682724363) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8043735273822407524396) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698586323) (lf 1103486373048336416) (lf 14698586323) (lf 14698586323)) (lf 140204310257855)) (node (node (lf 94568470126730) (lf 126452897726550) (lf 94568470126730) (lf 94568470126730)) (node (lf 3154468903) (lf 1144040757645852724) (lf 3154468903) (lf 3154468903)) (node (lf 6241869853) (lf 1103500669249847366) (lf 6241869853) (lf 6241869853)) (lf 3195179)) (node (node (lf 14563860617) (lf 837755296490618908) (lf 14563860617) (lf 14563860617)) (node (lf 34638576115739) (lf 9371927890719907987540) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731273482311) (lf 8560081965106489327636) (lf 57731273482311) (lf 57731273482311)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 864793387331960872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1103512759717183496) (lf 13356277955) (lf 13356277955)) (node (lf 1007699) (lf 8191327243009885143088) (lf 1007699) (lf 1007699)) (lf 1026906483658555399))) (node (node (node (lf 2483101701) (lf 1026922978682372154) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 1026915279752134700) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002018649834406084) (lf 1103500666968145956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3449251)) (node (node (lf 2214731789) (lf 1144034161448697946) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1026922976333447226) (lf 1450033) (lf 1450033)) (node (lf 69825498701855) (lf 6124994647185017716744) (lf 69825498701855) (lf 69825498701855)) (lf 3506485)) (node (node (lf 972878685320429704) (lf 9371783744745506291740) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559213) (lf 125351037239382) (lf 12953559213) (lf 12953559213)) (node (lf 66527500755045) (lf 7969741122048971030554) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 14966595743) (lf 116554004594728) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1103464382010146836) (lf 125908377182341) (lf 125908377182341)) (lf 1108019663920054450) (lf 116553870016523))) (node (node (node (lf 7231862348606289805445) (lf 1026926277217255488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550774955) (lf 1144016568389681204) (lf 12550774955) (lf 12550774955)) (node (lf 53332287348821) (lf 1103489672254357546) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 1117018059967332363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 954868679890862144) (lf 3557187603) (lf 3557187603)) (node (lf 1859683) (lf 8191147077034557440008) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 120409073901723) (lf 1035913683047989276) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 9150621008329054142554) (lf 12953575599) (lf 12953575599)) (node (lf 15973761226) (lf 7010528450110397169700) (lf 15973761226) (lf 15973761226)) (lf 3449251)) (node (node (lf 10805829789) (lf 125351037239336) (lf 10805829789) (lf 10805829789)) (node (lf 1777861) (lf 1103466581167652886) (lf 1777861) (lf 1777861)) (lf 17114800375) (lf 94561490010123))) (node (node (node (lf 1138699) (lf 116557561462868) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786243596) (lf 125351037157428) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825607806998102042) (lf 134703463465030) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277083)) (node (node (lf 1252017190627065862) (lf 85765396955164) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12416508055) (lf 1026926274868412480) (lf 12416508055) (lf 12416508055)) (node (lf 55531981545509) (lf 6494001588452941152268) (lf 55531981545509) (lf 55531981545509)) (lf 3375445)) (node (node (lf 10478164982626875768844) (lf 864785690750451752) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1441187619047604256) (lf 1103463281693196296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023)) (lf 3441023)) (node (node (lf 11476983971) (lf 1035922479140732972) (lf 11476983971) (lf 11476983971)) (node (lf 1495254456089526340) (lf 1103472078994309146) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 1007707) (lf 102258474123275))))) (node (node (node (node (node (lf 286725) (lf 9060401204) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8043618180232095678508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1103486372645683226) (lf 5302214727) (lf 5302214727)) (lf 1711434936395595868)) (node (node (lf 1155211) (lf 1117009264881107028) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 1026940568519524404) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (lf 3473693)) (node (node (lf 10671546515) (lf 85768349745180) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287270054) (lf 9371972915721065496640) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 107598678076773038304280612) (lf 1044936278015803404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359063)) (node (node (lf 88521223348365) (lf 1116987273641295912) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 1103473177297993736) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040927409) (lf 8560145025396877279270) (lf 16040927409) (lf 16040927409)) (lf 136348502523915))) (node (node (node (lf 1597575) (lf 139646432870411) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 981879282807259180) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 1103503965234642976) (lf 1744981) (lf 1744981)) (lf 140203706269886)) (node (node (lf 253963) (lf 136348770959446) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 8412580091001303466042) (lf 7449600047) (lf 7449600047)) (node (lf 6241820701) (lf 1103503968992739416) (lf 6241820701) (lf 6241820701)) (lf 3440941)) (node (node (lf 12416360585) (lf 85768349843484) (lf 12416360585) (lf 12416360585)) (node (lf 11585104749883086422042) (lf 8486529211176512684116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808136231) (lf 828753600967917590) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)) (node (node (lf 4228128799) (lf 1026922976333217832) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 720652914447876108) (lf 1613893) (lf 1613893)) (node (lf 111830139851395718072385586) (lf 999907981276201030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478823964700))) (node (node (node (lf 4630683653) (lf 1116994970222805003) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 9371972904725949218860) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232775721031) (lf 134702523793446) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 1204243) (lf 126450683084811) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 9150566947541339553850) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967062686) (lf 8560009900915381501960) (lf 14967062686) (lf 14967062686)) (lf 3473723)) (node (node (lf 50031738707987) (lf 9150449837458353291292) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 1117018059967332438) (lf 35738356244527) (lf 35738356244527)) (node (lf 1621361843598295080) (lf 828753601639006240) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3285391)) (node (node (lf 14966579351) (lf 1144030862041055272) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512300269574) (lf 1103475377126588436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 958517) (lf 6442778635))) (node (node (node (lf 581639) (lf 1116998269764829248) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1026926274868150324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1549304248486510676) (lf 1103486374122078256) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3195157)) (node (node (lf 10182836931262867980292) (lf 1144039659006836836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466515) (lf 9150539929242110165056) (lf 1466515) (lf 1466515)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (lf 3227975)) (node (node (lf 8043618172539877081226) (lf 9371927859933582409756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1144039658134208608) (lf 12819325103) (lf 12819325103)) (node (lf 7315693613) (lf 8560262117887677497380) (lf 7315693613) (lf 7315693613)) (lf 3219847)) (node (node (lf 1335331) (lf 1117018059967332392) (lf 1335331) (lf 1335331)) (node (lf 1777801) (lf 1103478675795738646) (lf 1777801) (lf 1777801)) (lf 2023655) (lf 981879282806915079)))) (node (node (node (node (lf 286739) (lf 6442876935) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 7822284272944942678060) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1103503964831989786) (lf 7449731143) (lf 7449731143)) (lf 16376365244)) (node (node (lf 1155085) (lf 1144030862041055243) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 126450683084852) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 999920078253801626) (lf 1103503967247908926) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244321)) (node (node (lf 10805764245) (lf 1144000075715117084) (lf 10805764245) (lf 10805764245)) (node (lf 1107989973884518550) (lf 1026937269984608340) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 125909316706469) (lf 8191029990041315360788) (lf 125909316706469) (lf 125909316706469)) (lf 3227993)) (node (node (lf 121506840682637) (lf 116553870114856) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305052832) (lf 1103489669972656136) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 958547) (lf 8560289140584953397286) (lf 958547) (lf 958547)) (lf 85770967089180))) (node (node (node (lf 1335443) (lf 954865384644313146) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1116987273641639980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632852) (lf 1103478676735262756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227907)) (node (node (lf 1302667) (lf 1026940568519524363) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 954865382027067450) (lf 16040468655) (lf 16040468655)) (node (lf 14832803997) (lf 1103512766159634536) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 14563942537) (lf 1144000075715215388) (lf 14563942537) (lf 14563942537)) (node (lf 855787295844221082) (lf 9371981933915436531796) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076870068535266394310) (lf 999900282413105174) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539297)) (node (node (lf 6375596059) (lf 954868679756480552) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 1103486371706159116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007219) (lf 7969876249829001691198) (lf 2007219) (lf 2007219)) (lf 9060122664))) (node (node (node (lf 11074084997) (lf 954868679756480523) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 864793387331960884) (lf 32438613270563) (lf 32438613270563)) (node (lf 47834326425623) (lf 1103490771497566246) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 1812127763) (lf 136348770959456) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1116994970223116346) (lf 11879702701) (lf 11879702701)) (node (lf 53332690051105) (lf 7010510420318724866056) (lf 53332690051105) (lf 53332690051105)) (lf 3277119)) (node (node (lf 87421711769747) (lf 954848889352650780) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956063) (lf 1144050653250650198) (lf 69823350956063) (lf 69823350956063)) (node (lf 1908967) (lf 7969849211738563002400) (lf 1908967) (lf 1908967)) (lf 3391859)) (node (node (lf 53328528793629) (lf 136347495612456) (lf 53328528793629) (lf 53328528793629)) (node (lf 126457193447558) (lf 1103489670777962516) (lf 126457193447558) (lf 126457193447558)) (lf 2023543) (lf 126452897726504))) (node (node (node (lf 1630343) (lf 1144019866924613643) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 981901273039798324) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 1103500667773452336) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 10537312403) (lf 1144040758250029158) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703188) (lf 1026926274868330560) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15504007331) (lf 8560289124092278980616) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 51129505521691) (lf 1144000075715575836) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325167) (lf 9150621013826612281444) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 7305703377987562766374) (lf 69826438291503) (lf 69826438291503)) (lf 3441021)) (node (node (lf 2886000675) (lf 1144050653250650152) (lf 2886000675) (lf 2886000675)) (node (lf 6107553867) (lf 1103490770423824406) (lf 6107553867) (lf 6107553867)) (lf 1693419988264583256) (lf 1026915279751708683)))) (node (node (node (node (lf 1106053) (lf 125353386082356) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8412580083304722071596) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 1103475377931894816) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086)) (node (node (lf 774704907278172292) (lf 125351037157383) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719399) (lf 1117018059967332404) (lf 3288719399) (lf 3288719399)) (node (lf 6510321755) (lf 1103503967650562116) (lf 6510321755) (lf 6510321755)) (lf 3260711)) (node (node (lf 12416458903) (lf 774704904257503260) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 981901273442500692) (lf 16711688377) (lf 16711688377)) (node (lf 1099004218327990436) (lf 828753600833699860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835)) (node (node (lf 8117288054694580748428) (lf 126450682724392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1103503963624030216) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 7969849220534656024624) (lf 974931) (lf 974931)) (lf 954848888546885639))) (node (node (node (lf 1089541) (lf 981886979388424203) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 8486484153190006341676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237781) (lf 1103489671851704356) (lf 121510599237781) (lf 121510599237781)) (lf 3318163)) (node (node (lf 1433759) (lf 1117012562409111563) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 9371900854828492554298) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701915) (lf 6124985639985762959368) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 972865490509791368) (lf 8412553052910864777244) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559227) (lf 1035947767908483158) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266164902) (lf 8560262110191096102934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424613)) (node (node (lf 10805829787) (lf 1035933474257109032) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 972854493581082636) (lf 15369674949) (lf 15369674949)) (node (lf 1859795) (lf 8191327254005001420868) (lf 1859795) (lf 1859795)) (lf 105562176487464))) (node (node (node (lf 11074183301) (lf 105562445103168) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 102261024309300) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 103367511432038939215151126) (lf 1044926381270302758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293453)) (node (node (lf 10403094675) (lf 1035953265466703883) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348640) (lf 828759097586614280) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440961)) (node (node (lf 120407060603027) (lf 981870486714236956) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 8486529214475047567450) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040878283) (lf 828753601907441700) (lf 16040878283) (lf 16040878283)) (lf 3375481)) (node (node (lf 10625612834976808796176) (lf 1035947767908483112) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1908935) (lf 1103503964429336596) (lf 1908935) (lf 1908935)) (lf 8523800679) (lf 136347495235595))) (node (node (node (lf 9740061023700435124228) (lf 116554675683335) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068262641749675245580) (lf 1144030862041055284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 104576584825608357357961242) (lf 1103512762401538096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162395)) (node (node (lf 14295408773) (lf 1144050653250650123) (lf 14295408773) (lf 14295408773)) (node (lf 12819308711) (lf 981890278326222912) (lf 12819308711) (lf 12819308711)) (node (lf 59930430972003) (lf 828747003226963980) (lf 59930430972003) (lf 59930430972003)) (lf 3457357)) (node (node (lf 10478164982626875818004) (lf 9371981903129110954012) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356162593) (lf 134700107522068) (lf 35738356162593) (lf 35738356162593)) (node (lf 2089199) (lf 891813892429758502) (lf 2089199) (lf 2089199)) (lf 3359103)) (node (node (lf 11476967587) (lf 981879282806980652) (lf 11476967587) (lf 11476967587)) (node (lf 7315480645) (lf 1103509462121775126) (lf 7315480645) (lf 7315480645)) (lf 1121531563521802424) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 136348502523956) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 954857685445673004) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916739) (lf 1103489671583268896) (lf 14295916739) (lf 14295916739)) (lf 140203773386943)) (node (node (lf 139275) (lf 126450683002891) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 1144050653250650164) (lf 4228243499) (lf 4228243499)) (node (lf 6510321749) (lf 1103503967784779846) (lf 6510321749) (lf 6510321749)) (lf 3244331)) (node (node (lf 14564139159) (lf 864776894657495068) (lf 14564139159) (lf 14564139159)) (node (lf 34638576050203) (lf 1026937269984690260) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 8191246162823429537812) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 8117414157133615890572) (lf 954865381221548072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 1007667) (lf 8560262124484747264048) (lf 1007667) (lf 1007667)) (lf 1026906483658555403))) (node (node (node (lf 4630585349) (lf 1026922976333217803) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1116987273641721900) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002018649834406036) (lf 1103503965503078436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3514795)) (node (node (lf 3288473613) (lf 125351037239303) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 1035930175722405946) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825364451415) (lf 7305586267904576503816) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 972878685320413320) (lf 7822284264148849655836) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559197) (lf 126450683084886) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498665) (lf 7969786158045244817434) (lf 57731273498665) (lf 57731273498665)) (lf 3457383)) (node (node (lf 10671579287) (lf 116554675683368) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1103466581033435156) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007157) (lf 9060401192))) (node (node (node (lf 1105927) (lf 1026926274868150283) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 954868679756480564) (lf 12550791339) (lf 12550791339)) (node (lf 66526426882133) (lf 1103490771766001706) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 1220629) (lf 1117018061242564708) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 8043735284817523802176) (lf 3959840803) (lf 3959840803)) (node (lf 6913040483) (lf 972878683709308936) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 120409073868947) (lf 1116978477548617756) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 9371981937213971415130) (lf 12953575583) (lf 12953575583)) (node (lf 15973761194) (lf 828759099465662500) (lf 15973761194) (lf 15973761194)) (lf 3473785)) (node (node (lf 106113677910173) (lf 126450683084840) (lf 106113677910173) (lf 106113677910173)) (node (lf 1908933) (lf 1103469879702585366) (lf 1908933) (lf 1908933)) (lf 16712130791) (lf 837764092583575563))) (node (node (node (lf 106507) (lf 1026937272333533268) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 126450683002932) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610379350219) (lf 134704671424600) (lf 122610379350219) (lf 122610379350219)) (lf 3293467)) (node (node (lf 10256777031044682629126) (lf 837755296490520604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405079) (lf 1116998268757999680) (lf 16577405079) (lf 16577405079)) (node (lf 59930430971973) (lf 828753600296828940) (lf 59930430971973) (lf 59930430971973)) (lf 3391829)) (node (node (lf 88521223397517) (lf 954857684640038952) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 1103464381204840456) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114718383) (lf 1044936279760633894) (lf 17114718383) (lf 17114718383)) (lf 3506559)) (node (node (lf 12013854883) (lf 1116987273641361452) (lf 12013854883) (lf 12013854883)) (node (lf 1495245658788495372) (lf 1103473178505953306) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 1007675) (lf 105562176487476))))) (node (node (node (node (node (lf 548869) (lf 5771788299) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1103489671180615706) (lf 6375989323) (lf 6375989323)) (lf 2007261)) (node (node (lf 1269899) (lf 1117009263874179083) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1117012562409111604) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410684874907) (lf 1103489673596534846) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 1237139) (lf 1026906483658653724) (lf 1237139) (lf 1237139)) (node (lf 1107989974287270038) (lf 9150620994035402981440) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 107598678058756990325784612) (lf 8560199054298754662412) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424599)) (node (node (lf 103914654638229) (lf 1144008871808172072) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 1103475376321282056) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958065) (lf 8560181054193896308774) (lf 1958065) (lf 1958065)) (lf 85770966990876))) (node (node (node (lf 1204363) (lf 139647305891892) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 94564443144236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51133264076821) (lf 1103509462792863776) (lf 51133264076821) (lf 51133264076821)) (lf 3162371)) (node (node (lf 385055) (lf 139647037456470) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 9150449853951027707962) (lf 11879702699) (lf 11879702699)) (node (lf 761885) (lf 1103509466550960216) (lf 761885) (lf 761885)) (lf 3457325)) (node (node (lf 14563844233) (lf 1026906483658752028) (lf 14563844233) (lf 14563844233)) (node (lf 105016045559979) (lf 9150611997831264501844) (lf 105016045559979) (lf 105016045559979)) (node (lf 108203214755541699262988326) (lf 8191102048734865047574) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440993)) (node (node (lf 6375612447) (lf 1035930175722176552) (lf 6375612447) (lf 6375612447)) (node (lf 5704818755) (lf 1103472078054785036) (lf 5704818755) (lf 5704818755)) (node (lf 2023669) (lf 1071965575314260038) (lf 2023669) (lf 2023669)) (lf 1144000076319801372))) (node (node (node (lf 4630814725) (lf 1144016568994218042) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 9150620983040286703660) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232775720983) (lf 101166210834470) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 1543675923) (lf 136347495694343) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 9371927876426256826426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 139652943790238) (lf 828752500516749320) (lf 139652943790238) (lf 139652943790238)) (lf 3506491)) (node (node (lf 85231410240267290920763402) (lf 9371810766343270563868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 1144039658134208598) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257893) (lf 8191102054232423186464) (lf 15638257893) (lf 15638257893)) (lf 3309935)) (node (node (lf 14966841503) (lf 6443155496) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1103478675661520916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2040053) (lf 125353386082344))) (node (node (node (lf 1122439) (lf 1116998268757737483) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1116998268757737524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777877) (lf 1103489672657010736) (lf 1777877) (lf 1777877)) (lf 3227925)) (node (node (lf 10182981046450943836164) (lf 1117019160485757030) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 9371900858127027437632) (lf 12550824099) (lf 12550824099)) (node (lf 15369789603) (lf 8560181037701221892104) (lf 15369789603) (lf 15369789603)) (lf 3260743)) (node (node (lf 1286173) (lf 1026906483659112476) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1117019159478976608) (lf 12819325087) (lf 12819325087)) (node (lf 892973) (lf 828755801064947750) (lf 892973) (lf 892973)) (lf 3375485)) (node (node (lf 2617548835) (lf 1144039658134208552) (lf 2617548835) (lf 2617548835)) (node (lf 1908873) (lf 134702523662358) (lf 1908873) (lf 1908873)) (lf 2039929) (lf 981879282806915083)))) (node (node (node (node (lf 548883) (lf 9060483124) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 864785692227010604) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1103509462390210586) (lf 7449862223) (lf 7449862223)) (lf 2089087)) (node (node (lf 3020136461) (lf 119855827861590) (lf 3020136461) (lf 3020136461)) (node (lf 846771849111306380) (lf 136347495694388) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990912328639266970) (lf 1103509464806129726) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277089)) (node (node (lf 10134659209) (lf 6862963500321660567580) (lf 10134659209) (lf 10134659209)) (node (lf 1581241) (lf 1035944469373567060) (lf 1581241) (lf 1581241)) (node (lf 128108474179749) (lf 828747003763834900) (lf 128108474179749) (lf 128108474179749)) (lf 3277145)) (node (node (lf 103914386137229) (lf 119852807651368) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194036617376) (lf 1103490769484300296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 958515) (lf 8560262121186212380714) (lf 958515) (lf 958515)) (lf 85765396856843))) (node (node (node (lf 1597587) (lf 954865381221548043) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 1144008871808516140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762974726246480931749908) (lf 134702523777060) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3252619)) (node (node (lf 1433739) (lf 1026940571136852058) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 8412670162993851039802) (lf 11745452199) (lf 11745452199)) (node (lf 121510666338460) (lf 6124949611188743929864) (lf 121510666338460) (lf 121510666338460)) (lf 3244337)) (node (node (lf 14564139169) (lf 7822257242551085383708) (lf 14564139169) (lf 14564139169)) (node (lf 855787295844155546) (lf 9372062998708729348180) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076870068535266394278) (lf 7969849206241004863510) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342691)) (node (node (lf 4228112407) (lf 105558888153128) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 1103489670241091596) (lf 14295802051) (lf 14295802051)) (node (lf 2023651) (lf 7969885257028256448574) (lf 2023651) (lf 2023651)) (lf 3489988619))) (node (node (node (lf 10000375941) (lf 954868683447631936) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 954865381221548084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 1103500667102363686) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 5570224147) (lf 139647037456480) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 1144016568389992506) (lf 12953460911) (lf 12953460911)) (node (lf 53332690018337) (lf 7305658325498614562824) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 102815008792731) (lf 8412670146501176623132) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 1026940568519573594) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16712016101) (lf 8191246169420499304480) (lf 16712016101) (lf 16712016101)) (lf 3424627)) (node (node (lf 53328528777233) (lf 139646433148968) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630405) (lf 1103490770289606676) (lf 1630405) (lf 1630405)) (lf 8523817079) (lf 126450682626059))) (node (node (node (lf 1122313) (lf 116557292945492) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 116554675683380) (lf 59926672416805) (lf 59926672416805)) (node (lf 52233044189211) (lf 1103503966308384816) (lf 52233044189211) (lf 52233044189211)) (lf 3277079)) (node (node (lf 14295408787) (lf 1144040757645852683) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 1035933474257289280) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859779) (lf 8781650052977196253192) (lf 1859779) (lf 1859779)) (lf 3342667)) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 9371981942711529554020) (lf 17114325151) (lf 17114325151)) (node (lf 1648378493358686254) (lf 8191147093527231856678) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3473789)) (node (node (lf 3422871587) (lf 864785690750517292) (lf 3422871587) (lf 3422871587)) (node (lf 12175256455500754599946) (lf 1103492969447112726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1693419988130267224) (lf 1026915282369413164)))) (node (node (node (node (lf 1138821) (lf 125351036878859) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 9150449846254446313516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107619411) (lf 1103478676466827296) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902398014)) (node (node (lf 85771370446980) (lf 125353386082390) (lf 85771370446980) (lf 85771370446980)) (node (lf 4228259887) (lf 1144039658134208564) (lf 4228259887) (lf 4228259887)) (node (lf 6241869909) (lf 1103509465208782916) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 14563942551) (lf 8412490002516081475612) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 8412697198885266473044) (lf 1531963) (lf 1531963)) (node (lf 1099005867796758692) (lf 8191102047635353419796) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440987)) (node (node (lf 8117414157133615939732) (lf 136347495333928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1103509461182251016) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 8560145030894435418160) (lf 974899) (lf 974899)) (lf 954848888546885643))) (node (node (node (lf 872488965) (lf 102263641866298) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 9150566939844758159404) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 1103490771363348516) (lf 119311307415701) (lf 119311307415701)) (lf 3326211)) (node (node (lf 95668115947654) (lf 1144034161180262490) (lf 95668115947654) (lf 95668115947654)) (node (lf 16040452263) (lf 981886979388653626) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701911) (lf 6493920521460625080328) (lf 69825498701911) (lf 69825498701911)) (lf 3424565)) (node (node (lf 972878685320429716) (lf 8486340029205837201436) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107373) (lf 1117012562409111638) (lf 12685107373) (lf 12685107373)) (node (lf 9076870067985174806694) (lf 828750302701420570) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 10805829783) (lf 1116998268757737512) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1103509461450686476) (lf 14295801989) (lf 14295801989)) (node (lf 1859763) (lf 8781623064364780814404) (lf 1859763) (lf 1859763)) (lf 105557411561483))) (node (node (node (lf 13221666949) (lf 981890277923356683) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1026922976333217844) (lf 11745468587) (lf 11745468587)) (node (lf 103367511432038389123694614) (lf 1103512761730449446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162383)) (node (node (lf 14161191059) (lf 1035953267949748324) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 9371981919621785370682) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457315872) (lf 7010555456314998652936) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506497)) (node (node (lf 120409073885339) (lf 85768350122012) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 9150612001129799385178) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040681643) (lf 7969741127546529169444) (lf 16040681643) (lf 16040681643)) (lf 3408249)) (node (node (lf 10625756950164884652048) (lf 1117012562409111592) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630345) (lf 1103509461987557396) (lf 1630345) (lf 1630345)) (lf 8523800663) (lf 136348770959400))) (node (node (node (lf 1188972292462395396) (lf 116557293027412) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11068532859376786292772) (lf 119852807929908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825608357357895706) (lf 134702926594110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195163)) (node (node (lf 117108525670533) (lf 1144050654123114616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308695) (lf 8412697187890150195264) (lf 12819308695) (lf 12819308695)) (node (lf 57731139264581) (lf 8559982881516640485388) (lf 57731139264581) (lf 57731139264581)) (lf 3490125)) (node (node (lf 10478164982626875817996) (lf 9372062967922403770396) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 134700510175258) (lf 175926223028272) (lf 175926223028272)) (node (lf 1958063) (lf 909828290939273254) (lf 1958063) (lf 1958063)) (lf 3383707)) (node (node (lf 12013838499) (lf 94564442865708) (lf 12013838499) (lf 12013838499)) (node (lf 5033730061) (lf 1103512760656707606) (lf 5033730061) (lf 5033730061)) (lf 1121530463204868280) (lf 1144008872412823596)))) (node (node (node (node (lf 1138823) (lf 136347495333899) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 8412670155297269645356) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 1103490771094913056) (lf 14295916691) (lf 14295916691)) (lf 140204243271902)) (node (node (lf 253969) (lf 126453166162006) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 7822284280641524072506) (lf 7449468971) (lf 7449468971)) (node (lf 794717) (lf 1103509465343000646) (lf 794717) (lf 794717)) (lf 3260715)) (node (node (lf 10805747849) (lf 954848888547082268) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957909034) (lf 1035944469373648980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616103) (lf 8191327227616722354196) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 1302559) (lf 102260353220648) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1103464381473275916) (lf 13624729795) (lf 13624729795)) (node (lf 811091) (lf 8560289146082511536176) (lf 811091) (lf 811091)) (lf 1035913683047514123))) (node (node (node (lf 1409392645) (lf 1035930177937129530) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 1144008871808598060) (lf 57727649128487) (lf 57727649128487)) (node (lf 9002984002601856041108) (lf 1103509463061299236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3383707)) (node (node (lf 2214731785) (lf 125353386082400) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 1116994970223034426) (lf 35737416605737) (lf 35737416605737)) (node (lf 105784551419033653416149022) (lf 8191029983444245594120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035)) (node (node (lf 1269787) (lf 864776896133988380) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 136347495694422) (lf 12684992669) (lf 12684992669)) (node (lf 66527500754985) (lf 8191327230915257237530) (lf 66527500754985) (lf 66527500754985)) (lf 3309929)) (node (node (lf 12819095707) (lf 1026937269984591912) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1103469879568367636) (lf 1630279) (lf 1630279)) (lf 991349) (lf 5771689995))) (node (node (node (lf 73735) (lf 1035933476472012864) (lf 73735) (lf 73735)) (node (lf 12550758563) (lf 105558888153140) (lf 12550758563) (lf 12550758563)) (node (lf 66526963769431) (lf 1103500667370799146) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 46732801122323) (lf 1144039658134208519) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 954868680561950784) (lf 3959840787) (lf 3959840787)) (node (lf 13060754226330580041762) (lf 1044936277747367944) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3195205)) (node (node (lf 6862900449933387776138) (lf 981870487116922908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 9372063002007264231514) (lf 17114341567) (lf 17114341567)) (node (lf 15973564586) (lf 7010555471708161441828) (lf 15973564586) (lf 15973564586)) (lf 3506553)) (node (node (lf 12953329823) (lf 136347495694376) (lf 12953329823) (lf 12953329823)) (node (lf 1613961) (lf 1103472078725873686) (lf 1613961) (lf 1613961)) (lf 2040055) (lf 864785690750451723))) (node (node (node (lf 221195) (lf 1026937269984591883) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 136347495612468) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510733373595) (lf 118759604838488) (lf 121510733373595) (lf 121510733373595)) (lf 3375389)) (node (node (lf 1252047976952643590) (lf 864776894657396764) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12819259559) (lf 1144019866924875840) (lf 12819259559) (lf 12819259559)) (node (lf 59930430971941) (lf 8560036924712169029644) (lf 59930430971941) (lf 59930430971941)) (lf 3424597)) (node (node (lf 86322065875085) (lf 981879282806915112) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 1103466580228128776) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114718439) (lf 1071957877524906022) (lf 17114718439) (lf 17114718439)) (lf 3539327)) (node (node (lf 15235080355) (lf 1144008871808237612) (lf 15235080355) (lf 15235080355)) (node (lf 1495254456089526284) (lf 1103475377529241626) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 1007725) (lf 105557411659787))))))
set_option maxRecDepth 524288 in
private def p29085 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6e3b186ec8db31b6c36c46c98db61b2235ec6db0d791aa636d86a88d131b6c34447298e561ca238dc72b0e351c2639587088e031cac38046f78e561bda343c72b0d0d1cde3a4873c8deb1d2437a46cf8e921cda31bc7770c6d137e36784de8e831b3c3a047118d9e1c42390c7210e8d1cfe390873e8e3f1d1438f470f8e8a1c3a347c7450d1d18ae3b2862a8dbf1d9436f46918eca1a42302c7730c091da63b886048ea31da4302474b8ede1812397c76d0c0916963a885a48c6f1d2c2d244df8e5e137a009c637002518c631880128c5b18b4009462b8c56004a313c627002539fe05f805f1cfd196e031865a9c7f03340308e3e9d3f068474f4e598b8a396273bc5fb1ced185e2fc86169bf702246fd45138b92144a11ac06b0469098604482609b9f02246e745f18b8e17c221ec5cb0879025604280948137021404d45178b92145a28ac5c90a29110e2e58442887f172c21f443b8b9610ea220c5cb088117ce2e385f28beb171c2fa4161810e05820afc08702bd058e04381629d430ae405b4e7f9cfe01c274fc07f019205a40a34e7989de00ca353c7490d4d065619d828883270654305819284ab02040d5831d04aa051a33dc1ab00c639e2163c375058d0f3603683cc84ab19ec12a469f83761322312c5750c4919ee34f867a9d3b182c1c446ef8d9e1bba33ac7630ce93a6e06380fa9d3300bc1de4e97810e070405b4e9584263732749c1b7016d3a4601883bc8cbb07cc11240ab8cba02aa747c1e1072138b61ba81d48dcb1b84320465b853638b232bc089054e02da003c0ab0cae196c3b187530c821b9403980070789197e03582a9016d15c6055865f0e421d1c2b84e8d8c8a1a72317c0c10816148431746618cc202aa1a8c61106a118be124805f0c5d3a2e32b80aa8e9b1dac3a685a49d13017c11c803b00e13a1e168838c8d5f19143574697817e08f414a86969c9b017c01e807285930dd41644e358c2215c234bc05f1c9a1c8434b822b001a001471a4e4d80be19243388e4c8d9b1d143664e858cda19e2350c7210d411bae36786ea9d0701441418e8183ea087a32cc659015539fe72481d49cfb0bd41c64e7b85a20a32328c05f0172024403986450ca139e606680fa849f0c741274e77892a105c25984749ceb12cc5b24e738102093a731c5bf1cc539c615f837c9cdf0d241bb46c18ed61b0234fc7450d3d195635087210ca939b614382d28d27021414386929cd71d6436a4e698bd6399e30287570ed61da231ec63d0e0139966fb84d29cc7173c2f54e618ef21c563b587148eb31d6c3ac4e5f8cbe02aa72ec7090e561df237ec76b0df9396e2e282d705d9185e2eb84b70c2d396616b82ea9caf14ec6e647758eee1dd471146658cca1d943214e3b8b8a0b5c72b469580c6197434a80ab0ad608c234dc251015638ec34d46998ec61a62724c68d0c8b1d4c322410380c202ac72481029caf0bac0ff83208d7f1ddc35f4e558b8a0bac71085ea8133021404c46ad8d361ab4162464f8eca193a715ce2b058937462d286051ba21d2a729c63f0c2d39462df863f1c451a4e02880948c731d9434d46358092012c0cd46298dd602ac31c866080eb1a4c34b86290c6a190437480749c8f196c055462f8156195c32d86290c5e190437280759c8e01d2727c7530dc93936038800301f51ab63b286ac9c97022c05b46338c6602aa336c7530cd9392633687530cb518ce319865c8d6318d43584e47800e0f1a334c7630cd139160388e29815638a43204e438e8a19ea720c213167519be370868a8c6718cc33780fa812f021404b4e319c621a4a71fc1a901f538f63b186928cef1d9433b46e18ec61b8271dc7650cb138e61c183709c6f19bc3a286949c6b03ec0388e338cd238c63b186409c5f1d9433242298c6a1a5a110c221003608a2716c1ed045538ae05586ab1c531d8c32b4a2f8ba628ba713cdc10bd1389600e8031043d18fe3ba863f0ecf1d9c3024165810e05926e1c5cf1b85383e2bc862083ff383c35f41fd83fa07fc2dd431588d2171c18a85f48c7b18f43af4e238b9e384a702ce050d7d38863ab86b58ed61ad231dc7590c761b541bb4e1f85760dda70cc60509aa38643b44de39bc600ca70ec46b1c05386e26886fd1c331dac3924e1783a20de270ac0f3032d384e2fc86168d6f1adc1bc863b0da938463ba8e0f8eee1aca706c2ed1bcb18146f286b68bdb16fc2f6474f8e9e1692705c6830dff1d6c37f47138e261ddc33f4e098df6381e3bb87129c0b1ddc3aa4e038b8e154c2f847058eee1c12700c6831bff1d6c35b4dfd859e02da6fdc2b104c137e62688df78eb21d6c39345118b9214420fbc1f703ea0cc26fac359065937ce1cf83f29be30cdc1984def838a1312365c7630d9537b619d860c9bd71b9c6f4c7450cdd379e30287351bcb1d6c3b64de383ee07e42dd4d0d9a3e34342248d1c9bc306ec2624ddf896a13526eec0b103c517de2e385f69bb7171c2ed85f487e7022c1f94dd981160e741f94dd78c0a0ddc3b4876b0da5375619f860c9ba711cc30287131ba31ddc3b34dcf83f609826e6c5bf0bd614143ab87338ed61cca6e5c2771b93181435387490edd371e24a84749b8b16fc2e785f90a6614dc29c85691b8717ac30a8dc18eaa36fe3bb87749b7b107420f80329b7712542fd84b3082e11ca2f4c5bf0bd1) (q (ReplayFast.packedGroup 6 0x11641fec8b1095210ec1d283fc9e7b12d423b4f3b80fe020c208841b08f222c279cc0dd08c23ce4216841311393ce619388ef0b9e3cde3808f358ebe17b2799c6ff08593cc61d283ab1da22352797c32711de3cb62e785ec9e5703dc2204f2989ce13940194f0589423c12793c45f11393c9620d8488864f0c9c4624f23859a02da790c5751dad3c5619b860c9df3125c77c4f138afa02da786c5750c3d21862e985ed0fe339ac1bc478381e610f237cc0e102f1163637c86a904f10c9e2c68603064e1e0c363871b0fe21e7c3438f0510c23c0e1af87ce8fe301fc04184ad09563c0a3c1c78311aa16342f1807f0102159c3f884e30aea18842ae834304b63c52781c8b11df2220a420c34306f11f3e2f18f0e8f07158c2c643278b1a1f3c19388410f061e7c2c6860300fe02042e48f030fe237b440d886105ae3c1419286bf0cfd3c0e2b3858c864f178c78188d50b92183427185750aba0c9c3104f038b1a15943f88575066e096c30685a90ab93a9612d855c8f0716343c187cf8ac623523c1c58d0b92183419f85670fe1163603f807d0102163424984a1093a1e7c44185cb0c1a0cfc19c881b0fe2210416b83250f9e1b122c6c78300fe01f40408f0d0b1a22c478988611d4a2104781860d0b5616f42e585c70b5a220c47484611e3e3c143cf81571742122c5ff832d09820ac477a4f1f8d061a243ac8f1d8c0a16442f64f0380fa020478183370d0a1fc440d87cf8d4e09e410687ce9e37138c2894ea59d4a17f403f80811e353c4e03f80811e2621042fe881b0b8a3c5a78dc81b1e2f1d9c16b86bf06493c4e2f18f128b1f399c2f4458d9e1a163c3cf85fb00fe020c2c6860d0b7a172c3b388831c0e3be22c6c5fb00fe020c2c684790e361da4752c5c51035163603f80810b1a168c3b386050d7e1a241928f0510820cd4430458f8bf63c342f1807f0106163c77c847708f2220c258858d0b96188c30683431d4a3c5a2c7c07f01021c7470386c90ece163c2de83250c1a0ce44204f1984b60caa78bc07f01020ce478ac32310813c3603f808300fa3c343cf84ad0956220c4588ef90e321bd41ff4f0d9e1a218478286850dea020c03e83fe9e1b178c78688411e270d647874f0d8bfa178c03f80811e1a0c8c788c3431e1f15d43104f0d80fe020c36386c90e3618142e1858d110611e425488b09e170b5c1924f099cce17b2783cefb0d05186e30d832c9e0b01fc03e8f009e070ce478184a10f3d3c0e03f807d06721e7c780c1d102ed3bfe73b8efb0e2d3bf60e5838a9df71d642f64ef9882a11e277bc08308121caa77ac085016d3bce02980969de301541124eef878e1b940384eed837602da775cdeb01f9193601f806101763bac3a486690c993bae0b880909dd317241124ee7807a030412480709dcb13a42ad4ee3807a0f1c770c6e500e51dbe0de80d902bd0a6e0d780fa83db030411e829b03da1dba76fc053013139e62788e789dbb161c30f4edb8472196a76cc4ad0c193b5e2f1861e870b0e14306438385560e0c16947718ee219e276ac4b303ad194601b86509d1337a432380729c63079c7448e3100c53a3674680729da701a40e180b69da3138c2884ecf8aea157a766c37106723af2765c4950e5d3a4e0348e929d9302e4763c03700e53b1614f8e469d8700ec0394ec1809e025a75bc0511d6d3afe32080769d7b0b84198435786ae02da75dc2ab1d73071c05b4eb7850e026275ac1c71d413ace1ca83c49d63070c0348ea09d5f138c2b04ead8cea0522755c2d7063d38de3a586f5080108c671b82309d5303f4753cde90c61063e0c7860c8323064404b4ea58d7e1d9a284c5c70c19039628480e49d47113c07e4e9b8852039a745c1f7043d0e6e1cd83cc8edf099c01b876e9ca7014404b4e518c6e1aca71dc049012d38d626e8dcc9b8f0cf40cb4dc39bce08aa3bbc1d50ee71a343b8c64500e51dbe1288e8d00e11db630286d906f11dae03887659c6638fa0c5c18b031a1832356c29304ca07a435682508ec71da439484d087f70fec37b87688617013c0c2809686070c0c2d9830a8eb7103c71a47538bf2394a34ac2a30d2918be14a862e80eb019403a4255853a0952127c081049d0b2614b82c88ea317e4728465180fa19423a7c5f91b851d260d18e9a8e8f01b405b469783461a5a284c5fd1c7501c602f807080ef017c03b407380be01ca03cc05f00f111ee2fd847a88ef17ec23b44738bf611ca283c5c10a0d08ae2e08508828f01fc0a3406380c608aa128c08104a1052603f8148879301941e443c780ca0f1a048c07d01210f1603283c4879701941e5414b80fe052a117c063045d08c60318230845b018c11640fd80c203f207fc06101fd0406030810081f7018407d42ef8b8a0bba176c5c505d90bc62e282f08863170c218442f8b8610ba216c5c308590bae2e282ea87df020c1f745eb8b7e17aa309c5f90c250c7e2fe831e88f317ec23c44758bf611d23a2c5fb1b8d0c962fe8324864717f419143218bfa0c822f7c5bf0bdd10ae2e1842a8c2b17e430a46198bf21862129c08104a5142e2e0850a8a07170428145058b8214123a1c75b0e9d1c1e3ad87068e6b1d6c39a473d8ed61d42378c76b0de11a8e3b586a28d031dac340462d8ea618b2386c7530e19199e3a986668e571d8c74546278ec6189a376c7630e85) (ReplayFast.packedGroup 6 0x10a40744007805a00641124001800e00040058ee0a08f0e1c0f150458b720c2226bc1cb09ad01d61ca83c8800b001403a504380aa03e250dc567143541062ec85d30bae2dca750c0671d41018e0f382a100c540fe0fa8222a07b106c2454e278b9e389c3094ed79dae0dc281dc25b051140e603f8065088a06b43148eb2a06f158c2814fe18ba213747f085eaa06b40cc43b845f10dd40ce230845d112140c62b18dcca05f125c20a842aa05b1bf439284d8a057184c6e085eca05318ec2f750278ae614c2812c48502c1408e10f85148f0f1ee43c380e10f5940862d885b90619407e03481389d4706c4751446f88de052280ec1b101f53cd621280e68e13174c22987091e69406e01f816f01cd40660be8096a02f1af417850158ba617b2809c5eb1c420bb2718c2391c6140463ba8e62a01f055c170832c9fdf178c7f74fa3892e3e8a7d5cfab1cb507c62cb82ec83df07c40f78636a01b18dc3aa40098dce393c6f48e47001203f2805c7a103a22192804c4dd0a0514d635a82f08a6314d42d78530a00f173c3094feb8bc23faa802c3491c45400e35a82eaa003084c72c4eef8dfa1c94008c49d09a5001600880051ddd3ffe2ed85f299870ce46614ffd8dbe190a7fdc33b05a20e427fcc4950ea50c462ef83110be53fde209842a9dc70e5477148d78ffa084c42d46af91ae0baa162c6af058932fe036806900ce33a465f844919c93fd623585df1c053fce36c877e998712ac0ab81969983330411f8cc29a8709041248d429a3712ac3064cb79a3632dc1208d129fe33e7c72d4fef80d601a41b48fed85c20c326aec23d047235727f5c06d00d615e429a4f9980d601a41af83029a9711fc1f945598c123e62116c5570ab214b203ac075045935260f382a304591a866a5823d1a911956274852c8ca7178c3104003863a099c32981470006003432a46538cfa390c3508653049e0014048435183660a941a84655852619527f4c1a9019a03f27f3c4851be53f961dd80550a293f8e3f885ee9ec30cd47b04fe18eae1ccc2814fdf88ea1c4e38981769fbb0cd43064fdb8af2178430f4fd9879a0fa27d0c5950b2e3e827ebc5970bd53f560dc8f6c9fa7173c2f44f57893a3d5a7e0c4e11f813f4637b87389f9f138c12b855c9f9b159c0478fcb8e961bd42014fc9892a12d423943b187620ee40194e9980323a627e3c565041e0afc13d4fc580a602527d4c5c51f5117d63978dff05d511a623485f49f870ed41f44fc18a921442707c5e11c1d3efe26e85c11ba13dbe7b784d29f7b022c04485af0ac13eee75387489f7316947dbc70108553ed619e8fb38b963b627d8c2151cb13ebe2b486149a2315cc2c54d0f811602247574cf19a22343c0b58cf08fdf022c04487ee9f5b0bb47d5c6bd0ec217b23f7c5631d5e1fba46bc6cf0d711f4646b87cb0a761f4246bc53f0a82235a7a7cf4f0c093ea66f28e589f4f1d5c7d2c6b51cb13e8e20a842c9f3b022c04384a91f393e8621682ed1f3f1af43814f9d8836123a7cdc0170052087a73dce7b0676021400b8089005237b47cccee9051d3e5e3a586cf0a053e561478f93802e00a41124e7b8c1602140448e7a9f2317f439e4f8f811602247674f858d7a3e127c6c2d71c193e2e25a84749f1307841c54f339e661cba7c3c8d508553e163b085ea83f70abc0fd82349f070aa47bf4f818b26167c22942738b8a1ad439e827305e1080610082030b753dfe0f982349efb026419f80969ef714941e54f7984fe02627bbc1bf0652057a7bac1b9016d3dce153827d03ea09823bac7750ea93b8677083c49cc3398423a465584ce024432a8e729ee306a406681469edf1ca43b44e9b808a3a6a7b6c089056202da7b5c42908c5199621480730cca039a742c1a9028e3a1407e44eb89d617942dd4f69852607a413282509ecf103428e83c69ecb0ca46fd4f639bfe1b527b0c35305c20caa7afcdc11c253bf61a18efc9ebb13742824f5b8826116c2164f5788263d5a7acc7290ef93d5e22d8617085a3d4e37f877a91d3177c2a785f28be30d0c30b417382e623a42a9817311d23d4c2ef85f09eab0e942154f318ac63cc27a9c17308d623a27a8c41b08753d3e34481789e4f171c6ea48ef8b8a1d2a46ac7010ed1231624a84d2864f12a420d843c82e705cc3ab8f2682e705cc46a8563118a127c19388ef0b7e17e439e4f4d8dfa1ccc281859f08553d2e2518f318756100223dc4bd08f522c620d844091070d24191417382e6231240dc5c90c1905ce79387570e2a05cc45888831e62206a7a4c4e31e7715442884f318aa23cc240dc1731e4e1d5c38a88b11106127423086fd0856168c35a855109c6144c10382eb103522c619388ef00fe020c24f8f3b1e7a22c425483b508813c9e462832711de173c79385ec9e8f12dc22f84d28f3f0ed4221417382e61e7c25188828f3f05cc07984a70f3d05ce0b988c49e8b096c6f84f438962122a7a0c45d1e6e10b279fc3390c193ce6271855a9e5f16b4306489d86860cb20b9c1731e72220a23bc4ab1e7d05ce19388ef02e6106c79d88b1113a1c5425a845f07fb1c94268417381ba01fc041807d02e603cc3cf81790d061a1433f87590dea381c7978459099e11dc1fe4f3f82ae122a0b9c0dd00fe01f479f817301e61e7a79fc32711de020c03e86850d121bd439684d91bbe))) (q (q (ReplayFast.packedGroup 6 0x46ce39e8725235d1b8e71786e2a363381c23a4e1b9c3640ba8d7c4b709a146b678e91ab80a6066a8d4c20d13b1469e1d885108be70c4c2f951a58e7a1de43095189827e462258ac4a31629468e6fc85eca34310543a24f1d8132066a58ac49f09322c52784cf1d0d7a0bac2ce85971e113e2e20a8f8a9faf3f5c175519f8ba22a6a8cec2bf06ed007e043801f23313f2e0ce808d1f95466e8cd8a8909662a028cdc4b7096a29da836c5bf20d94666196832f0112465e17382e9006546560438085033538362e28e0c9e3b1d8478e519386b2188a8c8c5cf1f590ff625983fd1b7541c68388474a31f12dc22f90d5200d463625680f308ce110a6e8c0f31ba1432620885a32191462e16a82eaa2730d4c89c50d9841a0baa826c4bd209943268648440a14b105c86c46a5a14a1a928c4c1cb032d44c62fd9130a30f1cf48c2c6d306f9460e0e8917502f53bbe22d8eeea30309b4178517f8e0e1c5a8bece6322f737343ab85a120051abe2cb86aea2f3037422c90a3a14617ba8bbc4dd0a76174481851758b8a1a0c3448dff0c0a1674176507b894241ea8b9c41708e5434625a90d0a2e308541098980a2df0aa42c5516d8932127c5a844ed8bca13b42dd516b96ae12545b15169842a084c4c25167897a12d459f5165a2ca2d4424d896aa2cb12542508962a2c7126454151618b7e3c228afc5a31f91457624c8b4ea2b7173c2e98b38a2b317442e98b4a8b1f16fc2c751579cca17b28aac08f1e01454e10689daa2a30b841b2832aa29f129c24f896aa29b119c21e5149893e45228a5c4a712094526253896692db127c253896ca28f127c5b25145893e129c4925143894e249a8a0c4a90836016402a8440a27f388c44ec13f113944f615f8dd6a2772c7450e9049137944e6187904ea26f171439e463b8c7617aa199c2e1066544d62b2873c9f6f3edc39c497b842a084c4bd46e98e421ba26e8c1e1033913de27b8dd0a25b1af489651338e6a1b52898c4151f0d44be25e8b3aa25b165c1754b4188ba2d02895c5c50be944a61098986a24f12dc309484183962102892c5652247085472bc4dd0ba2395a70fc3431c3d43168628b1ca1d317e42e790e8a243117c535511f9eb62bca848c4b7212123a618988e8a23b121c2dd4f878b863e1a88dc2bb1bad44662008fd1045543c62e890f0a22f014404a511588c243a282fc4ab0672417a80bd0170c09444e22e84611675444610a82f0a04700c400e9022a21f023c200510d8b160aa4169510b866a0b841a9832ca213372413c4e37811e38da811c3a3073a408a883c5510a25441623080e12165440e25184a7093e253249ec4a71279252622f8948a20307443b650ff8e721cec35e870121ee0bba87ec46121673e8485950fb88ba29e21bdc6890db2074419b8df1065604fc1a18f0106f6023415d828ca1f303843b490ef05da1c0487bc5a3085d43d62a68530a1e713842a385129ebb084c7ae50f18a7617aa877c6bb0d7a1c04302859b085d43b62b18d42a1d70da431250e98b8a3c22777c4b71dde3d6a861d0c316c5439e25b8f6ea1cb117c58e4ebd82c23af2871c45d12ad438617083670655437e6f8832b037e05826f3cde70a09382e7058f5aa1bb07446a850dba14617b286cc4bd08e5435e2eb84bd0ea543567ac84d0a1a7134c6fb85e8a1a312dc5994efb8b9e3bea867c5bf0b822a52866c5bf0b8a207281cc5d32071432e0df837087fb1c541fe50c981ba0bb2863c3431c25431622f8b0ca187116c5a250c18b460baa85fc1db016d42f609f819a83ff07fc7554f8d8bfa17147c64e058692398c7028eaaa1771c0439c4e219cb6388473150b9840607d4289508ba1161dea85bce110c2942d618380d9837a03640b050b38bda41ce3ab86b50dfa41ca858c207074a1452857cdbb1c123d6a843c5f9210d42b63ab85eaa1570d0c70b41f18e7a1cbc3ab8dff03e217aa854c1d102f5235646a842ea14f0d9c18350a59bfe0bc2851c5350ead428620a8fc8a13f12d4808509d80b2089274ac5411d293d062098f40a137007411250999e1607fc72c47758eea17b284bc4b709a542561a48ad0a127174c54050918c2e3d64008502d88b603840e8902d1eb53d0607085d31e81423e2e785d714fd423610e8514a1171d6473150898b7e170c53950878e7a1d5c7314e278a42389a842c30f0605420e2fc873d0eae3f4a840c46108b6228283fc7570bd141f62188f9f05e141ee0e88174a0f30f8c1e98530a0ef035407c5075836a078a839c42d20e3168c1764f178bfa3c5a7a7c5c301c23d3a837c5f90b9e3c22836ce670bdd41ae230845b14fd40e622f8f089fbf126c7ef4003852e000a7e6c4a71f993c7e2df8f1e9dc301147704fe1881640e26a1c53b1fc11a866a186a0a0d302fc0eb4ea1810a3a8280dc0c920353dee2068f7aa0cf0aac7ba4e85819a3a1223dc41708f53cf624a8f3c849f0a7412742c981860b22832c40907dd1d3e2df874e9bbf12546ef5025838240927adc49d1eb5418e0dd81e28e9301843a44df5866a37d23f7c5670fdd064602781909b9f0abc6e750618a4a001282fc15720bb122c2dc8330a0b701fc0408f0aa0b30acc05b50578bf21d2a82ac21504f1414e06e82f0a0a31d642f5504f85c20c12826c5d70c251ebe10787aea0970d7c32950498a7a083c2b28f5c9dc3) (ReplayFast.packedGroup 6 0x1ac0348e1306864212467c7c3119e12dc25a888ea4e73fd4939527588ce35e2939c30f0b8a1f0c03580691f320c0c479923f068617342d7849f0ea6158c46c9271876a3cea91fc8f3096e22828fec0f302bd455e306833d02bd42b624e846122ad2326036806b1aea113c6bd48c380d601a42db85af061122fe2fe82d70c6d224635a85fd05ae18dc39e84932191203e036806b00d234a41818525247d1f0e3e1880f1fea2322407d26b118617448fe880f215921de168858a901f1bf440788bf09c621da407d26b118613742e88563101d21de4488f3b074a0ed443b903524df128c7fb526d8eae1bf47fb526b80da01ac2a69026a42301b403580690bca48442db830ca4d30cdc78c480f9d2a203a933c3b51f81495681a888508b623228f2c4ab23c93a860e38ea0a0770cdc81d51ef895647ba8c2c5f924a93d462548f50a19f1714867475b854a1d6a319c0610c6500260308008a303068c91a4273a30209c62ff827104e646128c0c73d0e5e1b4c6ff918106f944d62e091349eb313447ac8e1285970b2c05b51cb89321cba2c0c5e10b0218822bccfdb0af2383c2a391caa4cb4734707526381c2396a700ce011cb51fc63f885eaa4c30ab4776436386c60d8405b525fa3761c628b1c1d10942134a29bc55d1b9e14da766c0870116123a272c5b10b66036a00fc339010e022405680af1d9a007a1d9c49f22c502f627283b30a21000e05e8002a4bb0d243a95131892e44c292dc5b70b5e0c1a6abc5cf1aad49660e38370a42317942995199a32e46628f6c49f207146662568dbd242200ca820c4e70436144a6c5c03302a646626b2d04123d933ae6b28ceb0472362a85bc349216e396292bc2d71b6d08461088e589b5708346d543fd892a0ff292ac5fb0bfa2b1a929c5730ab949462b3872ea49f092c7555229849648a2926c08701120cc2925c349233936d6251849f164136b66da8daca493127c2518b22a46f022c91b5247838e0cb26dbc34906410b4e05782d29b6b36d43088db6a3df05548f7524589921232921c2a7055a1572920c4e321e615cc7b9855ca47f0d0c3a74f5f89c6144c7af923d80b21442688c5471a2148ee05a82d2a47306fc0b25237873a00ca841c5bf210548d606380fca4670cf440d523187420fca917c3392459143e271850ea45b12b440d522b857e275a35bc6b705d548a62b4855ca44f138c28a50898b8a42226abd0411aad3f4e08e830c856b0ad411a4d5382fa05fc09e4d359aa633ac6ce8d350d2e362a38cc34906f109d638c86a704e938467088e589b5746747b18e589a9b138c79c856103ea3f4a697cd811b2a33846a686971a5d36866d08da90c2236aa912c1510915484690880f10672054c06d8117032d488e2f28d6f0b754886154852e9ea73d4c218507d953a41f4597521f807201ca6aec56704f5335666a8cc71aba355290ec20d1cb1486e57283491565485624f873c9fa715842bb82609ebf138c2b08e810a25365e2e78fd306863d7a6b7c2e31add36160e2813a99ab485466a450f8a1e15726b7c2e50065338e6cb8ce3047a361266dccdb1ade09246694cdb847e090466d5219856e08d26e0c5cf1b81485e30986190baa2b541a48b06a057173c8155215848608dc66548cf919e22dc25988a6a427222c22d88a69b27337c6c9823d1af905360a680ed03b6064a908c4ad1b7a00cc078843ca41f06740cd81db02c948360848134a417076c0e45209956a396453a52078b720c1278bc5c51e2d48161a4831e99ab35a46ae8cd4800301940005203838a0c0a900c1b906e1417682e8d69048233528ffc5df0be507fe72c834903fd143e19f84e30b9215842878511073a346c1f951fd8f8614fc46151fb8f6a14fc42f51f9869220de41b84b7106147de7d38e628a1f0cfc28785850511143e2878f48a3eb126486b51f380d202c41b88302a3e3174c4e751ef8846122a8acc5eb1cc645628f6c5d11695467e2f58e63233d417611f82491995009619f84e304b6157401291eb02ae12ac82e832f057218740e38ecca3d7138c12d856107e60e7479d508ba116401a0a7c6990d1500962e491eb04b6138c2b0855d01160fcc012825b067e0d54197814f06af15dc05b435586aa0d5a8f5c4ab1bd947a600a802500ce01b41de83e8a3cf105424b91b0a2fb08548be51e582ae123a6abc5d516913326664823d1aad478e35e90c0a36346c43b34e5d8bae39743094e618bae12f420b8e610c2547862518b1ca07316fc81c51df9bfa0e428eed1dd087917d62e085f4a3bb037470646af8d5e141289fc4bd227d476e2a089e09cbb397422a51d78aca475a8e7c5c1239d44fe3ab87550e2a36fc89f84748eeb173c3ba4efb8c2e3bec3bd51d988be118450c51d78b82085439791d58e6a37fc17882eb01ba16848df84409dff117c77f51d38c2e2d128e8c6a30da5473e10a8f08a39b15e47ed91cb9d76162a8d0ce072341472614c8e2a93bb14ec2a089dca2ff3e7c217471f882e45fc23a44bf81561c7c25f51c78bae105c25e8e611c25274624c89d0a253085489451c58aa60c42894d12913fd470e15f8276a38314e42f951bf874a08aa352c2150d4a09e28dec6a90e7546ee7b182eca2ff45fc22a51b988b2134a2fac2150be946de2ed8e1ca36b016410f4dc18bda370430a4eff8ba63bfa837c5bf20dd)) (q (ReplayFast.packedGroup 6 0x19ac33b8fab028d13ee7fa87c3103a117c27d80f30f1913ee40487c3016200840b381611a7e05043fc910b0e4d0f0e05884c909f6186c1e147279bba43743fe461b9fea106c254848907d63d4417c87c30c3649e47fa90cd074a1f0c2fc84a1076a23642b183fa8c37117c035841b0952122c058806900421e0c0af82e1251e0c321e1cff508361f0c06e82f9100a22841e1879924fe112c16b91908787173c20d88050952122c09f80dd016201ac034802102ce057c30d885103a241ec1e1867f05aa36fc863830c8c37172c7ee44fb883602c426484a9091604fc3e180dd05f212dc40284fb0e4e059c3fb88a10b9e203c428861b1f59203e783907a8fef01a403383151bba0c4c09d4727883612dc93f82d72322380c91f44fb8f8612dc20d80b1099212a424580dd09f64a2c428461b80d60b5c89c883689f7133c26584b7083612a4245813f1ea20f0c16b83b524fe225c83d856322e90f0e92f82ed24fe1aec343907a85f3177c3e182f90786117c27d8804889711643c1903487870be422585b10f86186c1e1900a8c37112c17c861b1bba178c319c8a10f8602c40368069247e132469184491a9d186e17c85b107870f0c45045239fe61c621e1c4590f06495217cc5e305f10f062d985b102ae11dc19c861a85f342143fb8da31fea1f0c2e682f924ee221424e841308a61c1c39384d085f3112c3fb8da321aa119c8428da31fea1fdc22588c9016213241e085e511ce0f0c03580691a4e4354479881d0f0a1f0c033888505f20d0c1a5834d060604bc0948d471a2e074c06f863285f342447ab8d830396037417c8132878342146d18ff50fee23cc40e90cd0f8649dc4428413093a17e43c285cd00ba179447383c10a4a148c3098e5d0ef21df437e874d0e523d6c40782d909a6038c7dd527788961fdc6d1846721ab02c42648ff511e61f0c46485b100da01ac86a8db91b12221493b877d0e52458c93cc7830f4142163fb8ff51141368e2ef87f70f86178c91f4d2b80da01a46d1844f1a5523267fa88648fef112c3fb90850f86214425b85e310d51fde84287f71191455e24e84d89193178c46747f7a2ae42143e188c9092612a425585cd0bda1d5c35a87f7220a21bc25b85e311151fde25887f70f3123263e1908522ae16c4258848b027e49e40e887c3096217342f687570d821ad446487f7896e1fda464c5b111920c8493f52798f86127c93c48c98b6223241a4927e8fef178c3d387f70fb149fe3cc8477106149e62e687c30bda1d7c39484d8a2af42148ab87c2a4e716cc2d8848b0c160cb28abc5e324fe2012842d0850f8534a669488b68fef169c2d884770956211c90e8dd50fed42162e68f818bda1d7c394849f09a134a62f6875f0e5212542684419818e106422a4ce98aba092c78548c98bc6229a37dc1570b4b0ce4196451b87d6156a225d27922ae178c22588c924e633a42e685e5061e42141a18353230a1dd42df88a7111623b442384131a520b5c37d87010b4a1c143af8f810a3617a2674c0b1099216c40348067004200542338d3319d21e0c04b81611a1234fc01b80b90eca01ca93cc8c924e61f0c22f84fb89f6179444d4783895a1e0a8abd27324f2455c9459034a2af4a2425485a71fba02c425492790b4e00848ab528f86861dd2946c6c106414a2e058806900ce0084187908506a6057c0f080f302654a2693c813f0162178c22588c90f8649cc2e6806900ce0084944830f210a0d0c1a98e1302be1de40f086c102660c8406e88311eae20b26fcc49d1bf14a26453888b210a104c2df85cd068617941a988ed108e17f416b83210d861d6438387430bd2146c2295279a4e6112c05885e3099216c424584a9095640d4010801501f2124c46487c300d2019c8428343061e04cc0e584d30e4a1c8c37e8dbf1c4634a4453508580d601a48424cef828239da672c06d00ce33942928cee8897178c22551fd895a03cc8a6480f819e031c21644fb8b9a16bc036806708b240d427d83e90a723cec3de88970426137481844fb874a0ed4876889686430b5c190444b8962232493988cf0896229c27d883705ae17342d8806900ce203c7d680dd250a49e43cc480f8162008422c903509520c9c8fe848a89f701ac03483532109112e407844b0f8612dc939845f119e23242df85cd0b5e16c480a87570d6a1bf494588470bfa0b5c72c8e5b0e9a081c06e92890f4e12ac946888b093a3fdc1d284fb0a2b1454470528d88820ed4470849f0ac640e2945d2730f86117c80a87570dfa12dc46784b11192169c2d884770f4e4a247ad888b09523f72944c0dd01c24a0c445480f861e203c93987c308be40543ab86fd0bc612dc46480691a564a1e2338d298f8601a4033888b1eb60374070813303c21e9a407d2730bc6179444d88a7061e01b403580691a523494290880ea50b038406e886f2507119c19348c98bc61f0c40280b10992208c25b88c900da0c3c6d248c98f86201441184b701621324939845f250601ac0348d27100a0c3c46452839c4e179440c52818ad240aa713c5251c4d49ce9398ff5103949fe25b8822a4fb0cf468d4777817e1dda939c5e324e5435624e806d00d636246dc90d524ef173430985250bca239a939c7c324e6177c479923f1142221492a9276a4f3078493c527b893a134293cc30f026549de24e90d50b9a) (ReplayFast.packedGroup 6 0x2db2461c39f07991ba6374856e8d5f230c2c986ae918745ec2f548b78ba238d2453c0e1094a42ca447c4b31189222e02c8e91044d211e02c82268bb7176c2f9483788be3bea418c4e90a5d203e0ef835d071d20261f884888fef126c39e47d98b7e129c84347a786763a1a3d0c059246d1e3622e926d1e591e162388d388f0306d404380b68ee306d40af4727837238e2391c05f1c891a5e01c80c902d202fc3b881488cf706c422392348ccb102c75940e98cd638bc074463380ce3ae22a4c40507320f1228ac0c903420522101c2610406156a27dc4cf034e41a225dc0390cc911ae04b844d803a0fca21ac4e30ab90dc62ba858a85374a3436941ef8aea1572071c4a9207902ce255850880c7396c7cf8f5a80bb1f0c03181ef00ba02cc4118459202a12dc3af872908ce49ec40040b385f2018c0f7805d01c611643e190150eae1ad42e98435025204bc14d87d911da0c3c233888b093a44143d380b31986233c69440b3816602c41b88847242239642a4821311c10a6e22c9015096e40ac2b4829a886b0be403181ef00ba038c22c80b109921f0c094812f089a12dc9408434889b038c097812908b21f0c80a87570dfa1ad405980b100d601a43ec830f08ce222c24e91051fee1e9c1d2844d119e330c1b88847061a39642db820704261452226cdf9202910d6035806900ce12dc81584351a4e351c66983c31a2d10d603680690a4a33946a78d311a3a0f0e05f874900723a2214dc4b708b237e4036806b08ce43d444040e388b2038c3e190150eae1bf494390150eaa36fc03580690535038e059806b00d20f0c8f9405d83de018c22c82f9100a038c06e805d114e173c0358fab227220c218ac4e91d49038e17c806303de201418a805d914e11644288f2d0ec21b643c087c301621324036806b00d2019c02e846710de127488290b301be038c21a844d097612e423583791b820ddc0e982990206391c727864500e632ec7bd8cbc88d72144035806906863fb48fc444d80d601a43ba834306920c342dc927e886b229c3e1849d1e5a1d7c39488cf09a10c5617c806303de201445387c308b20c54233886f1bf23cb218ac7c3119e1164233886f093a42cc9428799062a12ac0f08dc6862b02c4035806900ce00841879139026607840af41ef862a07bc450431580c602c426482f90f8602cc0358069062a03740948ff511e620741818309068616e417086171eae210c1b88779110a4a2c36080f3086a122c19087a1028222ca18ac06305f21f0c18a846b11e648fc1878467110a12742eb84591eb22194035834306923f4c1708842862b018c22c87c300d2019c09981cb03de48fc18a846711090f0e1708308862b23cc0358069093a134c3918dbf0537185c118c343060507be235806380c602c426487c300da01ac03483150bf20a6c2df85cf07863cb43aa8dbf09f612dc30b8db91b1234cc68682a1089a389c06381af01f607bc11844fb85360c541e187c300c602c426484fb119e0c9c437849d1e5a1d7c394806900ce04d40e584d889f701b403580691b7236246998d1f20561dd4713840d0796031c0d78eea87870c5414d85cf0b7e1f0c2fc806300da01a4033845f206a0c9c467888f026a12540e583c3076a18cc44b43c387d214e42f58df709a90a6e3e183150bf2018c034806705360f0c25b845b1fea22148668135064e072c459849509f60d0c26a87250e2a39dc09f867b231a10fc22187a10b72182c0a0832d108519ee1da88d90c67158c70c44fb8c2e1df43948dde87870be41e1429b862a018c05884c905f20a6c1e1ce0311410a6e3e185f900da01ac034806700ba12dc2eb8ff5197e36e46c48d331a1a328c3c28039089a031c09a81cb0536221419388b3092a134c39287230e2a36fc0f78dbb1cee185c1cc8ea70cf50a6e22685d7096e17e424e84d30e4a1c8c37e8dbf03de3fdc30b83951d4e0a6a18ac06305f201a40338135039613ec45387c308be174c80a875f0e520c54467832722ae222a18ac4d3215a12544458327116d018e17c8063104618cc1e1831489f7380c47943c3914e0f0c06e87c300d601a407987a71c0623cc2e98fad202a0b543b086d9061e0c34855886a87871f0c22f83c2862b18cc03188a705f21f0c034806709f6117c47983150cef03cc6ee813a89f7018c45380b1099234ac27d463380c6229c06e87c32426222c7ad87010ebe229c80a83c39fea23ca031c0dd016213243e1806b00d2008400a802300c603e40b383c3096e32fc7fa92551b1234cc6d481211aa202fc31982a10d2e38c46cd8d63043e098c14386511a1118ce25b87751eae22121e1c06301ba20141e1886e8c37127487e43c38f8612747fa908121662282031c0b109920be43e183c3119e3fd403188a1111e125403580690c3618cc1a1830d05c220c41a4830f10a118ce711877d0e5203cc187879910a2074426a461b80da01ac0348da51af60c0c461834320223714290889a80c70f0c46780b10992018c05884c909f603cc30d451b8ad2146a27dc06d00d213ec696461b9fea02c426487c302420c3c80586331aa113ee6d484491b49018e27d8cbf0bae1f0c06e80b100d601a4010845f1b1234cc30d816702c234fc71f867104521dd486d823900c5186e2eb87c308be01a469984fb01ba02c401080f302c234fc0d480cd1c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x35222a1cb970b9216a42d385cb0a3214b42a183d31726444c8728dc09a03041c01080270b4e16b483390bf060e04846804d1982522e22689c45d151d34062d685ab03c606dc0da80da99f7169c2d681090619337e0fd8f83051d334e13f855c906315cc4184cc782060024662c00f078933066598d611afa08e466f4cb39966090411d8cc6996735541238cca996337c40df832a995f32cc6608cb1047e32ba660c241049233ea659cd0119a632ca65cd05d1b251a863508cc1198932de2638f59016d32d665b8cb5197208f468c4cb59a2608fc65a4fd1931625ec4d94fcb8ace09e27ded2430aee162a23ec47d1bb13eee07090f71c19224e1a1911a90e321c422e8461112521c6438845f10f51f4668787d09f5b104c22e842c8fa3022467f87d091571d042db8d528faf126424f88aa8fa31f443eb4f59815a022c04392449a2709041248d1299f302140138017010e03e409081988e830cd49264545806e151467c87410c953d3604784029e3312848804f0785ae497a778c5df23813b6620b84749c8307448c347d79a1e1f5a70ec2e1249937ee04480871b730b846f847d78fae3ef470e47d791ba02243eb853d19fe23aa6a9c08b011215826a7c4110b3e46fc69149338c0622de2a08d4e85d30ba456084a112610ba624d849512650576017825b05d23abc6f8815d07e51e661dd908c8af7096c19b844b812e0a3a1f0c4a10e790f262b2827b237a08aa1c3c2b90ab90abe1d58a7281d70e1c2bd845901ba03ac1578c8307c210a445b43878b8e16ac3cc844b11410abe1e482af070e0aec0e5857b0b8e172c6a98db91622370456d837d0da61b5435a87591fad36e66a983c9055e0e1c15d81cb0af617242e384291b7211845a28af1139a084c1be86d30e66400c2d085069b730f2415780eb1b72224c0ed8dfa9aa7171c2e58d52855f171c2e582af1aa7390453542af9db20f2409580eb07aa0f74157866b0ce637a471786eb0c8e3bc40638f07171a10a474d81671aa53c1e01c8073014603046348eb318cd3bc65be8be50072030403942af9db20f741e4812b01d616a42e58f071de22df45f28d53137621c411e90bf17c20adc157855c9e0f031c07f4efb890a3782778c42901be03fc5f548b78b92171c2e58b11161a37042b188b70a9a2c3a76cc3c9025603ac2bd8b9717ea31c401c80c701823b62775c6070c12411c8ca8dfa9db301cc320866901fd37ee2d385ad20ce197c1864d638b122f92117c1e7047208ba075c3c90af6045464180eb08520f7463c40eb879203ac0f08d538af617242e58dfb1db229aa075c3c9022a044c5c4857b190606dc2e483dd03c631e42148dc101d630bc05c80c104422ea41438c6281d7059c1e4811502262e2401c857b08b212ec039800f0192190c3238c030dbe38bc3878d53075a03ac2328ba90ac6358c3284ee1964e084c4e14ed9961a370475343e1827231e41f08c82884f2644545820f13ed0f2621383c90b8e39068358a789b8b45c48a98a3a884f0f24070857b084e240c6fd8dc504263a9a213c0dd0792109c214857b0c0e172430485c7033a02347208461139a2d141098ee09c8315ec2e48ed91c82271a770c56308063f442854ed98b92171c59d8b3f1d4f158c3574a198b420baa1e4c45901ba0f2409a813d0af63b642e485ad0c12171c2e582f713762c445868ea7162636946998aa91e32286276cc5cb14d53a9e17b87ce9b8317242e589bb161a084c53543c98af63a9c2bd83e7190604645fa80c7230219ac33986df1c5e1bac1ef83d7192e327c1ca8dc107913ae6370870a9d4f0f9c6134e958b92172c58e89bd042629ba743c1572215399e74882248dd31ba41e546e58dca152272ece6721e139162b28d629c73096c7b04e358dca01da713c3cf07aa325a6fdc5c71bf537162e48dc514f537ee53f85c70b962c44070895c9bf3171c2e580b7206a22826e2c0e112b115ee2e385cb0af610a46e2457b8b8e371c2bd89cd1bef11844e3457b884e14e406e85c90b8e37dc53f8b4501c214f44ae8b490b8e22844529265169a17e42d485a71bf2076c2bd90bf2442162a6fcc5c90b8e2d142b186070c1216f47e54df78b9211842a08b3a9b8f171c2e58dc59b8a2c422bdc57b016d37162e485cb161a15044dd4dc18b8e172c2148045072a0eb47708b11137613742b185d11d2936e62e5895714f2038458547998b9621bc3cc80e1100932762248447193936a6274855c9b4b084c8fb4da389d215fc2ae4d9b87d63b926c4c5cb1b070cfc76c4d63842a1aba6a8cf4d20fd353e10986ae9a8f15fc8254d3f8382491a65ec05f00c2019465e4d3783e63bc2699c5cf0aca45f2698c80f06be3c4c3294d2d8b9612a43064d2b896a401a694c0490131349e02b843a9a2f44741984cff89d2494a67acd1719fe33d206bc0d501ae122a691c4ad0881347e2b98ee49a3b182430381969a2f05c467a4d0d8b62481a684c40d20c133e605c8070974333e45fc8171174133e60b78169174533d667c816919e933fe0b78d3699e727944cb821513093396106820f1529334e11e8cfe997f092403c4cbb806e0242651c4e3248602da100c20104c11dde0d18776964b08046fd40058482148400248f3873210141e348e18d620b22423c08100fe33ca286c50d108d233e0268511044923165b08b2508c2) (ReplayFast.packedGroup 6 0x29c07d866b0c72076c82390750372302c1278c8a83b709fc62f85a90b5a0b34131817d1be2302c1278c8b03de1c9a038c5cb004e00dc03880d1010a006c5e4832903b6344c63e81170b4e16b432f8308865301c401b8085059a3a4c03882d103c606e43ad40d1830a3582038cc19017e006c01b827f18b207a403882471906161464280d10c823b0a068c29f04c61a641284071983202fc00d803704fe31640f4803b0576098c03886410c861a6433a86910432085c1948167079a03740bf8c03049e068473f83770da61ad472d82ed01a2051a1e6c06f027a0f6c63c85010b12320a194c5a91de631e42808c830b0a157207fcbff17c6305405f876a806f182400d8207051e022401385a70b960b341688263006e037407f832901f2005402b83cd0172194476384a70c821d1c7bb85891d763b743c3816b184e13fc60e4787980e13fc6074747894e02e403e805f0b4e16242c386210e8e13fc6138cad191e05ac15281a50cae303c39581c1081e32aa27fc5c90b8e172c123850113ca26fc4c990fd09fd1d1e03e8c87193230740d282a502d61cac603840f1d2e325227fc5c90b7a3a544f0899113b617e428084ff21f10f362e485c70b962ebc2c48bb7048e14044df89e51326241c252910513b50ca601d86070c12059c0cc8651174616242c380bf176e01cc12386410cd20ca45d681a5175204a40888bb3173e150c080432997722edc04485a90b4e06fc19487471dae14b45d88e970a3a1f3207fc08902460484086875b037203fc0b386511766150c6fc40ff8b9603e400a8fd4806f182400d8207051e017c01382d104c600dc5ce858700fa02e43288ec717b2059c32080ff177e418c5ea840f20ea2ef40d6872b054a2f2c0dc81e281ff059c03e816b177a3ddc5e581a5054a1cac77b840f17a240945ea40378c1201bc30382d104c600dc5d3819d0f0e042490686070c1206743c385870b12006c01d820700de16a42d383db07a6016c07f852d00e6337c3208cfb0cd206fc5d083cd048e315c48447878b0e1624304801b040e0a3c04485a90b4e172c16687470a5a337c32b8787048e08e46294ba7825e04545d38c28988311240754c298b1217242e591e91dd52e9e2c385890c0e16a42d386090b5606ec0da81b9091633ec66f855b1be614b201bcba90ca2059c0b8816f183241d4601401b803609f4669401b9a12006c02f8609059a0b44131828f174e022403e80b9006e01cc328864102ce161c8318c41187a103c7498bdf03621cac15282a3186630a40dc806b1ed9358602780f8818b014c2e485cb0189342613f8cd38b52161c2ae401b859a0b4400d80bf017230447368ba293c701641de410580ae03e2062c39d0779006e2d4858700360414608401b803616242c385a90b4e0b341688263018a14bc296806b008e0f4c4f18c351cda07cc7748baf00aa19440b88bcc93c716a4669803d00de278c0f98ee900aa48324f1c19f00d6098c61d8ba700e61944320816b0cd22fec0848e9717be30f42238100818b161c2d480c50ecb07ec2ae40c58b0e16a42c4801b018a041613e855c818b17242e58c3f188230a461a851f0482278c1d589c0803716242c385c90b52169c16683cf0a5a006c11a909d187e310461b8c2905460904684401b8b92172c00d8e90808f17243048f230cae02147ca40278b9200640038047020a034c06a8027024203b40628bdf17f6304471f80bf1bd2191c7638097174d03162e485cb1d32011c013810501da048406a80d3003203fc0628c070eca2faa07fc0bf0172025c5d140c58b8e04140698047018a17242e58d611d861904334854301fe37045fa82470a0226fc4f2846113b5370615d8d629ac3009c082812901aa034c0238c0b17e21d963b28ec2879b2fd471f8c0e804f358408280d30eb6071c64080470042009c08280d30b92001c61780d518061d6c8338c19017e2f9c062802f1d86190432386691b263a8c0b58c7b17520f3413f8cfe9b2706a46f48e430d1e03f476a81488eb7169c2d68306820b011c2e48007018a16b42d58d61033e041406d81b50eb62f045ef8c11007203ec5fbc0bf1d111d6e166802d1ac216b42d5810501b606fc2d38047036a0c3411a85190382031401d85890b0e1d6c3208ec300ee02fc1238c268eb7067c33486ed01f62fdc5f4875b17e5358601080271e45029e053809f035e38c464582f5189d35260da81349a27150c07540478b12011a680cbdf089230da2a1c5c70b96150c680845b08be29ca680c5430b8e344c74a45438b92171c2a18e9508ba2d8c10989de8a8717242e385cb08b6117c77040478a860b340234ca1889211145f94c91888e03aa39fcbed19362f3c64e80ea84772d242a089ca808f17240038021004e00b42d485a70b0e0f5c1ef83e50a5a02dc11a819f020a011c64b8beb192230d46498c4b18ae112411d89ca808f169c2d4852d0b92001c06285c70b96011c61f8bdf187630dc62b8449118a0eac6e340478b52169c29680470e7e32b45fa8c9f18a6018407d839503ce14946f481730c611cfe280873f18af315c28f85211941315e62b851d18991cfe2e485c70b96278c462823b189d150e16880190b92001c062802f005a172c1668b83020e2df42c48587172e2e6c6808b81034603ec33882290e7e0ef45c685010a8608d45c2851f0476)) (q (ReplayFast.packedGroup 6 0x664027819683370154028819a8a071cbc2cc850297430cdc12d815d004a437a5cfc33b1a592e762b3856314652e6e2b38a36972f37642b04b918a964992314c037081a18a25c5c4c3038e383a147c25b066e0a3a5c3c21305ae39525c2c5c51bad2e0e68f8cff1be608b25bfc10905c2429a18ac57306292de61d5903696eb16646e64a3f84960c7a484c5d316611e1e19f81968ed7084c4ec475b81163bb23a3c33507151cfe0e084c48e4f16c42dc83068d5b48642ae469185a20e22218c4a501c23fc421846718ace38da32dc567011e129c884464d876a10fc2da8f3a8c57105c89f452b867214aa2dec54d10ed16162a089c68a5f104c1d584a3085514ae23b8d3f099114a68ed8b6489ff096c2b044f986723eca228c5fb0b86479a1e6c2b91ee90c66061831887370cf41c6432988be118456d43198532391a17dc48507e50b3628c88c2854714a429585ba850f187c2d7855a849f0ab405b4239817e01ca117ccc51d4508a614f8250801300241e242199bd2191c03c4217834a0a5c39541e78c3a13220edd19d1ec643620d7ccf519e1046e84a8b028203292c51f8461144503fe19b8cb0819f2b944a280e114cd01c62559224808f011c6ac82971ab5011e149829d1abd009e06186ac8037006c01380711702033c090812f022a2dec5c98b7d01d611242238b8f172a01b402340cf803601c45c440478376011a038c07100ce009c2d385ad019e04ac0988119177e308c5ee80ff01d6111c1868c25038e011a067c0271832019c08980271832169c2d683070372011a062cc3b17be30dc6208bc080e3009c092811f183100de1ca8f66804f009c01b801b00e2046c17d8b8880e3009c1e985890b0e009c01b801b0b52169c2d68609059a14b47c18cdf03f608d40f280c500e20c1a062c13102522df45c78cbd17062e1c5bd80430102031c3a4866b0c560e541cc8b8d018a2e42038c2f507ca2e22013c0370b52169c01380710b12161c1eb852d0ec901c60e580cf0275009e01b81cb0036009c2e482fb05ea01c45be8135171634dc5c181010b96098c13f8d61170e05fc0f481db16fd040600d8589172e161c5c18b930b9216a42d386090b8e337c29683cf0a8604045c64071806e16a42d3860900e216242c381af19be0f5c29641af824a0f7c5e6858917ae2f4c2e385c9050e2f042a181018a02371c8898b4480e3049401b82f505f6098c07f8bf100e2322c3a4827f050e19ac62f8c3b0c7207a414e825081ff0bec2d485a701d616242c383d70a5a3e0c6898d00806f006c01b8b8501fe313c622812502322f0c5f080eb08920f5c62640ff8262311201bc037019f01a40848046806f098c68480cf006e03fc0988be70c9a049c0988bc881ff04c45d44037819e342413180370b4e16b407f8070806f033c1ef85870b4e00dc0338d090b5a0b3402380ad02020c3431981bf0e7e32840d780eb01762e720d7cca101d62f645e68bd5177a0a8c7f041018b4e16b407fc1250611033e01b8d090036169c2d6826316fa2e3c5bc8309034619345bd81291726112408086730dd6161c7bd8b9a806f342400d86070b4e16b430485cb04c600dc18683d716fa2de43268b7b19f204a45c9806d0b52169c2c485871d762e5c2978b9b172a147c22380a7899e2cf2038cbb317e219345e940378b4e16b4184401b8b12029c05f8071019e0bdc17a803704fe006c01d802704c63b0c32086430cd238f434880ff045e08e428c81e70cb6086463085210a0231741cd8c5a81ff172c5f087491c7e2f0c5fe817f1ac1029e03880cf05ea029c01b827f003600ec60a8c130472196c71e8ebe819f029c038801b007603fc08e8129019e306c5df8bdd035e031c07d8de90c8e1624613824700ed033e03880ff023a0aec0678d63065201c407f811d019e2fa414e81a5017e006c0f480810b5a169c186806b006e00ec1318bf51d86091c32086430e461a64348824f0432011c5ed850103822fac5f980c5080e2fba067c0bf00360ca40f485ad0b4e01c407f811d061a01ac094803b0b7a098c0d183cd16ea2f2c114829d177a16245eb8ec3048e190432186990cd21a4473980fb0202085c10c80470632033c72d84f903821acc5ea84510c6d0f3605f801b00763a243a4432980e203fc08e8129014e00dc13f801b00762f8c5e28c1517ee1d2207fc0a700e200dc13f801b007601bc01385cb06520f3409a8d6102fe13fc07f82470b12318227fc03700de01c4053801b04fe0ca41e681350b96009c6b0817f04c607a42c280bf09fd161660d8bdd03b62fe227fc03700de01c4053801b04fe0ca41e681350b96009c6b0817f007613fc5f48c050ed6091c2c48c8e89ff006c0f4803700de029c09a85cb004e35840bf826309fe2fc460581db83b638fa27fc01b03d200dc03780a7026a172c0138d6102fe00ec13184ff17b63a3412744ff834a006c01d85431d1204021e6c11105f62efc5e28bcb178602fc14e8e308653029c03780dd026a48340348046845307a471f866b0ce218e4114824f0799029e03882d1022a04bc090803704fe006c13180a717a62f145dd854303d20ca40b3817d177a38fc7428671063a08a41e6cbcb05ea3b6c5e14329a08e41d40cf81b9177a04045e581db8cd618e412740a780e20b4408a812f006e09fc00d82631a26317c5f881e9018e) (ReplayFast.packedGroup 6 0x214417c8e0310ca1ff47e9886b10b6217c03580670a7e39a43ab8fef0d6a20a472d8e5901ba081c46b864d0aa2212c2308cea90a31f0c7e9886b10b6217c42888c890b715347f548519fae154442d84dd10b61ed442885d31fc23fb27ebc851176e1d5c37e84591fe2216c7eb8ed09fe31ed442885d31fc213cc26e8fed91ae40c27f0c8c91fa621ac29c8feb23f53f5e1d283b524de212a7e9c60f00b93ee62dc84231f67097c1984f9f80ae46aa797cf2f1e8933ee033901e8403156c2b082b30401235667d82ed0b3a168c46a4f95895a110a7c5c5e31b891936233864c9f13139c0f985129f070b5c35a8e590e9a081c26d85129b8b0da47874a27a3b2289c22e8a1c884f37142134f7b82823c5a7bbd19b1dae2a0a663c6090721002e5ab84b516c50026663800b00113dd62dd8481890248c27abcb63168a2c9c7ab8b70919f17042e18b268cbb36f4220404d87be19740f988cf00993d662148762809b07cc11a9219009a087c7e782248cbb154432e4f4f81ea10fa18ec31d154d0eb6214804507593d0e2dd84238846108401948cf809a089427088ce9bef11746fb465d809a1972234c3130bbe11a2799c05104493c9624f914a9e4717e42fe8ad89e13158c78b4f0789e209642ae4219843203f2780c33704b60a32775c5c5094a038480b4ee98846036a76ec08920b13b6e2238fe8858b030412482c51dcd3a763058e9d079a0e4276bca91097a29e276ad12f16c93b1e7d385e89d8730545474ebf99ca26a274ad12913323a46107821313fd3a260c9819d095648e2739c40b1be938d604082931c8d37d6759803d1c69371e2a88df520820ec23d2c25b08691e7e2b1856714850a1619f8337127224ac19d89450f3e25bc142870b040e0a046e3479f867e257414289730bb21e7c4a884a3082624ac19b893905ae17f47394285867e1e946698e8912de43cc1428d109d130cfc3cf89510946158c19f895d12560cdc49c85fd0b8a0cec4a289770ece175c1a48dbf0d7e18542b48337067e24e419d894512563a244bb8da90692493a746c13f05353a2619f892b066e3a2449c479f8f3e0cfc933896f12d624ac19b893905ae0cec4a2895d1216084c17586b31b7e1afc5d989771d13383c1a18df91d551e7e19f89730f3e0cfc495833712720b5c2fe914f1c1a158c4b78e7f89c649c23cfc33f066e24e4495895d0c1603743cf80dd25051e7e2ec82d70bfa258c8b284170f3e25bc739c5631f7d371e271843503de15a46e34e6d8baa12d47094c0f8282303c93184cf23421aca735c5fb0bfa294a0f8c5bf03e1334e2a68cd29cd3174429f85ea9ccb0d2471b4e3d8526030c34d429b85360de271bc3791cd6398a6facdf50a210a2e125828a9c63084c7d240f9805e007407c4e0192760bc26ebc0150042019c6eb4df9849633fa607c14101c2303a6facf29043a145a6f1d041234d24ee52d893b01c22ad26ebc0f90271000e0b780029b9b126c0ba86830cfe37fc703907085170aec1454dc983a21c62116cd1f045a33fa6b1ca8b124e07445324c1398263cb2607ce01181d0a860708d62853b0a8414e8d669b8f25dc4b98dc18baa42da218c431128936960b487189b173e7c1774d6586921dd26b1c1d11e0d357e1f3858a9ab704fc7a14d5982c6123a07ac0ef01ea00ca34bc1a10d2d166601e859883cf071c0f34d578bae449a6a8c5411b4932fe0608cbe88df06b42374cd399a6383a37cc4a50df1315e2508f00800706ac001450d88ce315a0fcc1f90a19065616881948ccb1114332451582d21452407c30f101d00ae3078d56803f00ac00f4cc58bce331269fc4a91e49211e03e88469a6f401c90b4d138b863ee2684c3391b1534062e28f0899f7170c8774cf98ac6446267ac4a5205933c62528f4e99bf159482a46a58aca1a92669cfeb2399007e00b801e998b173c6b244ed892e3e2a171c2e309d932f62529104997716fc2e28a868e7f121439f4cb180aa378a656c2671975326616b900c990b06fc7b64c618b6241122b8c1b30c2215c262fc49f075611846a843f58ed244c438d83f508e51e7e233879e890716e42d89193090637d2188c54f062131761e7853098b7399480a4c59883647f2386c33d0e19315e07a83b7087d135e26b87a698a7175c1a48e6f1fe6384a620c3af087530a624d8141236130562df9086982739ac38c469186761a42607c0e1094a05d2448cd43074a43c43ab88910ea9251e57380e1128d09ee04784a71b9209ea602c57f1dc92ffe19c84ab02ae3c725fec56707c11a6e040869a840b097c1024bf99ace0c746b84bf78962038a5f1c4dd16f12f7e2e18f3297472e8c3114bd98b7e39a25e8c213179928fe1a18a3e8ea317142fc873d0ea243a436984cf06f12f362e2874b0c0a1b3c35e8bc2978b159410a87330d6a2f0e50c8504977f136c2c98faf0ab913361a4906f1e5a1dd43b084cd0db21c625decfa71e592eee24e91148c5301943144bb9820e0c325dbc45f20292ece1a48616976339e42b04baf8346075a5d6c5b705ca0b8c8d34ba78a76174472a4ba387160e24930862082c7057c0b181c109111c361878f888e17154478d40a388c61c2c38686e10d1a0f1405480a303ad1d8e20584cf088a0f1475c8462848f091c28080771ffa0eb21fac3f50ec5166627d8e49047112ee06484ba832f))) (q (q (ReplayFast.packedGroup 6 0xda40114d1382aa3ba2684c343106d235e078803286bf0d7c46b465d81e21972681c45f139133ee81c89c899d7104c0708d8b0859337625b845f205533460e88cc9896e08c265bc13f238d32c606e8d229947125c20a917f1cb532662b18604990b103c7154c7f896a3fe22d9c4b1027e038a101c57504063c3a1bfc5751e1e18942d985af06fe0cb2630c4ad1e7d2e2e7ed8b8b0989224626e85d10b7e2242389c71308f1080e10187bc91af178c18788d698bf0e947ca4c5b896638625d8c5391c8900460088fb88cbb004432e4bad80223b725d1c0111e85108e0088422972300447a74b2580223a7251fc011196103d600880f491db00446e348e78022378a46cc0111909235e0088ba291a700445d848c980222eb23adc0110eb522ce0088b9086af00441ab48b18022392a3d0c0110f41093e008824e879b00441e648a18022488a44dc0111e51225e0088cb6910b00446984579802215e2440c01119450b2e00882ca86c700441b1478180221e0243ec0111e2521be0088d0890d7004485f486580224662430c011246d0d56008835490bf00446b7485b8022477a428c011232d0ec600883b0909700447ea46578022195a421c0111ed920fe00890669077004477a482d80223bb2414c0111d69208e0088eba903b004474b4819802237f205bc011016d00ce0088032902b00446de480984b61ef2402c5751d4a096c2db85af1d9e37c439f861e9003159410a8eea8ffb116c7c347f981c2018a27ac011067a12ac7c7860d0b4e0d8c7874021804213d427e8d128fa73e1c2ca91608f9b128c1d580b10b2616547db90368f8f0fac68f47c388c2340229bc4e90a6d080e158820324622c923dececf0bb207ba3dcc7b906e10a1e008857506e23e3c143855b1d7616bc78747b98022178c3298ebb0c3d1ed619b8f2e8f630eec7f284408f5b02547e2804f08811ea60088423101200ca396c63d0b751c0e70b9163068620a233bc4e303dd18f60088e788bb313bc1f9437f8e7e156a189c45f23450be62fd8dd2846f158c27b405d840e2ef2008c011061e00447cc805c80db0dfc306406b8a7a4022034c4a91161008e19c900e802b11b41f94011802a01b493580110626119c02e860f1fde008c03488d311ce01ac44d406980220c4c935806d08ce01747f78023219a01a440e88d91142221442184dd082617642fe900105ae3942034c011062649ac036846700ba3fbc01182f9219a39a42e887570eaa1b040348815112e21f441d84130bfa0b5c31b84db03de28fc787406980220c4c935806d08ce1f0c02e8fef0046174429f806901622002034c011062649ac036846700ba3fbc01180678ac622da011d0cd0fa61eb43e387cd0f721ef43d890f10ba2137420985fd19310056036926b00220c4c866806900ce00543e987ad0f8e1f3487885d10a76137472287570eaa1ea435a805d1fde1ec42fe82d71cb618dc06e81351bba1ef46c484130f7100560368011062608dc011801500da225c11b80150cee201211bc01524d6226a00ac06d24d600441898fd3002a234c473806b8a8218f200ac06d00220c4c00a80238a7e14f446c40158f86008c00a801100da0894189806b00ce1c0c40e8bb708be1d8436c872d046e3322396c7b500ba0be47888376846f01ac03382368e071764008805d1fde1ed43e1806d062601ac03480670cee236441d8bb708be1d847d58ec70db2037409a81cb06fa08de121823719a119de008805d1fde0c4c26e82130cee158c28246778e761b3c35e875d200239a4421463d80da49ac008831311a6206447388ed0ba617ac7f787571c6220fa036c2f90aa201b230dc33f051101b630d806d040e3c6a036c01106261f4c93587cd0ba201b43dc87ad0f8601742308fef0bda3e9c3d8461b9e36081c271861b00220c4c03688850a220e94251881d114218f438186bd1cb2210c7f7805c8c7b221492a8ff68c3749ac03580690c360d0c18682d50b6e0b8431e8513040e0bac35e87611cd220fc2fe806d24d6004418990cd1102226c2e9845d082617b47c187568c7b01ac034861b06860c3417087b50ff20d2478788228c3701b430d82bb06e2017230dc7b524d60ddc36a87591cd222048199015113513de2fd91ca8463117c62d406d80da019c2338fc28267027c03940d19c663fa2058c56318bd008627b8f86802300443da8021016221bc2e9903500d2019c068813301ba200402e8fab1fde20b2068c1cb100240d417c80d0816302c4034806708ce33ec09d80f303c5008600887fd00d2019c44284670cee33ea008c7fd002220743e1801100d2019c24e84610042072c099880501ba18f2010c06900d60c0c1a1846100221ed4430880480231ed403480670042037417c8139026611640e5801101a301ac034806706060c241a182d506f21adc7f186d5040e32cc3ac90150f7900463da87fd00421f0c034806701ba04e422c813303960044258805d0162078c03588a1096622cc255830318c23fbc1a1848b1d1a210a008c06b00d2004439686d904620de2010c0210c361f0a010c7b50ffa212c2e1842500d2019c01088a1027604e46eb81cb01a2059c3e19255093a337463f8d0304e61942425c459109642cc24e87c2909722843e1805d00c63fbc421463da02a18f47d64829896218923fec5531ffe01723dac7b50f86) (ReplayFast.packedGroup 6 0x15a44da920908563fdc2cd830922c126d615a877120de0c243c68cdd13a50c264dd842b0b460c223b8c49f0946274a273c235243245ba0a8c02102a20b3e1da84670ee105464a68151056b0ad44dd845f13a50ad6230845d167a14fc4e3415180421f444da88ed02ba0b3c4f58207056a253466285ed0ebe1ca43ab86b5074a440c0a889bb13a646bc90441518bda1d8436c87570dfa1ad42738ff70b46054417589211502297c6e48a5093d7008429c8f1a936b0084881894d0b7e14e416783a50772331478d8f5f040e3a041f584350ad226d42f687570dfa1ad42df84e71fee166c2d182eb124219c44f949d58a723b424dac9b50bfe26ec4e98cdd12a619c451149d3963e14fc4de49bb961e14fc4dd49b5a0de340453a430985d6159c4f942cf8a723b4401042b58a7200844a6830f059e0ee415a91070612269c3e88fbd016d269e187835d02120c0a273cf3708550ad63e88539056a041c44d42cf8a721f4446485110b5e139c1ad82ce932b2aa422f8aac92d32c8c22f8b1292af0ca4575845d15bd25360108fc10a721f4446485e50b9213841dc894d20822e8c5c1494d804243cc7e083b91d0233fa49dd0e31299231624f84a712d12106729828c8ee314e405e87d10a2216d42738b90856b16dc15a43058fa214e428b85130776226a167c305046a4864167858a86133e2490c8877043d0ad62d782b4860f21dc1e68690856b0c2415a83068ea3139c07a42b59f120ad2386c0dd0831197e1a490d68c57159c7c346158fa214e4248c5750f710ebe2338327075e3d4220cc841004508ee2b1921483fb108c24840d7864e038c25480d70ede1dc409d402184763e2c11d82e100421c9c30a858503fa14fc3868339168620dc5db834300462d5424a862a83fb008430a85850e4e08ec17081fd093e0ce420c8837176e18ac1a1802313a507f601087270c2a16140fe89d5120e12840e88585148208c420c461580421c9c2fc85630cbd08ee11d80210c2a15d43934615804218542c2823b0ad2337420c46158b9e17e40fe823b0ad2008429d8541134e26d41a486151b7e16fc49d85630ecd08ee01087d104761154393834303fa231429d854113ba24ec2b189950ea226d2462c585106e106211dc0210ca61c9c2e789571482231462c823b0b0a1064294c45f1f0108ee4ee823b08be14a2462c9eb118929065208585096e1062520c9dd096e08ea462c8c513ba27048d148c58bce16148d188a788c2229c46249c18a7615044ee8461138127ae49d849f0b092756580853f1365255e329870d80421c34393422380620074111470d8b9e17e4010870d0c06158c2c282a30831229e29f89be8e4f229c4ab470d8cbe10642c291492071197e4ee91ed0475161632f89da8a5314ec2a089dd114e28fc4ea41fd93d607f21c7c33d1ba107f60fe852908ce0c3c3e88587164a203c1c78c13056e3434181810d087910664e4853f168507f63e8835b0a5207f43e8835683fb0084386830f0d2202d40ef810907161c9c1818609046a07f42e685e3220610642b18567148214fc4c144198b0a1064837895698271f4405b4b7f9daa2d3a294c52913d71f441ad49cf893e478220cc53b0a822774453823b083227024abc9e70a7e2dba49dc49f13b9229e29d854113d508ee2f3853b047514a618785288cbf14fc5b0465583ba0e2a294c0210fa214e42c582cf016e042492d8765060500860108529061e17945bf86548a5300842f285390a5119563e885390ae620642c5452999fe15cc41888771b9d13f63058d5889b312dc4e4435b86ba0d6c05b445586de0db405b43018b96106c2dd42a3896e0c4a010c5730bca14e432a802108ce179429c83cf1ea22e0a119c49f1521008673c823300420a8c3e88dd6854715cc70780210b0a39e426481bb038a197c25885e50a7213a42968e4b07ae0f4c6f882a2804339e4010830105ea08cc7ed85e50fa214e41b2920109d215cc29683d707a604ea20cc5f9093a12dc2df87670ed21d4c7b78dbf0e0a1c040d284191aad0bce1d28ff682a3255c58588a714f1008673c82330fa202dc08485e50b0a3a3422a815122063f6c4e785bf0bda1d5c3af86fd0e520bcc7198e511aca14a47d6841309b2074449d892d004225c2179cfdb139e16142f6875f0e5239e411987d1016e04242f28e8d08aa0544881853909d215cc68f852d0cbe0f4c1e78dad1b420bcc2dd84870392072c26c906f09fa2bec6098ac882a305449054e8d9cf214e427485731c95115629c8b8288333eb42098ff70832114c22a80fb1bd600da73cc5e50a7220c26b2c9c50a822ca22c2c5850e12150486247099376117c4de4585a2261174230858485470efc15184110e110d961b28d649c973a948864d6586ce02da4e7c5cf1c951c264e78d650a821c245764d658e1226ba4e7c709139e15047198d651575273e4e78d65133d39464dc85411609392e2e98e33968e15044e74e318382123a6fec563159137c6179813a9bc70a24799828c8cbf1f4429c858b0cbe006e00d923a9a4f349c21e4a3f8b9e125425a91a2888328fc2204ddd977a2a826ebc1c7016d21064208cc29ba70b841a990b5221500862fe80209b8f17f489a402185ae00826dec4ad0b72217c1db8f2a84f7159c13d474786a61d1a1d7c3af01e9362e2528f409adf39647b18e6e9a63)) (q (ReplayFast.packedGroup 6 0x158c89b49bb875629d23a3c30f0e8d0a8e8498bd881630a8c05847c385a23a3a151c30f032a1a444258ffa81631c2c15180b10f8639d40108e45116e261a3e1c70b054602c473a802113323a44548849f071f17fc7288bd881630a8c058870b1f6a00847f080211fb502c60108e630eae17e4151870b016234cc1c789831fd50e3e0108d331f3102c605880211cc61d5c4f985f9226902c60108e630eae1ccc2e789f10ac602c2151c70b054639d454b89e7148a08344dd87c3228e340422c838e8f872a5c59484a30f862d924ddc70b0546291454b89e7041a39d46208b651a02117c5a342a38e160a8c4ee8fb51375277638582a30042398c3ab85f90b7e159c7eb49bb8042398c3ab86b50e163cdc4dd8567182a277474389c1243a128c53842a39476127c2e782a3145102c605883ab084e142a7f5c97912fa128c89b4f37937e128c79b4f998ac63e627f2c3ab0a153e6645b8c15094627c24ddc9bb1f313f8e499891e9fc33c9479b4fdb8ac6305445b91449faf452439e439b83c20e6a7eac9cf126627ca7e9c9711f0e2a5a40cc33510320d541c44087810e022c2464fc39f3a106c4504f779eee40127ddc343057640a25cbc4e3172d3ee62fd8a389ec3014c9134947928e29a2747c33d061e3a3a4f7c5b513de348a06ccf61221607ec06c4fb7861e1a421c7c30f01e607841c78d2902793eae256801901ee483a1c7c4ad071d036606c83029f5330544cc4fa7893e30526f8c33f1be13e8625592329f33159c60a4f8981da04d27c3c0e11f4241cc2f44a7794ee050449049ab8bfa26aa7c0c3431d553dd60a08322851f096c5cb40538af6014c1474f6f894e10027b6c1c1016d3d8e2b389789e9f159c4be4f438b2241427a0c4a7221d23fe25388fe9e6f173c2fc8bd91307158c2b3898298ab178c62a4c7384b22e5a62ac36f02160c3213bc27723a2467207fc0ff02c12e6662a8c73047a2e62799cacd1566116c55f49d183363c724e4d1ed1391160624f89d086c30d842c0406b8e6601aa797c24b07d63aba795ca21145a116c51e4f29841e3562789d0c3164d3bd60478a2c9ddb2d8c4b781d11605226e1dd89df139a116c4e143b191360ec2774c5fb0bfa2812602c96b12a2116c4ae45e18bc213a47ed8f7518093b764b784a116c53b5649c8aa703a22b32746c2b91d193b3e25389729b8717046e1411b82362dc275dcaa51592074449a4eb5876e01a22ecc55d0bb2157a74ec57b009e0a3a226c44b089a158274bc3570ab939d62b18e749d1b432c92c848a9d1300cc1f888d29d07174c2e88b429ca3164c6ac495392a612947284995882a2c3222ec99508ba118455c4e7989462ab273ac567148939762fc85fb16bd394624b896481b7056406d4de782ae12ac21083f1091d36762fc91a49b1f158c2b38a1e9abb2dcc5b384b7169135662e08de6919b00bc25483f11ab122962fd85fd1585222673a8b5890e321c444488cd08b622926a0c4c9091534862fe8ad29a17023c6ae40039b3a35046c78db31a42000c68540e9818e03a491a438d9d120e32183c3071ff5369e2388b308a3f394428f85211b4d39466ba851d1afd392e2ae855f011618f2183ce7b060d09a66aa8cfd04d2359a719c0bf03b137de5a28b57097a2dc26f8c4ab1035254e4a9849b1635244625389109b5b129c6d64aef8ba2174c577458f8ba6117c2c74da5a4ae369472d437b8bd61d5c3ac873306f5167e2cf842e9ba32ca422e8b468faf3e743eb4dad8932248a6add1631ab641ea5a0cb4114d6117c5374da189523c524f7c0f701e2226a4bdc97b1fa2083c4f742b5856a2a42442c30f110914c61f38530917f171445f47cd88c21f32656c0b9195917fe2c885fe8a2f154428b43af9f3a0eba467c5bf119d364e2e28e5c8a0712947dd42738b8a09ca1bdc5c10a05091e250837a807700ec1234b878a822e1a338c4a70ce12dd60668d928bff17fc5ba42178186085a6b2c5fd1f51344e25091549293154446448819a1e220249dc93b08c2252232ec49f22b90c163e88539076a12b405e83050cba00ca662c81523f9310625389709853128c24f89bc9827105c25e8c288c2b129c30a4bb9827e05da5c8c0dd00d12dfe4c884612241247e25384a3123d2d560708fac9683118487d4b3d9046187a28bc3b50a2d2c960ef87a696032054233843d08ce310407a4a41a1a22dfa4b4c96908c22d02298c3d7009a14c2420c33b108206524eec4a309322c5a4e0c4a3155d229e88990c487630ec479d45859382179c45389dd0b0927ce24f84a314dd27ae2518b2893a7129c2518952927b128c49e49bb8946129c4a74571881e15c24dac4671ea111062518440929b129c47c47b990820a2230ac49912c1008630a80208ee3174c2e88a7c846b07ec11a47098ba629aa0cec86b03391ab63e885390f7115f61b6857d0ca518fe24f863f1aad17b608380ed1a2511062538900855316bc5dc4235846a0aa414443bb9bee1c22182c01907760c1429c80bd0b921f4428885b50b5e11022cdc56714190ad652a834914c505460fd86ac8043054401082b506130ed48c642b593d605444a680210a723b441dc82b5067200947af821f03ee055c6ec42b58a723b441dc83a509c61f4415a88ed0a1e3a0c12b814d829a02da15accc5056a1dc42f687570dfa1ad41038e810aba) (ReplayFast.packedGroup 6 0x81c21f445595fe2b9c4a3911e8883085477443af9a56146c7e4429b8ae616f2105d14517b107c6385820b01620a6c8a484410042163c2e985eb0ebe1ca45ec85fd0bf615fc1d785b303e21e545a741f18e1602c4105914900420a6c2208455182a15fc2c785d30bd61d7c3948bd90bfa0ebc2d98d8b122207c406e832708b21c0c14d870b04164524010858f0ba62f642fe83af0bc6371456445b38bc6371449a43af8e16082c058829b22921104010858f0ba62f642fd8c150e1225c41d78b588b1f1c2c105829b01624524220802112b215fc59d8e17068630543e78b4688ab008453d8a8b1ac6174c22f858f21a6420c2fe84b1152e43ac52b444180422bb457d845f0b1e420c2fe8b051f162a921d7c5f904161c2c8a4829b0daa2d9402981d108be29141188f1f0b66344a189cba5025e2eaa102c2e704090a6e2b3820b01621c2c14d8313075e0b84010820b0e161104029903b24d2229c7dd43af942a201458243138e1602c4105802105c20c4c73187610db210fc301820b0e16245c51d8cd114510c4e5768a1515f649a422f84b71b2d0a6e385820b0162180c2b38021075e23fc45083130536174c6c585eb0eae1d7c3b086c10e521b6448888c51236178c22a8f0f0f7a0d0c927491b8ba617ac3ab86b51cb6037438a8b6519de4a0c5ac48c5918a2b4a488c709114e1c0c58e429b84161c2c55d8b471676178c65e81d11e1e2c341a1845505360504599431392ce25644b885e30aea187c25883129143082c38589271142244247fce630eaa36fc48d88ff0ee23aec5648cc9157523fe52b834911fd246e4b385e992b22ecc49a43af92862bb450a8a6515f62a942e9845f0bd21d5c3aa86fd0e2a36fc5aa8cef15c22bdc1d7845516090ebe6ab85691e0e0eba48ac3eb04961582488ca7b176e2a2a450c7610db21d7c39488a091ff29ec41b8a8a918b2b243ca8aba914329ec54b8a8b0f2b117c38147718eae1d8435a86c10db23692221c3b708851c265948dd11fa51b562fc8d208bc30eac21742e38b96106c17183ae8aff16fc36986d51e861cf222acf9d0bc6113622a8f0e8627180c2e9831288833e2c73a443fa4d2387c81d42c3857618ea151c08f1f8d082e1058f8b04160a8c161914500423914253849f122a172c2498f1485873f8c22042a38416008405882c3054600842b1805306f60e940f880dd00d2391460a8fb9145d0a8e2b18c15125a29a41bd83a5054617ec2c88a890bd612a420d8f5100d21d5c3af845901ba1a043948d5b15210b0e010893d0042158c60a88b706f60eac4e2420b8ac60b0c45b8f250416158c16188b7122200841bd81f1074a0eac06e857f00d217842fe889117b241b42e98459088610fc30585b5171611344ad8b3504963dea2f0c02106f60e940f880dd00d222dc2f085fb134117862e581f101ba0dec1d28bd920da364c2e98459087e16e42f08abc8aff26742fe802118bd082e16180210ac623fc357820b116e2444131857f094e128c3848771112225b44628e050692092c3a785691b511e2e27488a08ee3129c47e470993a624bc3ca87970b9e38141a48e650c760a4c12890110e9e030c31c840f034e19622bfc563116e008460a837b03e20e9406e857f00d246144ee457f8ac600841bd83ab182a2712161d145004223fc48882630afe0b0c2b185bf06f60e941d587090f1617f45ec860520da165c2e986c908b23d443b88da3049629dc192478b8042246c3c5859113351e2e0108bd90ba62942384ca4f0bfa1c245ec42c38ac6247449e894d0926129c6d6878f0f1624b420d8e63069239943ab876120221d3c36086d90962103c0d38e6f09160b0c15e813f0cb236dc441863905ba09424a6c5fd182a0a8a2bfd14511fe24444a68021149a26242fe85630b7e0dec5ec860520da0e942cb86c908b23d443b8857f1b52092c19288fb0282263a4cdc5eb1cd61d5c3af84a908363d4403486810e52116406e8d5b14a925361318563004224744a684a70f1e1e2c4968e63069239943b090110e9e1b6420781a71cde030c8e4494d8ac600847d449118ac600840588341122222dc4a685e31d0e158c7f1838f06f6083c1d589f0929b158c45b893d0b96266c4968e91094e0e3a488c0b1068226ec4a685e31d0e0084722856312220dec1d5897c929b00842b18e4515de17f44a68a2f9c8a30545178bd895df243c3ec8a0a937702c41a080211376178c7438a4d8ac6247c1bd83ab131926ee010893d0b9626644cdc563182a124c306493d8ac6247c60a89bb06f5247648d87d914b523fe05888ff0ac6008445b891d149a129c2fe8bd90ba6297a47fc93d0162266c2fe802111fe158c60a837b20da2f641d284590ba63d445778b8b15e524f6058893d0ac600841bd83ab13593a1e2e58d2d04053946125920499d7092c702437b8b7e0dec2c985911f2d0ac605a82b11d2d31562b38a3a922f159c48b4911894624420f8c1f10b221674809420589e20812466c41b11990b961728c54833b46540ce471389361c4a2b8c2a50ae109c6301827090830b4442047a9894a33aa043c0870f51317e1dd906c9883396422e40b19e0602c24f0c45918bd27768f88bd88af724344e28cbd13c1090e25189dc81ff2e4c63682431875014e12d857b00a63a7400c801d00d229c42db80ff1e8929c61f984fe93bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc423485b83a22d9a423c60f1aba268240cc25b20bd203e2e188d48f43092c10381fe8a231544288459f8b8a2a62177c2ef21fe1aec11587010b3d146e25a90a10a3636721aec7a103c20c3c19e88eb06ba216a3d0c45515aa2a642e2880f148e159c76785fd1bca203c523845515aa2a6416b87a0901f115456a8a9905ae23ac168830f110a21043488b7316ce092c1a1831f0d921dfc30b8b488f4343644f447418b8a3e42350c015029118ee0408ec48a4728a44fe40d986a60c3c06c4455861e1152272c371220d115619a82e10e82442c1a9838b036a2062218ccf3068233948b489fc868327946728a428667071c42143038c0a44b45ec42fd804a3d82161c5231765090610380b083ef081c38541ed86e22e5a0e4c757040e3e920d7c349170e14ec7328e051c8a1d3c808863b0186069c14f8c84832b0d0c4b34193866a096c16881951e02378c003847700a207dc6a588d282b30084699415186860b0c6f1410b8db21af43648da48213154400140db818e407206ac93b1809000e7688f1b1bb2064c271808b0212179400187a101b6034c06a8fbd016e072409084e70605036e2d884e31292036c05b924302a1036e08580da82a30544272810b06ae162a0a8c4e31da23c6c02c8159016e0d5c74b8fcf1d01000e7688dd91e36064c22a81090b62022c271927107b60f7c260802d03e607d421a8e970ad2161c0389103020a06bc6a48f1b1da2138c938802d1bb2064c22a81090b62022c0fa8e9700e204140cf84350b0e07cc2ef85e507b60f7c1e784c124e6211c0f6889b0682000c01081510c4907b604584c103263b4478d8dd908aa138c08485e50bbe16c40fa8e9700e20f7c0f984350b0e49c4016810524e607b410d83db196a32bc0b78241000634f411f8d3a84833b441ef84e324e242241d283eb048200845138b990ce109068448f23129a3f3451441ed9e363b442719271005a041488181f5086a161c2b481f307b60f7c1e786a1066609040f682fd127611144ae42fd89c649c476883a50006008449c897702a210c20d7c5df05fa06f40db81af19721a82084ced11e3601642e4808b09c625242dd8ba303e607d481081091d2d1a86485890d120a463c481462f9ee6162a199cf1b03e607d419985870869115602c8edf1ca6086c04343419b0233846d78db11b6618bc6ca41ed99b632bc6c88ced1b1a07b46cf424184820d04673823f199d0d06124823d1b0d09066cc8cd9048235b2002c40b0009064e0c984c10991087e05f807883273b446ec84851e36016423e83a509c6120425884c1011606ec0e283df07b6087c2c585690ae6155c40d8f7d03250cce6718333049209046b5433399ae08fc6664193903649c405a85c912920ccc2dd85cd0bbe115440783331efe081c1a0819301ba1a8469a8d2f004236d483e86131ea6486a350cb3d1b6a3ccc4a682f11aca1acc6df8d370ace292a22ac5c9129216ec2ef881b24e2081c473821b0f4e37c427380db22060374440889b0d422cf44a6828505e21acc35d8dbf0e0234dc22a81d116d52cf6010908b12d1220669a8d2f004218943508ed520fa10c61a4921b0862299a312c9b713520d244f6421f9da23c6c02c84e30b92161c306855d050242e410f44c18c4a15d42a88ed10b163764260888093c3019404184051c8d24be4978fd114ca083450a43a186f62784836420189f217942b98d1f0b962cf41d083f11b12080259ec5e509d2354c6de83010bb12906010838e9113137429e8d588bb315342f28b828b5f22245208b4686e308840fa8551236a3b421b5c56318a9089e0cd903e83df15d47c78371044e0dac0f785af167a3c3a1b5c65709823c82113c28706e215d41f985d90062007481182a70cae0984113836b03e20ce41bf4c5f9e8a16dc27f4bbf8b4239445df45038756140a62dc5c5202d09f6274855d04fa088214ac7570eaa1c546df83ae800b030414a8004845f19a4370844f081608ba444ca41111109de15f827696ab3e141784b359aea102c6bd49ef80421d3a288c3b513de144257fc5fb18b52bbe2528b5481f303e47ec49a786860d240118ad48f53081c9134751841a1ea20a8c5510e16138c0a88fbd134e02da05ec55124e2193405e875094ef0ed44f948cd8a8e27c22d9c0e10b6638247d1485f874a3b420a8c1f302a11ec620d84a909c60c0446687b110bd08ee2e0823a94af096c9348247068629363bf86168e870b5c2eb84a10bf2050420b8e6119de15a438b871d0e861b2426d8ce8947715344f840d981b217946e94a2f81c2270a514ca2101c224624f8c5e519fe373c41849dd8bf217f450540b3867e02ca4e9c4b70bae17e48738efd0ea526ae2fc89aa937717e487349a18056384a32ac4ad01ee3e7c691453781ee0edc691420189d208046f9853686bb0cf41ae86549337127c5b3497b81ee3ad24b6c5f92365259e1709268929b2a3c8358a72928f127c2518a1c91ff178c47f49438952106c6a0493d82d239da497c4f312f524768c68c5923fa0edc2da8c731029246e0498faa922f3f54614491189462b7a47fc369209d055600c815501da3c72043c4ab23de021a462c56919b91cb640a872c9143354422e44778062426a008c157095611dc0cb80108e1313cc381c221016116f62b28f288b670504276458f8b82159410a8dca8aff) (q (ReplayFast.packedGroup 6 0x3302069c0571ae6035c82180d19afa33f46aa850103e21512027c0d119fa035c02780d301a233f407cc191188a063a069c0d31ac1034602b88811ae5013e6bb8d25009e0f8c1ea83e71af235d4665844901a21b9421c404f9a4a35dc02b8d73024635e407c804f0745048e02b8d73024e0f4c6658d75080a048c37285491bea33f43738cb9198237a40dc869282470f4c6ba8405024e332c6be80610106015c6b9844f1af6048c0b3843702b700f46ba87d100c202fc0d187771c9a3b8c320851f0cea1cac0f382911ae202dc1a281c11ee234e2091c3d31aea101402b8d73024e332c01e8d7d0106035432086e111e6147c0f38d710246351410b894681f335f43e88d2500ae035c22c815b088e11246bd8d7507ae05fc09d882d20c61a7c1b080f882ff11646bb80571ae60fdc67e81850275056e6928d7700ae35cc0ad83d71aea15243738de91fd234e4158817f07450ac602b8d7307ee38ec67e415b9a4a35dc02b8d7301ae332c01e80d101aa19043348fe90865035666580771d9232e4660869319f9034602b8d73007a0fdc67e818502fe351469c80d10471015e06b805707b60f7c1e783dd1af2332c6ba80d51a4a11240ad8d770dca152467e86e71de637a40dcc17f1341056e6ba8d791a4a11246be839d077a000c35681b9027503561ee8d7d0fa2015c06b80d301aa0e7431e83bd00060ac476940d587ba35f43e8810d1a8a0f3c6ba83df19960f6c6bc8d7701aa06f41e2816702b635ec05b84c38afa13221e2c1bd1de61dbc67e86e5088a35ec47f84c881ab035c1ee810d1a8a0f6c6bc8d39078a3bcc67e816b23fe03521e2c3dd1afa1f440868d45079e35d46bb83df19960f6c6bc816702b635ec0e280b7098a13241b684ab1a1a123a0adc44502b613ea07ec6e10cd20f1400780fc88733b0467e443782463512219d0771a71056e337854881af035c6b9815b1aee03cc76083a387ee33f20add27501ae109422c8f5107e648c46f98393074610ec6ba815b089225cc692415b832233f46ba8d7302b60f9c2c18ccb1afe3b2420686410dc23aca0adcd7508b2022c6be83e91f7a1ab408f8d450ec635ec319920281af10dc21983cf1af235d41ef83dd1afa10e46ec84c30d5a1ba403880e302b6035a374c1bb1b091ab63e88d75016e0d5c1488d7f0a3e103437444c38fa211242228d251af6071426483570d5910e61ee83df19960f3c6ba84371af210e421984251aee273c6bd8287098638c426449cf873211143b186e51a8a0c2c67e49a79d7211924d0cfe91a71266e22486e58dca3b224b9c10d1a8a1d8c6f78d7a928f161c6b449178b0635fa488c26306e3099c1368d6706e23552481c6971a7123ae2368dd891ab069c0d28d7b03ce35c2440c3f71aed167e5eb860c8b1f44cc82445038a0636d44f9802111a9140e2818c290b1e08344f9458f93e6140c440859f18520afc58a91030c06177c475858f1ade36ac788924891d70ce4170815700460cc41a1824b04ed2356440859f162a140c88185e71c8a23ac4e787570ec21c2c35a86d9040e0bc472c80dd0832163a440c8810a06440c2499233139e008472289f29103124c881833d0a1236d240cc0211c8909061208e588a07440c2818947110236d458a88d51a62008c9248343202212c440c48d58b1e140c44088eb11aa1d5a475cdb50bd6174c251849f1615235635a8db513e63964103870b122d22160ab87b4910300846da485b804240422cfc49f1221163e24f8e788a07251c88184931e4d0dbe93186b31c0e1afc77c8f2f1e150d761ae885b06de2b5417e821b043a22121aecb6d0b3e2dcc2fc858f12e60d7459584a50b86158c39786ff0a062a622cfc85b06de201456a435d91022dcc2fc835d10b62c1c2c7897306de2b545b3859f11aa2db42b181951e31235647580bc910b216c1b78ad511d6096c0ae8e8923d52206440885b06de202456a48818b96216c1b78da115a9216e4f48a470b1e25cc1ae8b071102216c7384881948e2a64106835d160e0afc2c789730da61a8c685458f9532266c4428b730bf20d7458388d5148e220412583710e162db42c782bf13d1220646a8a47110a2dcc5b3888116b612d42e2899b0bf224ec5b68565042a240c3b386050ad2381c35e855f05d60fac8af493b8aa22e5c76849038b8a17e42b282150c0a44b46ce48d586de2b5419c88eb04b643841ab836f15aa22145b9835d160e00945b6825b0672259c1a1899b0bf23c1c6f182bb0ac62e12440c36f15aa12ac0ab88810f6a291a440c36f15aa055c25585c5133622145b985f90672098c2b386050d7a22045b6870b040e414c4e8488186ba2c1c4cd888516e617e41b78ad50ace08544d3888091a719dc27184e4910b0dbc56a837f86720da41bf48818b8a1db430281cb0d7a414c66148478b8a17f430286c91aca081c5c28eab0576092c30d436f908e2dcc440836f06da23ac05b4881908e1f3c5b948479532211c72c86bd1101211e1ae8b070692211c75586c9110322145b34847840e220415d824b04ca291c30d884691030d74583834906ee1b643bf85c506ba2c1c1a485fd06ee35bc36986c11d560c84125813f110218141358a470ac62db4287884691030d74583834909461264595888116b522161ae8b070efe2ecc5a4488197ee2682423c35d160e0d2454c89730216) (ReplayFast.packedGroup 6 0x12e0048d1500e235cc02280191a72032403f803f19fa098c025801d009201441f98ccb1aaa11b402f86971a8a1d6c14882571ace07a4128869d0c8a18b40398395030235d2025c0711ae600fc67e809702ce013c6a2818d0095013e0048d151af2006469c80c91d36199c02781c50245012e19f804a80e300fc67e8c451dbe11f46ea8ef2803300fc67e83eb188a01d46bd80e908fe00640b38e3b1996000406080bf1ad235141c29074803303a4243803f19fa01d46bd8d79003201c40da8e3b1de6351466585991ae50066074847f00120c9c01f8cfd1af2345445880a3012e026c7798e53003235cc0f8815f0852254419b8508814703a401f8cfd00ea35ec6bc808b07d605f48f78d45034e028c0938ccb017e0002093c291009234a4019826304ae07947838d6704a2053c0a540a3899e002468a8393073a0e7c6b98d750852111405140e9807e33f403a8d7b1af2002468a846b1bb237cc1f9817d1ae635d41c98f591a8901d6045848503820bec017801d09de059404c8ea510fa131a01fc03f1a8a06146bd80750e7e34e203ac03f1a8a06146bd80091a2a05c46bc8123038a013c3338126809f1a340b5403f9af2022c0048d15007e332c05c8ec900ea34e40b784bb009e23ac6b94075807e0fac0c18efb1af500fe1eb80411aea35e40898d250892002468a81cb1886311c0c38189007e3acc6be840d122d00fe6ba8395001234542148065039600fc03e8c43188e031c22481871af606ec0c48eb300ea02a428f923501d23aa45d6866b0ce60b646b386df0e2207a41d68ba708c9062621486e70e1e118c24f83f91c31061e33d8deb0cc906161f58183001234546bc80bb034e05c426781d707be1a346b98e4f0cca047a0c1cccb017200020c0cd79001234546f98327079e0f541eb8d731afa3b446658429018235a475b8d55196614044df4001800235da0a3c0091a2a06dc0de89031a8900062588d7900123454665803900e6190437086690dda19ec6928147079e0f746ba8b351afa111435683cb033e070c28f80011ae2155c14e41479af200246b986651aea04f40458e93052215dc6bf840f059a15ba06dc5891af9003e03780091a2a00fc76486510c82190c13186cb0dc219a433a8e2f030235a40078d39203610940fc888b0b0e002468a80c9086a3dcc15383170ab622c40cf8146801f35a43e880091a2a036c2c38d7f086a0f3c6ba8f670726003c79a89e281b735a413180091a2a3dcc0fa8f65054e0c5c6b8881d1af6036c1a88d251afe06f4127418184c601641338e811acd013e0048d1502de032432086430cea193c027814882ff002468a8d3902de332c05c803900be032403f8d73097635e41e98d7507c60e543288ec91afa190432186e10cea189c3278f6703ca013c6bf81470aaa0c5c1268fbd04c2359a027c0091a2a05bc0d58d71109620fc02740d181a20f9466540d182fe35d40048d150302190432386e10d1e03440b3817119fa11ac04d84851af608bc69281bd0ede22c412d833722a103461ed8d7307c635f401b8d7f0b0e23540a58d691162043c0684181817e002490f8d1482ff002468a83e5199600e405f87731aea0f9466580bf0012345401c8d39034205a422c83eb03ae0f6c03986971ae6190432283fd0dc219a40b58fe91d6634940e28b34824f002468a8169019235e40938e9b0082332a0b5c8b10012345433c8e9f02d635a432b82ab17f105ae0048d150192068433c814908da22c40a58d7f02d637cc6ba416b834201fc032840d0631052e15682b91ad2043c6b841278012345405f84bb1ae6376423686968247072c0048459026d047e1eb8d74821f030c71640f98cca1b8c74d40d7825a332a069c03d047103460df8d7080df0f7c665405787b635e2027cd67195a35a2020c3df1ae50026004816700de33f402083e70b12332c6b489110ca1010600480411a8a06240c3804b988a1832020cd7d009e01bc67e800902ce015c6b980d701ba03446ba8395008235e40938ccb1d92194432082630dc23d9c6bf858706e235a2020c0571ae6037406b804f001201bc068845907d217dc06b810f1a4a068c6ba84490096015c6b9839500ca01bc67e804100fa0024027808b188a226c07680a701a63aa40668d390302060c30640d383ca08241d882251aa9034667e81670a06311c1e983d71be635e42fb8ccb08da3b242cc86411af619d47f38d3907f206840a5814905be3834053cb41129901be07c80099d82015c6b9806f1996049c1f383d7021e35e46be8d751a4a11240048d550a02489c2fb81f1168900260378ccb024e35e406b83e70bee226c0378ccb07ae35d40938d79021e349422483e71afa047c6a280091ad2161c06885310a3e029c6bd400980de332c0878d25023e351467e80bb07ae049c6bc80d1034635d42248d7b166a08bc26780090d160af40ec40d180de332c08f8d45024e0f9c2fb83d71aea35e406b810f1a4a11246be8cfd00ae3b4481386ad0b0a0d740e0853d1a7205ac4b7406f99fa01f402780571ae6017c76480b90c821914370806f07c60f546bc8d750cca35ec2c485831ad235fc14c840d1c8e067c26188b080df33f402b8d7301a601bc06880571e92001a037cec90c8235f4370806f009e015c6b98cb919823d242c38d7f04fa00dc4618d7481a701bc06b80d32086))) (q (q (ReplayFast.packedGroup 6 0x662558884801f0e941bd4009a4da2eda000c0011ae60f3c00c40018012345401f8ccb007200640078d45188a0f5400086431d92012c06a4001801234540208d79085200fc66580011aee0e5c00c83d51afa00ec6aa800f1a8a38bc1fb8cfd1ca6059c0be804f1d3501061e98018807f0f5c00cc00f1a8a00640898ccb008200fc0008d771aea003c6a28c450dca012e0c58cfc808300fc0078d45003200046bb8d75001234540898ccb022e35e43728cfd0a923bcc3738d730e1e10a42328e5303e100fe0078d45003206dc6ba8001001200fc0208d79088a35ec0f18de109920c9c6ed887106c6041c47f835f1a1a13f2020c00f1a8a045c00c403f801e351400c8117001e351400c81b7007e35d46bc84451af6332c0208d0d009633f404284c906da20b2025c00f1a8a00046bb8d75073210147648de10c8211b436d83ee808335d46bc84451af6003c6a28019036e378426484ab1d9a15f4416403f801e351408980198012345469280c7000235dc6ba8405001e351400c8d7307ee33f40208ccb007e35ec0dd8049089213246bc83e3050d01260228eb30dce1bac6f4864b026648d2020c0091a2a031c0008d77080a003c6a280491c76406409681671a7235e40d484491d3603f433140199a4a35d400c8cfd00de00046bb83db133635e200cc00f1a8a31140c58ef2801f003c0d380011aee002468a80191ae60114020804b07ca0f4c6658d75017e01cc32289e0809735e40008d77010600646b9800f080e069c020804b1996002468a8429072e0f5c3b18d748083003c038804119960f5c1f28d75088a35e2020c07101420a440048d15003235cc02280011aee003c203804100e6190403b8d751dc611141178d791a4a0f8c02b80751afa35a43e8824f0a3d01de0048d1507a60f546bc8d7d0cf61f4469280b700eb00046bb81bd0f0a051a038c0a100e2332c0048d15003235cc02280011aee003c20380730c82191c370870f1d6635d41e98d79099e3daa038c0011aee00646b98397001e002468a83d707ca35d47ac8d7880af0a5c14982991ae2359c6bf80891d6101066f48647014200647268d728033015c00c800f034e002468a84cf00de00e411c8e4920d100660048d1502ce05c47798cfc801f00046bb800f080a35d400c83cf1ae500666bd80011aee003c2048d7f0012345400c8ccb007208e4323868f0c821a6405483f707da33f434b80851a7207045d680b7049e359c0a58d6902ce3da47298d54803300046bb800f080a047a007c0411afe003c6b881a5003235e46bd80011aee020c0048d1500ea332c01c80bf047201c43238297053a1a3c6b48bad0122070467e8d3904fe05a425d8edf1ae501d60208d7f001e35c400c8d7b0396002404a807500ee0a745d681c5026d0256061894680ef35ec0208d7f001e35c40d280011aee020c0048d151cbe1cac358868b012233f4042804900ee059c0b480951a72098c0e080b7055a0b1c6b44077834a00046bb80830e561a2c03b4091834a002468a817100ef043c4a3407180be01c2020c00f1ae20a940d280011aee020c0048d150082332c02f8039017e01c67148238808301040078d71054a06940008d770106012c665807100eb019408f4071800235dc04180191af2003c6b881a5054a012c66580710176030c67e8d6907ce35f403a86dd0dc200dc08f4075800235dc1cb80091a2a0eb42808eb71aa901c60008d7701060694152804b1996002468a8e470cb23bdc33386390d160fdc67e80491c7634a40b38263021e3a6c6b4800d1ef208a46b3404b80be02fc71480d2801f00640e58009027a003c6b98d7b000235dc0258d7f1d420e8a027c0c91a71012e6bd81c7108600042b4855e801f01bc05f80091a2a00e46bd81c71086359c11c86430c9e012c67e8171012232b41348d69001e036a025c6431c5e190434c8645017e002468a803900be071c4218d670686021476f8ef31052375c411826302ce35fc1488d69045218ec1298f69001a06840724019803235ea00ec2c9042e1aaa00cc3db000235dc1e98d75080a019404180091a2a35cc1f283e3199635f405f8ee31c9a1f4428f864111aa1cac14880b70382071469c8d2502d2056a000c0191a8a00041e980d08033002468a80191ae60114000804b19fa0f4c6ba83e507c601946658d7d003a02d414880711afe41e428f8037081a05cc771809f009d01c60458356809f332c72786eb1c8e192c06080771ad23adc659401d80020f4c6ba80191ae6022c0048d150eb61e047498d7b166a34e4692844f01920074751404b8012000400c8d15009634e40b7812d1996022c328826302fd012e03e80010012345408b8d25018e3bec6bd81b10f020a440258d75166a113c08180b901ad012e1e98000807f3a8c227801d8ce61bac759401987b60006000804b00320f446b94019807e059c025839f003234e400e8d7b035a002468a80c91af23a6c33186750d4100fe01f8cfd1c760002025c03f19fa00040248097003a35ec6bc8d750002002468a80191a7203240b380f90081000600e8d7b007e33f46bc83eb188a332c00080c1017e35a46a281811d6e35d40c584450012345477981f11ae610a44d38664803b002468a80191a72032401f8cfd1af201c46b9804b013602646948167003a332c74d84bb07e6198c04f846d1d59) (ReplayFast.packedGroup 6 0x9b4137918280e30b840388ba0829716fc18141478042398a096c00702c102860508f1a823f154408f82d1028e0e6c096414790ee0c1c73d8eb107023b441ef812d11da0f6c7c4412d90ee3c6c10e90411cf60cec42082b3016e155c0ef881b0f4e12bc6eb88d903f9047e73d80bc81c7038c0598127023e0c3c5458551060d038e8e280b381c62a3409680b324ce2a2a059c5631026038c5468cd3152217940598b83076614e42a58ec28167038c54685e50ac617044098127025a172c6698a91062a03e42fe8cff0496347c2748a630952106c18083f10f160b54693920508b21b0c36487590c0a3cb48a280b3151d04b609380e3151a140c025809f15160eac2b185c3024e038c546831501f217f468f83eb07f5027e18a809e81c7038c0108a8f132214f44748a8a81c7052c30185191fea04b4547919f0ec21b643aa8dbf0eae1bf43608a910baa298c093814713de388c3f883770ad215ac2b680c3029e096c071414f886a158c54540e381f2069c2588a8f1522298c40688110496481419182df027e053c0b48141150612fc0718fad0095053e40881a7101a02ac7218ed70291052e28c8ff5025a2a3c8cf87610db21d546df87570d8216fc54885f914c62034408814713de388c2b4856b0ada052c07c87191cde1cf40d382bb018602ac721814f0496481419182df02da11ba0a7c1271e0e10d45458de31cae0cfc083414b824e0b843d28a8b0afe395a0a3c1270686259c15a412da36e04b209ec57d11da0b9405b412d951e1744096804b0bd61d5c39986c117c62a2c2f185c909c615d433b8f8b1e1e3ce430f824b01f20d0c240831f026f0b542dd412d951e17440938d89025a2a2c26e81f1040e40c2096c1271b12249454789911cd21d5c360870b09c615d433b8ea51e72092c14080f9098234b41a18f751505049e0918a8f0aa6048c54785db152217e40938a8d13ee26442348503025a2a2c2138565111104b60918a8f14f211a402584130bbe380c22c85030bb62a442fc89f71da20e943154127824600fc5474123825a049c09e8a8b13ee15940918a8d0a7617447c580f90bfa082a093c9f70ace048c5468127026e140c4098510826f04dc09ec8d3025904de0918a8d151614ec213838e825b2a442fc8123151a17444fb8137025a2a2c29d8565041504b60968f48826f27dc2b38a9102462a344098021182a140c2888127824e2a2a091c137151627dc4c88427024615946a38e0f14c60d0c6fc8276824704dc2138991004227dc54585650bce2a4473187570d4633fc091824b2386298a09bc8130af23f04096c3a5152229dc1da812c8267196c48a8670825b012c3c68a78823f158c2798a8f00423c0c0918a91151a1f6408f892507563ed40254127884e395a091ca8f05361c0a08fc5631a862a3a089cd4d20460fca087c5c909c6139493e893a820701c417e40fd9ea245e403440f981f23fd456640f994aa20e401080f901fa2b2408f875719a61ad456785cf021e081c17585a1206103f607c80fd0a06012c41c85791f822b3c1d2878d157103e60108acb0ba217ac3ab873301fa012c0818113040e1c2c07c4113804217ac3ab86b514aa20e417585a120622b242a884908207008456585d10bd61d5c37e86b501fa140c0258a55159e043c10382eb0b4240c4564855102063b42087c0fd0a06008460a870b1bf903f652a8469159a043c0898ac901fa047e010883921e2398c5658cd3159d044e2348acd0042295493385171596081c2e88b54821f20e408780bd1591043e2348acd14aa043c49989a2821f11a4566802101ba119c52a83271582158c2fd86af0742041e10381f081fb1d5c07e853482072ae422e82f281fb084c4d140f997c62b22074cef512b9039624f91d681b72d5c06bc21313ad035611d875681a3042c30240c793fa2884291880e8177038440740b9926e24a48fb8974816b129c92840a9a47a3c6a051c14106dd02863178434813f4904688409b9412292c1a48a1681333a544f38a45041a2a5a04bc431185d02562528f8681232c245b581d112ed01de22d85c312d901d622a8dce80e3138c27f821b043a05741f8803280df0e944ea4057882a0a52027c4bd15ed012e7fa8038807f17742a585f28077092c4204039964200ec56f803f155a00e42b480410aea2c8a020c34913dd00e6590803b15be00fc5568039164629bc0208b1d0ac62c8401d8adf007e2ab401c8b2314de010458e88b71379010621a824b0e16081c72c86b30ca61afc7c04039807e2ab40108039163a10d46758a6e8073008401f8aad1cca0d2442d81a713de398c3b086d906ee21d401c840f10f20a640618e2b0eae1ad48008a6e807f00e450e80210a0620144b38b23068630544f785690f4a158c58e403b807e2c840108f031646398c3ab8a6f0d6a090201cc503137a00ec58e8565041e00e45208b20807300e48e28ade807700e456f8311137a00ec591803915be2c840108e630eae1ad4537921d007f1154556403b80723c0c56f403980763bc401d89bd00722ab47c58b230bf229bc10685030ace2f344748b1c8077159c590802100722ab42818c151f162c8a01cc26310f600e44de82bf14de0b5c86c820d0d7235bc3678b230bb622cc2a7913b163d00e65908a6f00420c5c1318e45163a233458f85d10bd61d5c35a921d1379)) (q (ReplayFast.packedGroup 6 0x154493e8e531a0e341467b810908fe01b2134c5791cd205ca03ac09d046607640588e631cd214e40b9829b19fe15cc274822100ea317479d41d984661d5c13a827f0d8207642e58b9f095209a47ee828684d31b04351807d010209a466f85650f5e09e20ecc6c10d02076422a8293105e416c40142938de20a46041807d0ac63d2a0ecc07f00fa205c143887f0df207643ce427f8eae09fc22a827684ff172c3ab871500fe020c22a8f0304fe20d44248f3d01f10a1e40b905b107909de38a86c100fe020c137828720b609da143c7150d8220bc82d826e84eb11542e487570e2a1a0403f808300fa0a1c07c87fb05220cec78188491e7a20d493e8d2d04e90a4638587dd0d4601f404082071f950a1e2e48f0304ff02743ab86c120b6038c2fe87150d021d642df807f010601f404088251e7a202c93e878f094205dc19181cb06861e9c05a87da84eb09d441742779df220d2137c07f010609ba13ac6f90f2109be4018ef9101509a622a87dd20b61f6a119c23303ee217413487fe846721641198793013a01fc040826f10ba003c3ef87ff213220ac1708f8b003249a44368857068612d442d426f8ffe027442c82330f2601fc040909910560ce4012922d0fbe213428184610ace3402134c2130f6d08ce42c809d04661d5c134845f10a509a6134809c846702740b381f1040e01f404086a30d8208cc7e587de846702740f8820700f61ffc119802100e23a9c42e4269804217ba04ecff50139093e2e08c98849b096c7a2926908fe0d0c7d7855e813b0274433824f0f4601fc4658f050cfe381c12682691169093612787a3013a219c4658f0504de236c33f86bf049a211434286f50d4e093c3d1808300fa020408184e30fe6159c13c90b102fd09be12787a3013a219c4658f050cfe1afc12688450d0e12842e085630ed217e47c588f484cf126423c424f9fea232c40f8267116a09bc38e86c9049e416c422424f9fea207c4658267116a12542fd85c5049e1fcc137871b0ed200942b188da84df01fc134ce771145099e7fa824f0fe612ac13380191089099e7fa881f02ce093c3f98285119601fc040849f1e2e158c40d88da849f3fd440f8ff51196093c45a809d10ce01fc041807d0102099c4228f8b11ea1f5479e82bf041a09d2133c07f0102099a127cff500fe020440f824f108a099e84c820d0fa9093e7fa881f0b8a027443388cb1a62008c47a83430ace127c2fc913d0fa9090603f8081105e3c2440142339056416c3ff41d5838e225a0bcc6c91499029610687ba813b01ec8e28267108a0cd41af91c511ea228c1198179238a093c041807f116a09044438ef90e2a1c9438e8689092a0dcc04e80a500fa116c2eb90af111e1c7c40f86f903aa1a34336874884cf020c03f8179238a22d412088871df21c74364824c849f05e411991c5116a12cc451424da0b6207a120c179238a22d403f808300fa3ed43d182410e26105c4514241846605e48e288b50106072c1208dbb114509068e2881f0e3a1b2482d8747108905e68e281790f4609040ecc15709560cf403d8fdd0b5a0762120c24111b6207c041807d0102211482d86c50d4e1bd466f87f3173e221c2818f30848305e47d087a282f3207c46584a1048223d42fc807f00fa171412787f304ce18143b48cf10d121bdc4438179049a2e42133c5670fe5093e12088f50bf2093c5cf8886849f01fc03e86f919e219fc35f905b108a158c08188da848301fc03e8233238a207c120884520b61b1436386f50d0e13d43d184a10df205e444380dd00d209342e584a91bda1fca126c3a5010605fa120c33506b2120c45182410f46055c8f283c1065e155c3104241903e01fc03e8d2d110e038470586f88467471446541858b6a107c20d841d042e29c40c2803283df3bfc6dd813f07d6317a007c24f001e09040f780211c8a24b20f7c24f03de003c119824d04ce127c13487571b8e13e456b426d90a20cc2134cbb71695099e10081ee849b08cc0f7824f001e08045b44233a24a093c0f7800f0aca16fc119882721e21d5c3ac8dc714b6093427b8a888467093c0078565224608ca130c49f01f1094e26684cb2009093e01085651a663e9c071424d8672106c6f381570a5619544284187830e01a20f7c00f0a0615940f78969239e003c0f7896901c62a0453a8bb70eae1bf429741ef8a0615942f38159014e41ba007c263049a098c007853903dd003e127849f049e003c2f7875f0e523c8425884d0801f093c120845f1242093c2b28b41231a127c007424f81c6098c126cbb103dd0906120820702ce07c2120c0211c8a15941c784a101c50006026800084733c143c74229844a085e01884f104b2082e1f9856083fb26dc48581d113bd07e626e853d0b79079e73e839083b30d5419641d78946084c2b183ab05dd06f64f18fd883772d1c55d834915d906e635e8a18836b396407c41a9864205a472d41a3927a223a0d0c597033f00842f541918b1e46720c7c1f723ed063660785b2831717145c28d650c0a0aec10386c9249e0a220c4c4a10dfa1c9426a4187867212b40ab87b52359040e6878102830b0cfc48d4183894617820c0cd531d2d057e253815e82ff159c7a0417d8fae140a0b8c5fd1f0505b619e838c82d717ec60941658bf218fa0b0c5cb1f85057e2b38f4c82b70eac407414f8942) (ReplayFast.packedGroup 6 0x7d4570428f953e2b9c52e850315ca0a3c57090f3040e027c2cd8d64851f35444d64287842626b213fc1f504fe1bec0a5427f88aa07d40a58369003e0d9213cc33902ae2ffc255819a83eb1c2c27085c90bca151c0548d1f19fe2e0c4188d53000607d417f8ba284eb02943ab80210b7e1cf460a85fb001109be45b89ca833f283c4028aa0814b09bc0cf85cd014909be01085ef033e17442e985cd1cc625a45a582e30a9a2e0a0a5c22103e101f66ff875900f900760a585910b3a395200cc019003906be00c81ae84db00642b84269803218a2133c0190e45090600c863080270064009423980321982055c0190155076600c865883af006439541a180321a52040c08118f9060e0b48b74809f013c58241798756084c2b181d70b42168c11590bb030505ce0bc8eaa82c315945e6414781e2002209ecb511c822be209bc5512082139c09e41238aa215d405040f18bc602967c7844c813b084c4d840839bb23b42004c00901062d62004c00911d22d7a004ca89014a28e4004881916b1002600489651176048c04e80f1017a2c6a04ec009014a28e44ea82cf074a2c6c2b3809c824702948d48a388013048c5ac88bb0a222c6c5a984610a06154459c885f0011048e052800f1471029605289d90a7e17645ae40f181c232f417889091f0902960528b5916a62ce48ad8bb708be1d5c38582071d8e2b1c35a826e814b1dac753409d884a25944a980ba810727647fa8a8900ce2d7a040c0eb179101fe517899680f714f47ae40758672055c6f3855109c602a4272826c80db24ac04789fc803301ec04e80190eae067c2e8817300da15e4041406d80da027400c8757033e174c01088991c8a201a036c09d00321d5c0cf85d300da1f8c04e80190eae067c2e9807f0102020c40288330f7e226403a88068107027400c8757014901b604e80190eae067c2e981471152027400c8757033e17440ec8172803301b400c809d01062014052c147026e067a041c0190d8202740cf85d3100e416c419406d8d4601b412080f080db01b404187e1014a200a041c2070e16020c03f87151df2081c37886c1013a16fc0f8829109461fb414388ad0ace0ce425581570e7a2ddc30640f180321ad404e87db00fb0684175406d80321b04340809d00f601fc04080f100fa003c036870b040e048c0cf85950b9a165c13c87b1064a20d2091c019013a048c0b985d1033d048e34080f10246027403e800f00da43cc1478fc080db01b44608f050f3904de2e988a881e339fc00c809d01e223045db889881e30274878820102e501f603687e91e0a1e2200cc01901e201f409b868102471f6c036809d0246003c11c922f102d0066078807d0e2a1a040368373013a02cc11c8019100e07bc40540f184d201f607886c120b6027409b85cb0e2a1ad403d807f010601f43ee816105d60b540108ea710660a1c271870b0f32086c40a85bb0bc6212423d8835076a03f20b0c6c120b603c4103870b050e084c3d9407d8d821a8c03e808119be09040fb828681e304dc38a86b50d4609fc0b080f1040e0bc417580dd0b4601a4120807f0106099c3f340f182c209fc04e81370eb21c5435a86a30b7e01f4040870b03e212b486480f104ea337c11b87e681e30ce403d806902ae379c07b80f110a23ecc019416184fe027409b87590d4616fc03e8081074a0a3c38581f1095a0ce41498cdf0ac643b427b81730fce13a40ab8de71f3e0582149c6f1010601f43f685670802127c460428f874a1a8c1038293076a0a3a149c09d0d6a0bac2d087330042141a147c2410fd909e638a86a300fe020c03e808108f2180c24d82790f1109fe09b83371a5a01b404e81370ec21b6435a827f040e10fc0f885b905aa16dc176828f196109fe35a826f0e2a0bac2d18275013a09de0108ea684eb01fc0418267115909be17e820705d60b540818ba084d31b04036807f01021fec4418323104a08ce1a187ce826f1d8436c86f1010601f41198269094604dc137870b0fda159c1ff426f810601fc38a8ef90d821ad4351868100da01f410382410fce1f6c82d86f905e21f743868788826f020c03f871504d23be4360826f040e04da137c09d0e1607c44568019050d04de13a87150d8201b403d807f0102205c13785c909c6087410d807108461fec4418825064a178c09b427584d2020c03f87151df21b0435a868100fa416c37c82eb05aa09d4456828700321e7213ac07b043a086c03882770f2217b41d842698d821a8c03d887f0e16081c12087e11006416c038882e848301f40408fca84671bc4148809d004208cc401888d1c8a140c12088050fc108ce04e80210de20a442b187610db21b04036807f00fa0204441882f046630542538797003210643f080dd0d4a200a119c09d0ac61d642df84f710e5076603d857880db01b411981d9013a01fc0408455028e09d2036c1d9046602740a3806d04d220946a3827e80db02740ec814700da08cc78188e284d3084c149406d83b2027403d829304d201b40ec809d028e027403f88b911a23bfc454429380da027403f87c10f8a3bfc3df427fa1e205ca03ac213213101b6119809d00ea008413f87c900da1c2a13fc09d0042003c3e287ab0f9a2e7c3dd407580ea08cc04e80b1040e008403682211c7201fc04082759e06209484c884880db01fc041807d0b92)))) (q (q (q (ReplayFast.packedGroup 6 0x103c060829905ee2fc422781b105de3aca04bc5cb0a0617242e382cb014e21c40ef83ab0ac6012c6b2809708be0d9479940978b8e172c0338e57162101e603985cb0a0600640bc80170b92171c03c80810596029c4388563012e162c64f8cab18e20bdc1e680c117ea309c11784cf0d1602ec0254097802e171c2e583dd1136319c11e82f51895020664983dd194d01e60398179002e14e43e8858b1d620f3415c80b7037e02045f88ca518da308c64d824900f2087a040c0730a720fa430385ab091637642e485cb1d32140c0bc86090b8e0b2c0538563026a037408281670332023420186f31bfe396c0408bf317de2f745ed8bed099e11c46508b308103005c64e8e85180230346048cbf00f308bc320407382f2005c1e783d50b1601e403982b901022fac7138c9518ce324c0d887d1088e030412480b7043206fc0668c0681030d0c00b83d50b1615a42e485c70b9602046538cab17ea0b2c22383ab162203c43a789688103005c1ea858b057216ac30387d1079a02dc0df848b1be602046378be518da305c6008c6b088e133c6d3408184923b9c320866901022fc471f8c0a8103172c2e3889a80e70f540bc80170b8e172c0398c65191602046474073802e0f3c0bc85c70b9601cc7138c670102324a039c17907aa01e404b81b30b4e188c02f80170b92171c2e5803d017e329c5fa8c71088e0b2c0608297075601cc589804b0c8212e40eb40bf82f20f5403c8097002e17242e385cb017e2f94636844705960eac0108b10817f05e401e83d5012e06cc2d386230b56005c2c586070b92172c0608249052e0b141338263080e15cc0de88c31872122428085ae812f172c00b85c718de329465580818492226a03cc01707aa0f3c00c817905ee01e46378c95195632341248ee70c921ac41648115184901e60bc8019002e0f542c580790102045460d408182f2006400b83d50b1601e404083d50032025c08a8c26812f05e400b83d50b16006404b8115182d025e01e81b30182092414b8267080e15cc08a88c3184102061e78115183901e61ea83cf002e02fc0408e2718ce1f441248eb100f2321c47086488103005c0408c6d194e09243e88ee71d6219244708c8a8103005c30386090b96133c06985990096038c32380e10d1e025c0888bc706ea167c5e587d11d6100660bc80170272318c64080811832006463e84cf021a0f3c1ea8c790b16320c06987d10492192475886b1059231da086c0e30b96012c63e8503190217242e38c7b088a0b2c075856302b5006600b8c6300be0f8c1e9858b190631ec3e8824908163ac400c8c76810304e409d811718fa06dc64086070b5218240f1810d010246542228e9318f60f547de413b802e16a43048389198e070c4258180827332045f38139088e113c63e83d318f504e60bc85a903e6116409d813906162ea476486410cd208bc76d8c7b18060f547de878083e705e400b8c7d18c60f8c1e983db190631ec63c82491ce505e65ca81f316fa0b4c5c9844701d62dec2e485c70b960b2c0538b8902422e04267804b167e05e41dd40bb81762eba169cb9503e62df40d883d307b62e3c5c6844f08163acc3738de9246a34645bd41f397122e542e5811d022a04445c98b8116f6133c075804b088a10a45c783cf171903fe00b80fe812f069c7194059802e172430481f300b102260d9840b05de1992042c52106b901666f18220805301642e485cb1ccd006e1d589c2802f006c0428017011200a42ac82d3061e005c0448029010a156416985c91f2602c404b42cb914e3c4a00dc5890035077e2e485c70b96029c44d85430426229c5a2401b8596077c00d42cb80420bcc00dc01b0b52490c05b41df8c120c3c04b82cb06b6077c1c542f3861e320a177c6eb0471025e2e485c70442025a176ce750e790b9e085824e85cb07847fd42e386ca259a166c4b1010d0b1e25280ba857b227463f419383263f7215ac5fd04750ace49a82b1820e3962111c2e71f6500760528757004216fc39e801d1cd61104452401d8b7e1cf400e8e6a824715d446987a5024506f611181bc855b17ec8d842ab8bf61fda003c00701610a9e21381b4853b139449d429b8aa2343c0ae42938ad23702147c5d5245242da137c0a50eaa36fc6ab804114bd06d60da80e280fb3964700406780ce2d0c137835d0e16081c53e807d113e02943ab86b51cb201c455e426f80ce23a45a1415d89c6057447340679fea0d7453e8067139501f67fa8a7d00fa2d0c515835d0aca09ba03eca2b11d20d7453e828f00fa02943ab86b50e16081c72c922f15790a46010801c80fb1c2c103856712b6129c2e2826311a62d2c2fc807d0e5d0a3e587870b0ace081c01084a300390a1e2fd8eca82c308540b04137935a0a3c5708291050e213c09b88d283ef07dc72c429180962b9c149829115ca2b9c1438ae300961754281832923450a464d688e915c20a3e1478290852712dc56d42918b82140c1438ae3135a0a44506856520921cec36786bd14ba487482b8a9f1f162b9a148c28715c60a4457289ad0a7a171c26e804b14ba158c28287310e7636fc35e8e59153e0b847c589671e2a2b9c1a185d51cda093456e4291850e45dc571428f84262972143c84f14ba0a3c2bc8e0f15c20da454f803f15ca02943ab86b5050e3962147c03f15ca0a3c18a8a0d001e) (ReplayFast.packedGroup 6 0x12004c03b0e120024385811f1c4a138c272820a801300ec3818009158622bc01ec00103250026542803b0e062d3c01d8f03001200146c48b170162118402e403b950e00ec5ab80d7007901662b185f9009b370c0dc824e807b2a1c01d8b570ac645b40a38d65158a17e401e8005067e45b401d8b570ac6170412d821708aa259c6f1889315f100f68b68a8700762d5c2b18005146e08546b28ac51f16397489585a11b860e941d5918d163100ee0178005004a2a1c0178005158a047c2a8812315f2143c78d87a1001100be271829c804f15942fa40178ec21b643ab86c10e3239bc0139204800b3fd4017800514c22bd457c801715ee003c0528a110eae1ad4574803b1546027472c403b81e2259c6848008802f00bc5308941197a39fc09b4005802e2d444af80e30076257c0718e7f028e02943b8800501f100ee0258d8b1661005e00b8963150e074401d8123001200f458c80e11dde2cda01ece7f0077005c5ab803b158a00f451b804d100a0022026c96305c2295c59b403d802e45944b1802f1976159401e922b027900f62fc8146802f00ec00b803d01e2002405287551b7e01344b0800f1226259c2f88954809b02943b086d90ebe1ca425081d11c2e0d0c4b38f471666003c512403d814a1d8436c875f0e5224c417481d1156e117c3ca90970011005e01e803b002e24c465e8e7f1555005e73f81230012173c2fc84e3007a140c026894b1776159c00b8912809b048c2718cbd04ea005c50d403d9246074401d8a53014a00847c5876100121b6471b837d0686259c4fa82bf131d00ee01d8923150e07440108e65028d00ee16b803b040e396435a86d3007a3964024c6bd0ec2029201dc1f10076396435a86d305ae00f64b181d11b921adc1198008807707c406d89630076048c004403b83a20b0c59b402f8076471401780a50eb2257c7818009197617e401e80b51461011e2b18274807b00ec07191c5005e3c0c00480211f6e0d4c07c810723ed00ee01d91c5005e02943ab8f03001217e401e84b7023e08ec599403d807647140178f030012216c1a18fb68077471401784550076044c0f8403ba38a00bc7818009007600f45198a051aa225fa01ed1c5005e02943af87290eae1b0478180090042056430a8ac312c22ccc13a82d71c4247dc22f909702d209ac192403b93ea003c542402f9e0600bc543803d158a2d44004830f0d220d0c59b803b02e500f671c802f81b22b148b28a37150e275c1068b9b1ac900a61d28132803300043064017866e259c12d8a7106ce00bc75e4005829607c417089671e8a0d9c0964001800a000400b8d5e800300141f38019007a00140008609024a04c408c86070b3e329c5fa8c91195500660028001005217242d38131009a00642d485c70b9614e41eb853300920d74165853d113500f600280010052172408c8f93009a169c2d68829061900a600283e50052006400285c90b8e172c01e804700b20f641e88c3f192e10a47708a7280b300a4023805901d5011e01e800507ce329a01ec0190002001400b85c70a7200f402f8c6d1876012412282f502560c3c02389b680bf00a4075803d00b3037400080050232150c062403d87ae0012014c001005200f2024cc4f194e16a42d385c7193614cc042403d800a04c401e40298002001409281df178100660008005025616a46a980290032037400080050232169c2d68829061a013415b80b7038234740f84047802e322c636837518450066010800100320014303860907ce167a01ec12517a500a6000800500320f9c1f283d7005200846558ca7193e111407540298c0e172430485c70b962f4c2cf82cb0a82226a00cc1250009000600283e50032320c00b8c63000a171c2e58c7d1136077c11f8001185d00661f380058b4e00f478785ad007a001400c85a70052132201ec0050b52071c4218180805307141864019802e16a400c858b0a9a1d9200cc0190ae607ea00cc607000a00a415b85830ad212c400b85c90b5a18242e3805906560a2400c87d1004220b47b6843103ce30445fd8c2d185630cc1ba831c803330fc2e485c7086203c400c40298c3a0ae40ea4019a1160262002c01902f2005c01483e307b600146378c9519563b9c12486490d6200f45f98129025e2f541e18c24807b005c63782f7191a0b2408b8c24800b005c1f1858b07b60f4c08e8129025e011c060803d197e1f4412486470c921ac40028bed179e307c1648c89057202dc0df81831811001665f86490d6219041248005045e2f845ee82c905ea2fa201ec6070c12327c64b8bf5007a167a023c01718ce31a45f28bc7007b102c2278048805305e400b85c90b4e171c2e5807300f2188c01e82cb0052162c2a683dd1136077c040804718ce31946348c75075611143088b12808f017c060823d008e31346258c49052e0222023c01703f601640238c351866022461b4081802e31bc61e823d18a207ec02c402980e600f40bc858307d2005c2e385cb0052226c0ef8c2d049230fa01ec07900e605e402f8017194a31b46458c9b01820a5c0d9840b03ae190401e8583197e329a01ecca500e6326c2058079191606cc00b8c6d052e05e4060805f0b1632a429c854d04da0204292803d189e099c0fd805901fd01e6039801902f2017c00b8079074a0fa42c1854d012e32946368c9b1952)) (q (ReplayFast.packedGroup 6 0x41b540c3895a119c0c282171a4e3312000c0051cfe1dec38b8783231a247420885b10b6a16e420f83b7075e000473a8205018501d603a802e80cf17e409940538946288a00dc2070162002c15782130035002e5b1800b00a6045a005c11100ce00145b18b71168a2a542e2805315a2002c5938d890e8625ba005c00b16060c3c0298ad1152a04445b8818d05ca25ba033cb4516c62a540298ad100162c0c033896f01b22e7c3fc8b2681b3019c76e8b4502222d8c0298ad1152a0b5c5b885f90f3e01dc59384a90836119c8ee405380161154581400b952a002c521811101b20014086896f0b8a0dcc776879f05560412005c10d01fe014c08c825b12de044406c800506e62dc40058eed1b9a04fc6dc40ff823204445b8819501b20014086896f0936171407f410d82320ce408880d9000a2dc45a28df70bae0434709877f0db20de40e58114821b04440868b708233044406c837316e22b4408d82d7168a37dc2eb8c531c260aec3bc877f0d6a1b040858e59240a25bc103824b04ca186c521411196c60464092837f15a236240884125952a3e2c56885fd05ae04941198f031dda25bc5b18a951606433c78c837900a646ea092cb63219e3e2c56885fd1e063bb424f8b030f3e08cc3b6411d86262ed208ccb63023225bc08e837f022d047608c896f00ce178c46e8f0f1e1a071c3de8257016d04665938a951e062c0c5b18cf51689044e08982732305036606c8b7106e6019c5b18eed1dba04641a182e1168a2a54092811d00a61e7a092c4b70bf2171470c411d80ce25bc08992691485041636981048233019c1b98eed16c60de43688dbf23a503661b98b7100ce2b445a28b631dda0b0a033c16701b2019c5b1811706fe2dc2033c11900ce2c0a08cc08d067a12ac46e8b6302222b440ab8de7044607840aa81970065045e0888ad0811b059c06c405396c625bc0708b2701ba180c0e880530d761ca49418005168a12cc26a405392de038459380dd250625bc0e8800500a62b440a08e59040e2d1467784b3082e1c747ef86d90d9202341be828b1e15014e4b780e1164e014c4048b45040e2dc48c58a568227180c13890a90d061a1c6ff86d705e2053c1be41118f3e127c54a83411ac9019e5b1810d168a185c3bf86d90ef21b0435a8167152a0ddc1bc81cb02222b4492b8eab1cb2019c132800522d6290c142811282232d8c0868b450c2e1dfc36c837903960ce40888005022b45ac089cb45238e04fc08984ad1c29044e5b18b450c2e1df439484b705961342088c10d168a04441b38b630c2e1dfc36c860f02ae10644a180dd1ead044617080230b4a00148b58cb6821b2d8c30785f906e60d0c08d82e100461694002916b027e433c5a28e770e361da43cf83730c1e065408d4107882a12741fa41059ce2279207fd0d71689036614280c080cf11b456886b51cb6145433c80c91cb2010c25580dd027e1e1c33385c50bfa059c07384a30f3e1cf201fc9af01b200fc0338a5f020a03ac576856301fe1704109807b0e761b3c35e90571cb2067c579410581b200fc13180eb15da158c07f85c100ce297c4d7892f20921cec36786bd20ae39645798f8b154103fe24f8aea81d723a406ccaf101b2036e3ab80a481b32bc406d80eb01b22bb40108a5f10aa2f1448e8a0e81d72bc406c8aed0042297c09b80f115e617e473182430ead036e57880d915da02943ab86b50e66297c01081f10ac6081c5e140d981b203c457940d9935e036449f8a5f15e2215405e8137197a2baa06cc0d9141e2bc452f83090e16081c01289571bb903665788a5f041a159c14884a7094624fc18481368003000439640d780023752069c0010f150316000927c8187000410140c18002346a05fc0011a2d02ee0008fdc816b0004275409d800237b204cc0010b75025e54e82d715b1022624a87452312134a042c7570d6a0a9a040c0a50eae1ad4040870b040e3102040c0f10bce226c4b488a1059501e67378265240901ce00285bf046d01760008f3e808329148ce89e68077000419e8a3f1a360012004c349031500167fa8147000a010401d80a50eae17e42df8503005e2e7439e400580ba01cc020800900760014508815914c1001601d800500e6080402085cf00f21f945028a35035e27d203cc03b001e01ce73f80410076029402e87570d6a00245198af715862a1490e8e5905ae005a02ec00118c20012020c0010082360c002404180ba00ec01080090102010402e803b014a1d5c2fc807300f2294c1218aaa80f3085c002833f007600842e7825b02a2259a039c005067e00ec0108b17169e2b0c10b846104b6259c7dd8de28083017401d80a50ec21b643aa8dbf0eba1cdc3ab86c10d6a00842e7800502ce02147328e6f0082401406181a705760a6420780790496186c1038e5900e5021601d80210012020657b81370f9a2bd203cc349240a0c8c2d082df05ba052433e8e430e420684055856f00ca149a039c05d007602943aa8dbf0eae1b04399802100122a145308a6d06922efc5bc405d807602943aa8dbf0eae1ad430780050aa2343c3858511040e009402e80731eee294a039c6fd0d6a39648608503007603e45558ed108c23d5202fce630ec21b643aa8dbf0eae1b0492b8e051cca40147378041035a0a7c061840f0d3501760048a611cb22a8a004c0090f86) (ReplayFast.packedGroup 6 0x1ca4007892714ca29ec3ca80e28073052c385803900ba048c01e91590eae1bf427185511cfe3cec0548f5f123e0e947408109086a0d0c2b489ef16822a047fb8a748073017401e8017001e16fc29f8a9313f624a438584e3024627541038039153501760a5801700ba08342df80a50eae1d6435a82eb0b3a39fc281925080bb008402e8e7f0a0501760f88207007a048c8ac87570d6a1bf417585a31cfe048c27185e71e7615441d283b91ebe3a040848435068615a43a781010856288a02bc0050a0616bc23a8ed9132900f601e82e1147633fc03385e5003215342b981f51706162c255827d03e100f602b81f50bca13a404c8d1f09023c341f58411014a1d5c38a800f00ba0c04002865d007901762f284e90132347c2408f0d08220294281805d0a9a09fc4f8406785020cfc0f8405789d2179404c8411014a07d4007805701e2140c453805d00de02140418df900cd021619b84ff04b602fa041c4e90bca026420880a50eae1bf435a8755004207d428c8017001e02142e784b7161a225455d8a7b085a10ac10888bf01be47dc1d381eb0105021607881f5001e1b5437e86b50a32005c2df88df16522b4c5a38a97085a10ac16b82110ba6037c72c83a70e9a0824041c4df002501be0fa80a509d2179404c841100ae03c4281800f114e01743af87291a3e121c7a28cff04961344033c00f114e140c07880a50eae1bf436086b50bce2cec5b2804b01f2038c0da8ff705ae481400d8afa80bb1d5c38a800f000a16bc3e3847280af13a42f28099082202943ab8715001e0c04002865d1a3e2e2c1f5803d8b5e11ca01dc2951ce9008e0078a15243a299200bc02300ae00ec0338017021e39fc0378998802f00ec03389b900ae261c011870b040e138c687801700ba16fc03a8f3b1cfe445c48683a5007a0744099808f08c20472033c1230045015e011829b002d00f601d80f1138900ee01180170076040c011803b002e017400284b509c61e9427f8569211614e4041403b80ba015c230803b147e001201dc05d00ae11847968759093a008c385803b0bf2005c2df803d24a223e202bc0230e163e6c00b80750076008c79288f91202159c1678c14807b12ac0ab80668077008c3858207007617e402e85bf007a02147318757016a3d3c1da80fd00ad02d60428e630eae01742fc85bf197a015a042c03b004601742fc85bf059e3d3c2308cbd1e5a1d5c02bcbfd12f100f6011870b007a07b44ea403d80ba001425a803b0fde059c01180171cc61d7c39480bd1e9e12bc2308cbd0176458c4c5403b80461c2c103805d094217e42df8c1520de27542718461074a0ed4099897c80470174007849f01e2279c2fc8023130633ea011c00f00461f2c01e80168047003c07889e70b9e008c483805d093e005c4d981d1004230543f881951305008e007802301e2279a011c05d001e136402b80050076005c3ba83430045015e01d8a3f00b900ee02e800f1a05005e02b800f010a03c44f3803b134a01744df8461177a081c79682d70162005c4d94085801e015c4d285fd00ba02144e48d891305021602b800f007602144d2406f81e215ea02bc06f0076015c05a80c1004217bc3ab86b503ed030601d805d11fa32f44ce40b580de00ec02b805d076a0b3c38585ef040e1d5c3af90a301fa1ad438a8729000a396447e81a3133d01be73f805d08c200ec4ce802101e20174230818f1389015e18483bb0e16081c18485030076154401085ef0eae1ad437e8e59133a0bac2d1885f085500ee02b8e7f0075015e00789928077003c4c980f113322dfc796875900de23ec4c689891356140c2df872f0e163cb43aa8dbf00ba159c4bc803b04360874271805713160014166900480df2624007899301e2266402e850301e226ac4c6846100de3cb43b086d91b92262c08f8f6280df41b403787d280bb017405287570dfa038c48280b500962bbc4e340b5816a017407180a50eae1ad40f8820705e2037432640b5801e276a033c33903363a2a02ec05d1302003c4ed80e3014a1d5c35a870b040e159c0da82f10522037413c858080bb003c4ed80a50eae1ad43858207004a06d201cc3a500cd003e02e80a50eae1ad439980210ac600e400784f3040e11dc2ff85050a16136c1d280b5044a4504538823b036902d64da8216813b02d4069406980d20012042c1f103920292039c493013900e601080a50eae1ccc02e820701b2179c01080a50eae017410385ff00710176039800f03e2014e19f80c0807308ec01c4047950207bc4968a5b19de2a02007c709014a01743ab82b500a6011c05287610db20174007890f1402385c1a187cf00a6029402e800f008e280448781d109421d7c3948a0b1e8e280a029c0f1001e036c02389dd00a608ec07c4053801e011c4ee8085014a1d546df80db00a6003c2df89ff0ac6049c129873c80a71ad427985bf05ae396480080171cea014c44882011491014e73a80530e790216023800f142602944ee80d480bb13cc02380850149011e02384f30295011e02e804701e213cc00785030042288c6c78c1480e702943ac807280bb02943ac80f3030e01ca023c4250b7e011c01080a50eae07c410385ff00ba158c48f873c80bb07c41038276808f01742558005084a140c078846d008d03662b18fe48003030c00285fb1cfe119c2df865d0e5e))) (q (q (ReplayFast.packedGroup 6 0xa2402887b9011a08a208ecbb304761de208dc05301c6024c2eb849f096e497208cc2130109044e2ea8e6d02e21de2005c1d102250006000800a811b000404640978002025a08bc0011d7d04560008f2a80db0004036407f800201fa088c00103f903a600080e8818f0004063409b8002026a086c0010a4502460008090821300041ae4105800210c2081c0010c4904060008f3281ff000479140fd80021e7a06fc0010509033e00080ce81b7000490d40d98002459a06ac001229d034e0008820818b000446340c38002218a060c00110d102fe00088f6817b000447840bb80022c4205cc001157d02d60008b3e8167000453f40b180022a9a054c00115f90296000890a814300044b540998002246204ac00114cd024e0008a588113000453940878002277a042c00113d9020e0008a208103000451e407d8002285a039c001149501c600087f480df0004584406780022b6202fc001169901760008b6a80b7000459740578002282202ac0011565014e0008a9c809f00044a24049800224e2023c001135101060008976807b0004516403b8002273201cc00113f900be00089848047000449540218002265a00ec001136d0066000895c802f00044e1401180022542007d1ef0009001e20d8004800300440788001000e003c00b801914ea293c05287551b7e047c0598a5d176629aa00cce7f000d005e0038e7f002e001c3858207002200848fb80f9002e0084003870b040e47dc00780110aa201bc55488c51e71005e00780070e16081c0788011003a396435e8761001e001c00080190e16086c078803d002e456473483051659007673f8ab4801f02943ab86fd0d6a000400384e300321c2c1038d0f002206d42308f3b129223b41d2902f0bda0012003c01900020cfc008800f1cf60b4406280b1000e085c1148de30126015412b816d03ba02da007c021003a0014011802f096a003c2e7801101e2427c29481ba805f00041318011007a005c0078b61117a03e457d80e30a7e38148fb81e900bd008e00e800f002203c401e801716de2b4c54b87270ba239a416b87570ebe2d9480987150e5203742d78005093203c4007803d16de174400c8023095a2ca423091a2804703c400788e5000a000400c802301862ca2011c01900020cfc23084150111007600c8053000303c40088019014a1d5c35a86fd000200742718551220e00bc0878f3b09ca15842ae8003040e12ac28183a50ad20d0c74689ef082225a42159208803b03c4008800f0daa000405287590b7e007450389c124a1007607880a50eae0004008800f0daa1c0c01c86b5002e00740114039801e16fc4f582ec803b02943b086d90eae1ad40108017001e492c4fc87eb00cd000600c80f11cfe003c0088001014a1d5c35a897b0a6e001432e801d082216d401d82a6800303c473f8011014a1d546df87570d6a1d642df82210072001415382870fde39d46958569003212b401e800f1602000401681fb1c9500e662c8018802303c400880190037009468780748023006419c8e1d05c2115401e8017008200e40fd825f04ba011c25581570df6089c1a18367003612c404380111f3e18d41c1883b00b6048466a4047808e003c00c80a50eae1c5402082e108aa16bc00d83430b4a04fc02b83b72319011e0078019014a1d5c38a80410072097c19c8e1d05c211542d7801b0686169409f8cc500ad006e05287610db2003c42d801a807302943b086d90eae1c54007845505c2006419c801706620cac09f815302ae0d0c00280390ad215742af8e4b0b6a0fac29b8ef9143e467409b4041867238741714039814a1d8436c800f13de006e0208b048033006401c81f1040e138c6878047002e154473f8f3b02ba140c1d2801b009214fc73491f70eae03e435a86fd05d6020403785a31e7210ac2b48cdd1551012600d80191a1e39fc01c855102ba07c4091803d040e011c0108081017247dc04a8ab0803700e400c8d0f1cfe15440ae812303e2081c023804900f9006605287610db21d7c39487570d6a006401c88051e06011c00781f1040e06d472c8aa515761e5449a40198032011c01c800f014a11543ab875f0d6a1c54394801b009e07c41038e5905e206d45cf8abb08be068c002404f808e003c159401b814a1d5c35a800f0032115402380390bce01cc0278971129e256449a878d00363962027c0a50eae1bf435a8455001e013c1588aae809f003c57792631575006605287570d6a003c0238019009e01741588aa480bb0294023805d00e21dc407c4071814a1d5c35a8021008e00e41318017001e1e6c49a80679cb2082402f405d8eaa36fc00785e90ebe1ca40078771094207447a38aba809f011c00782b115a500660528761001e00e412d82e1003225c4582824716c9006601c896706860cdc170825b014a1d8436c87551b7e003c01e8e8313de216c2b48f071bc60aec1bb8aed009e093400c4047801e011c53d800f008e00e402e9143152e02943af8729001e038c25b883708be3d1c1a184d71ac5011e01c811f0072343c2a88f1b00e21544071804700ce33741378a5080df04241a189ef00cf15a405040478042017401e8a9b0ba229a4071892d03a21fc41a184a10072154476883a5014a1d5c38a86fd008e2a04002845f1fee08c453a84b1000634fa02ec1231e0602943b086d90ebe) (ReplayFast.packedGroup 6 0xbc04c810d008600f47ad84b70312115409440438006159c07880fd004a00bc08680810106015c031803c805f01cc271800f021e1394883805700fa33fc21a820705260422001c0f100a2048c001806b005e010a035c08b011a081c04e807502ce03c402881230c0615447688025074a0b5c17586bb0d6a1c04369806b013e016c6e4804a813f03840ae409d80ea059c02881370ac6000401280cf0152018c075407580a2000c03a802f009d01d603a808b8e16023203ac0f1040e01d4020856300020094271809f03fe0a3c0844075800600be09e80d68007014409180030ac600042a88ed1074a03c403380f9096a015430181011c35000e078800300b6158c00080250aa2028c7688f1b01be01041d28207002a143c651824b0506037485e90988007000c09180db0ac600040128551013e3c6c0258109040e38447364003800600942b18001014600bc0504003804a02340c680df0aa201d41a1834900060304027801511da1c2c79c8eaf01da0a0c2bb819c80eb105430085510226027c08440438092048c05c80670162015407c81d1008501ae05a80b9003202ec02f82a1007d010e0958024806f038400540359cb2006c178403382c6052a013c13f07d6052a006ce2f0c72127c7c68d6500860b5c21285fd02ce0c240738001001a051401382511e2d00c603b80188057056402d401d8822001c259849505f1006e02480e100a9005600a85630002138c687800f027a15448838fbd1e7623ac7578d4d050605344764015827a17ec24984ad21121d9c00780f10066105400a806f003a025405880a905ae35940188637040e05542ea802a802b04f42fd8493095a422400d80f1006611440078015020600d407c8101020d00d62fd83490636047c103870b02a9005624985fb0c0a1b64305801506ee019c0298085057e062c0394033895a422400d800f027a015409b805b06920052015d0f3021100562498753005617ec24987671b7e1d4c2ca8014803703c400d402f8152158c2b3800101021c2c28787a101c5006e06c813c802b124c17c86190ad2366a007c12301e2003c03a8004802717ec2e2860523c60ab2002c02f02460ce400085c10aca00cc00a803501e200142fd86050e5e1af439a8707003603dc0828d4f00d60314071805d05d60584888804d0b2e032c16c83a50752004c7ca80d9016a1bac22c8d9d006e114a035c56501ee17042fd872f0e6a353c06c80f7095a17ec3b48729055a04fc0cb8f9f039646e47ca401b824600142fd80f1006600bc00085650116006c03581250bf615942e085a10062007a035c08b07560002018c5fb0ed21c6c056402d80a6038c05980a71375007e2b28053042a047a00ac2e1005e00042b28033002a0014078800f01b200042e08d1f07d60be4208809c802b04240198455005e00042b285c1067203c400f80050bf61da40fc871b002a01ac0458415010a17547df801b09da0b5415e401b805e006c0714015805a00c4278801480d700cc000802f08aa00142fd801f10ca13bc057806b01c502be40a84ad23ad01ae0198001005e00142fd91350ef215942e087690e36014c09684b50ad2156c1f59173016500ce2818123093205f403540158066097c00a856080e315942e0821523ea02ca035c339028e001c32a84ad0672051c0a0822311ae3c72017c0af0ad2048c03880f1029213e4045808100e6001425a80750ae6000408483ab0baa184c017806b0ef102be0918071015e0526091807501f902be00284f9011610542e181230102127c078807302920fac79c8001015e00e20a4c081096a0be2057c12309e603f400285fb092e0eac082804c815b136c2c9851a8037001424b85fb003600042b2821507560132045c0f10246020c00285fb001e005c03a808b0a0600040fc8108811703c402d8123010600142fd800f00ea347c281804b0002233c1f584b50aca022410a860523c60be2002c1470009003e455801e800b03c409e800f011602b405788970009003e007833904ba0cc419785b7070d003e09e81410672088c435819710de214401983310666003a0a0c1410292052a002c147027a00120aec413085d056e06a8f8c82b3014c070804080ff01fc05241578a5a04220aac0010426034c0824153800e04ec21e40d981b20174259805e82a30a8c010414f829e17e40788052829f04bc01c802301c6074401283e102731b4c09c4005891a00120a5c48f000905261f88004828f055c00241418842001209ec4ab000904ee2548004826b170411b4133894242a2098c49515fd01de24e8076825f03c4069c12301c6127c02980d3219e014404a809301c604c41a48025025e1d4a098d08f00a5034e14d80d3211200940288095023602ca069c05101c6024c02980d3012a144401181d1026900960998025026104e67388020804b025407880530ac60004071829b004a07440498135858602ca012c133011a03c402980950046034c28884e31e76022407183a50ace00e4012809f012604241a481351be2001209ace6d0ef21bf4835902e82670144098c567007104be25b80b2825b355c059412b81c23bba094c09903a201f2093cde9048104960828dc2824737ec171411fa256014a05bc04b026e3c64008408d8ac60002028c05104ae02345928e7b06b5023673d80b680a30cec168811f051a)) (q (ReplayFast.packedGroup 6 0x1405880a9093e093c35e8fb1012900ce007800101e201bc007804f01aa01f400780a90ac600fc25b85c10bf238640e680c3039e05942eb8753054a023c3b486f707fe102405586cd04721bbc7e683a920ca05ac1a7402b80be0d2405c40298006475c040401380be042c05c40098012004c010cd890005004e00080f10012001407f8013004200a40338003017208542b284ad077e170407c826101ca05945e685b10b6a15a428e853902ad00a601080130002085472c8dff0012000c09a800723f900860078009000a03c407f800100fa015c01e8073023a0202009c0f10026034c01c401381e20024002800f012a02cc00085650b82046a004c013001e03c409180ff01aa00042e080d30012013c03780b10ac60b5c0078003007e38340b5801b81ba04ec003914c8013004c07880d3024603fc06a80010036010406f80490ac6002200dc01301e2034c06a801b01e2048c07f800105ce158c08c8d648037004c07880d3024603fc06a83bf0002158c47786cf008e01ec5e881090a72006a00cc6050d921cbc6ff81a90ed9004e07e80010042004c2fc800f01aa1704005c00b010204a470c40158bf2170406a800f0e5e000c01e8015010204a40984013804217e401680fd01aa00042e08003005200643a5872f0ece1a9c6ff8e070046085400a82eb0056429425e82db05b20fdc009825519bd00ae10a8058805300842fc80fd01aa00042e0808f0e961bd41ff80010b82003c06a80210bf203f400180290e7a1c943b38dbf0c0a1a2436c874b0d4e1b3c1d483a5011e00b4202802b02ee05ec0d580dd00d2377c05480b506960df4160904d04d205840a7402b801e01942e081a502220a8c824820f01520f1c32d827b039e393c71a4029804217e400085c11f99008601680fd001e03540788001000601bc02080730042023c01880290212137467c8dc304560f241f585fb0e720dd409d8007005500c6078804100e6023c010800f00de00042e083a5012200bc13d82bf010900be00185fb0276001c3d68313087500b607e800f01e200042e08003004a01bc0208073011e008401683a500ba024478c83790bf61b4c034868101ba04ca010c0f100e60084000402d81e2003c0378001005204240c8808480571a1c5dc814a8053023c68f8cff07d6092c2c6817e804b00942fc80fd001e035400085c10ece36fc014803f0c2e02a2014c5f901aa03f400085c1227a00ec2fc80d50002170400190d70276001c8eb814e804b17e407e800f0002170403e80991e320202010c21500a5006e2f2822c802f119c20e881501ea110a007c00f00a2153422a89f0802b04ec00391d4802304ec019400f801e15440078ed1076a000a007c10900063ed406a845500a2041400084dd01fa003c29e80211aca011a007c00300a203f47da80d501e2115407f8d590001002e04084b70079000e005830f002e140c00a800f040e42240788003002211540054017801e002c028810f0441005607880530bf2002c0288039001e081c84482210aa2043c2718ed10052008a007c0f1001e014c0718089000601dc059400f802a003c106800b00a2020407880730a064224001803d022a25b2007c00f001630c4281800318b6115400b400f8a06422400580f100060cf40078d6500ce03e405c810113a5005e28180031aca006a00ac0170076104c00580f1010a17e484480030a06021c44d8bdf13a60cf403f401181fe181435e8034801703c401b800b0022005401280f101a600e402990890006140c2fc873d0da6010c049401181c6140c844800300460744016400b806e0044017800b2112000c28185fd0ece1afc3a086d305ae03c46b2802b00b601e4041402b8a06000c6b290890bfa1da438087670d7e1d0436982d701e200ac7fb845b022a01e402e402b80be01e401e401181e2000c0088015004a00ac02a4011805e00dc281800b211203c400180c70062016c02580110bf20f840314031858e010401880a0805f000c035802f01e2048c015c067005603e2017c003006e140c078812301fe0b5c017833f00ea02fc08f818b040e0d0c08181550aa2410428990f3119208d415488ec80eb0d24423402f80d600bc01b406b81e2048c07f80372112000c02d805501b601ac05b4043a496008201bc0f100de17e409b800b000600fc20985030ffa02a2005c00b006e04da005c0f100160054012803700aa016c04482d7069201ac021808280d703c402d83490006140c423404383b6005a01bc3a507563d24000402586720092015c0770171002e1d2908901e2000c06a804300d601d404e809f005600dc62d800b041a029201bc5f90b3a022c042804108b61d42015c0f1000600ac2fc8036813f03c4039810d02523bbc01e403781aa00dc00c8077008102760788053004600e42fc83e103a204e2045c5f900bd01d607180f100ba17e405080810006200477587a9000101ae02180d52112020c008804b000603c402d85f90e7a018e36981d11ce2005a021c0d5211203c40018123025e03fc021805b00aa0344008404381e2048c07f9089025e035400180430e5e1bfc017801b1eb602e2017c00301aa04bc7c680f1024603fc09780d5000600ba021c0f1024603fc09780d5000603e40ad802f805603841a480df0315009640d80048007000c07e8567010203c40398083004a) (ReplayFast.packedGroup 5 0x3fd40008e7f000500060038499001a001c00984bd082e175c007800b0022001404680330bf2002407880010b8218143b390d70cbe0be415686bd0e0a0d3404d8093022e0bc422b80c9002d004e0058011000a02340038033001a03c4000802b007a02e4059849900e23592008c00d0016000404680110072041400a4011800e00042e080d5011a003400984bd0066105c15685f90ece1c142eb800908ae0334703917300220d3430286a9002e0544011401780c2170430286bd042a444402682eb008a0e5c16c812701f5004e019800d001600042e0808d0bf2035430286a9007a03a47e3803a802300b4005c0f101a6048c01080d5011a001c00680010b82002c86b80190171002e00085c1001e03c40918021011a00342fc803301aa1d2c36787671c0e36fc003802b097a41348b9856907d63b94084807b0205001e04680f10016048c00b80d5006600342fc800101a6001c05082e701f1001e0198001002e0354006800b01e2034c09185c10bf21d9c6df86050d7a000c003813b08ce14340a9843b01ba03bc1788011040e218478382590ad2112c6ab801301bd005e0018d890017000c00391fd00021704007800d0bf20354005800d000217042fc80d50c0a1a2400180070276475c06a8003000e04ec00685f900660004011802500da006c099400d81e20174006804101aa00042b1800300be170400b8073024603fc03387671c0e33bc09d8007003a119c21d401d800603c4007801700e6048c033800d0082017402f80d5000217042b180ff0ece381c67787690d0e024400e801b02e9007601980f10002158c006804100ba035400785c1002e01cc09180ff0ed21a1c37b80670006017c3b38e0719de04ec00383a5003a02443b6816f06363834029401d98ae009c7b7401781e2003400780910082000c131808f002e17ec0178fc506262e945d5812102a5005e13180f1001a010406a80010ac617043b486f70062057a006c0f100ba003407880010b82158c001805f08ce03cc0988152801b0014078801700ce00cc1a28347000217042b1800300be02f40e9846701e647f40a9801d00a600341f681d8802f03c400280ff006600042e080670ac6127c3b38e070c0a1b2400184ad00be02fc05e846701e647f40a9801d002e014c04b80d91db20fb40f28b850eda3aac00f81431c79009601480e28033035407880ff006600042e080250082158c00c402581aa03c407f803300020b9c01280df0ac6062a019c00f007e03c403780a9096e127c0198123016200042b185d70bf2170404a824f0ea61af472c8213020500ce000800f01e201bc2fc807d0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29085 : (runProg 6 (evenMask 217) (s29085,get4 s29085 0) p29085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h76 h84 h90 h91 h100 h102 h104 h107 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4274 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5222,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1949 38),Z6250,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5389 u90 90) u107 107),Z1107,Z1107⟩,⟨Z2332,(R Z6558 u28 28),Z2332,Z2332⟩,Z3452⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4911 u84 84),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1384 91),Z5638,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2576,Z6990,Z2576,Z2576⟩,Z3713⟩,⟨⟨Z684,(R (R Z5066 u84 84) u112 112),Z684,Z684⟩,⟨Z1638,Z5970,Z1638,Z1638⟩,⟨Z2869,Z7601,Z2869,Z2869⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4308 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5275,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6326,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z305 7),(R Z4614 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5512 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2364 62),Z6650,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3524⟩,⟨⟨(R u76 Z584 76),(R (R Z4943 u90 90) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1470 u30 30),(R Z5772 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2623,Z7168,Z2623,Z2623⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R Z5107 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2946 57),(R Z7737 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4403,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5298,Z980,Z980⟩,⟨Z2187,Z6398,Z2187,Z2187⟩,Z3351⟩,⟨⟨(R u7 Z340 7),(R Z4651 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R Z5559 u112 112),Z1196,Z1196⟩,⟨Z2443,Z6780,Z2443,Z2443⟩,Z3591⟩,⟨⟨Z609,Z4983,Z609,Z609⟩,⟨(R Z1547 u90 90),(R (R Z5801 u107 107) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2681,Z7393,Z2681,Z2681⟩,Z3800⟩,⟨⟨(R u71 Z746 71),(R Z5152 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,Z6114,Z1779,Z1779⟩,(R u62 (R u57 Z2970 57) 62),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4451,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5344 u90 90),Z1070,Z1070⟩,⟨Z2254,Z6486,Z2254,Z2254⟩,Z3390⟩,⟨⟨Z459,Z4690,Z459,Z459⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5611,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2535 121),Z6852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩,⟨⟨Z647,Z5030,Z647,Z647⟩,⟨Z1588,(R Z5838 u112 112),Z1588,Z1588⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7529 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3864⟩,⟨⟨(R u76 Z796 76),(R (R Z5177 u84 84) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1860 100),Z6182,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z3055 121),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4282 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z866,Z5233,Z866,Z866⟩,⟨(R u7 Z1993 7),Z6266,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5396 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2342 u125 125),Z6574,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3458⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4916 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1391 91),Z5652,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2585,Z7031,Z2585,Z2585⟩,Z3722⟩,⟨⟨Z691,(R (R Z5074 u84 84) u90 90),Z691,Z691⟩,⟨(R Z1654 u128 128),(R Z5990 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7627,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5279 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,Z3318⟩,⟨⟨(R u7 Z315 7),(R Z4619 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5542 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2380 126),Z6698,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3534⟩,⟨⟨(R u76 Z588 76),(R Z4947 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1487,Z5778,Z1487,Z1487⟩,⟨Z2655,(R Z7250 u28 28),Z2655,Z2655⟩,Z3762⟩,⟨⟨(R u7 Z716 7),(R Z5113 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1718 38),(R Z6062 u28 28),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2951 121),(R Z7763 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4419,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5306,Z989,Z989⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z4666 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u56 56),(R Z5566 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z6802,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3596⟩,⟨⟨Z621,(R Z5012 u107 107),Z621,Z621⟩,⟨Z1557,(R Z5809 u107 107),Z1557,Z1557⟩,⟨(R u100 Z2695 100),Z7421,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3830⟩,⟨⟨Z754,(R (R Z5159 u84 84) u107 107),Z754,Z754⟩,⟨(R Z1789 u36 36),(R Z6130 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4464,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5351 u90 90),Z1082,Z1082⟩,⟨(R u76 Z2284 76),Z6506,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3422⟩,⟨⟨(R Z464 u12 12),Z4703,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5617 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6878,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩,⟨⟨Z653,(R Z5037 u112 112),Z653,Z653⟩,⟨(R u91 Z1592 91),(R Z5846 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2825,(R Z7578 u28 28),Z2825,Z2825⟩,Z3874⟩,⟨⟨(R u1 Z817 1),(R Z5185 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1868 100),Z6198,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z3092 u64 64),(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4287 u90 90) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z5239,Z878,Z878⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,Z3231⟩,⟨⟨Z268,(R (R Z4594 u107 107) u112 112),Z268,Z268⟩,⟨Z1129,(R (R Z5402 u90 90) u112 112),Z1129,Z1129⟩,⟨(R Z2347 u125 125),Z6602,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩,⟨⟨(R u76 Z575 76),Z4927,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1427 91),(R Z5759 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2607 u118 118),(R Z7072 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3732⟩,⟨⟨Z696,(R (R (R Z5081 u84 84) u90 90) u112 112),Z696,Z696⟩,⟨(R Z1658 u128 128),Z6006,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2938 57),Z7685,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4386 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u27 27),(R Z5285 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2162,(R Z6363 u28 28),Z2162,Z2162⟩,Z3323⟩,⟨⟨(R u71 Z327 71),Z4631,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z5546,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u76 Z592 76),Z4971,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1498 u125 125),(R (R Z5789 u107 107) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2662,Z7275,Z2662,Z2662⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R Z5119 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),Z6074,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2956 121),Z7791,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R (R Z5331 u90 90) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2208,Z6438,Z2208,Z2208⟩,Z3375⟩,⟨⟨(R u1 Z404 1),(R Z4671 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1223 120),Z5575,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6814,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3614⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨(R Z1579 u27 27),(R Z5821 u112 112),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7483,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩,Z3840⟩,⟨⟨Z774,(R (R Z5165 u84 84) u112 112),Z774,Z774⟩,⟨(R u100 Z1848 100),Z6146,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3020 57),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4556 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1092,(R Z5376 u90 90),Z1092,Z1092⟩,⟨Z2310,Z6526,Z2310,Z2310⟩,Z3428⟩,⟨⟨Z473,Z4729,Z473,Z473⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5623 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩,⟨⟨Z663,Z5046,Z663,Z663⟩,⟨Z1603,Z5862,Z1603,Z1603⟩,⟨(R Z2850 u56 56),(R Z7588 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3878⟩,⟨⟨(R u1 Z827 1),(R Z5198 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1914 117),Z6218,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3118 u128 128),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4294 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5268 u107 107),Z887,Z887⟩,⟨(R u57 Z2099 57),(R Z6310 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4599 u107 107),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u7 Z1139 7),(R Z5410 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6626,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3517⟩,⟨⟨(R u76 Z580 76),Z4935,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1458,Z5766,Z1458,Z1458⟩,⟨Z2613,Z7105,Z2613,Z2613⟩,Z3738⟩,⟨⟨Z702,(R (R Z5087 u84 84) u90 90),Z702,Z702⟩,⟨(R u1 Z1672 1),Z6023,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2942 57),Z7716,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4396 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z5291,Z973,Z973⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,Z3328⟩,⟨⟨(R u7 Z335 7),Z4647,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5552 u107 107) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2409,Z6746,Z2409,Z2409⟩,Z3568⟩,⟨⟨(R u76 Z596 76),Z4977,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1536 126),(R Z5795 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2666,(R Z7322 u28 28),Z2666,Z2666⟩,Z3782⟩,⟨⟨(R u71 Z739 71),(R Z5126 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z6098,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2963 121),Z7827,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4443 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R Z5338 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2242,(R Z6454 u28 28),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5586,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6832,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3619⟩,⟨⟨Z638,(R Z5023 u107 107),Z638,Z638⟩,⟨Z1583,Z5827,Z1583,Z1583⟩,⟨(R u117 Z2764 117),Z7501,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3860⟩,⟨⟨(R Z783 u12 12),(R Z5171 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1854 100),Z6166,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u57 Z3032 57),(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4563 u112 112),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1101 u30 30),(R (R (R Z5383 u90 90) u107 107) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2320,(R Z6538 u28 28),Z2320,Z2320⟩,Z3445⟩,⟨⟨(R Z491 u90 90),(R Z4904 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1374 91),Z5630,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2564,(R Z6936 u28 28),Z2564,Z2564⟩,Z3679⟩,⟨⟨(R Z677 u30 30),(R (R Z5057 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2856 120),(R Z7593 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3882⟩,⟨⟨(R u65 Z847 65),(R Z5202 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1943 38),Z6234,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4258 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4275 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5226 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6254 u28 28),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4571,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5390 u90 90) u112 112),Z1108,Z1108⟩,⟨Z2334,(R Z6562 u28 28),Z2334,Z2334⟩,Z3454⟩,⟨⟨(R Z519 u27 27),(R (R Z4912 u84 84) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1388 91),Z5641,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2581,(R Z6997 u28 28),Z2581,Z2581⟩,Z3715⟩,⟨⟨Z685,(R Z5067 u84 84),Z685,Z685⟩,⟨Z1640,Z5974,Z1640,Z1640⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7602,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4310 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5276,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),Z6334,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z306 7),(R Z4615 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5513,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6689,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3528⟩,⟨⟨(R u76 Z585 76),(R Z4944 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1471 u30 30),(R Z5773 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2629,Z7199,Z2629,Z2629⟩,Z3758⟩,⟨⟨(R u7 Z710 7),(R (R Z5108 u84 84) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z6042,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),(R Z7750 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4414,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,Z5301,Z982,Z982⟩,⟨Z2188,(R Z6409 u28 28),Z2188,Z2188⟩,Z3352⟩,⟨⟨(R u7 Z342 7),(R Z4654 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,Z5560,Z1199,Z1199⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6782,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3593⟩,⟨⟨Z615,Z4985,Z615,Z615⟩,⟨Z1553,(R Z5802 u107 107),Z1553,Z1553⟩,⟨(R (R Z2687 u36 36) u56 56),Z7412,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z3818⟩,⟨⟨(R u71 Z748 71),(R Z5155 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,Z6118,Z1782,Z1782⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4461,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5345 u90 90) u112 112),Z1076,Z1076⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6494 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3412⟩,⟨⟨Z460,Z4691,Z460,Z460⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5612,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6854,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3644⟩,⟨⟨Z650,Z5034,Z650,Z650⟩,⟨Z1589,(R Z5841 u112 112),Z1589,Z1589⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7561,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3866⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5178 u84 84),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6186,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R u121 (R u91 Z3057 91) 121),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,Z5234,Z873,Z873⟩,⟨(R u7 Z1995 7),Z6278,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4586,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5397 u90 90) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2344 u125 125),Z6586,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R u91 Z531 91),(R Z4919 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1392 91),(R (R Z5754 u107 107) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2586,Z7032,Z2586,Z2586⟩,Z3725⟩,⟨⟨Z692,(R (R Z5075 u84 84) u90 90),Z692,Z692⟩,⟨(R Z1655 u128 128),Z5994,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7628,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4371,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R Z5280 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2157,Z6354,Z2157,Z2157⟩,Z3319⟩,⟨⟨(R u7 Z317 7),(R Z4624 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5543,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2384 126),Z6702,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨(R u76 Z589 76),(R Z4950 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1495 u125 125),Z5781,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2659,(R Z7253 u28 28),Z2659,Z2659⟩,Z3763⟩,⟨⟨(R u7 Z719 7),(R Z5114 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1729 38),(R Z6063 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2952 121),(R Z7765 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4430,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨Z2202,Z6418,Z2202,Z2202⟩,Z3359⟩,⟨⟨(R u1 Z395 1),(R Z4667 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1210,(R Z5567 u112 112),Z1210,Z1210⟩,⟨Z2455,(R Z6808 u28 28),Z2455,Z2455⟩,Z3606⟩,⟨⟨Z623,Z5013,Z623,Z623⟩,⟨Z1562,(R Z5810 u107 107),Z1562,Z1562⟩,⟨(R u120 Z2697 120),Z7442,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3833⟩,⟨⟨Z758,(R (R Z5160 u84 84) u107 107),Z758,Z758⟩,⟨(R Z1790 u36 36),Z6134,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4466,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1083,(R (R Z5373 u90 90) u107 107),Z1083,Z1083⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6510,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3424⟩,⟨⟨(R Z466 u12 12),Z4704,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5618 u107 107) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),Z6879,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨Z654,(R Z5040 u112 112),Z654,Z654⟩,⟨Z1595,(R Z5852 u112 112),Z1595,Z1595⟩,⟨Z2842,Z7579,Z2842,Z2842⟩,Z3875⟩,⟨⟨(R u1 Z821 1),(R Z5186 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,(R (R Z3093 u28 28) u64 64),Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4288 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R Z5240 u112 112),Z879,Z879⟩,⟨(R u57 Z2086 57),Z6298,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3232 u64 64)⟩,⟨⟨Z290,(R (R Z4596 u107 107) u112 112),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5403 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2348,Z6614,Z2348,Z2348⟩,Z3498⟩,⟨⟨(R u76 Z577 76),Z4929,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5760 u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2608 u118 118),Z7096,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3733⟩,⟨⟨Z699,(R (R Z5082 u84 84) u90 90),Z699,Z699⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨(R u57 Z2939 57),(R Z7695 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4387 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),Z5286,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,Z3324⟩,⟨⟨(R u71 Z328 71),Z4642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5549,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2402,Z6729,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u76 Z593 76),(R Z4972 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1499 u125 125),(R Z5790 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2663,Z7287,Z2663,Z2663⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5121 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z6086,Z1746,Z1746⟩,⟨(R u121 Z2957 121),Z7792,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4435 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),(R Z5332 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,Z3376⟩,⟨⟨(R u65 Z415 65),Z4674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5576,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2477 u64 64),Z6815,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3615⟩,⟨⟨Z631,Z5020,Z631,Z631⟩,⟨(R u91 Z1580 91),(R Z5822 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7484,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩,Z3854⟩,⟨⟨Z778,(R Z5166 u84 84),Z778,Z778⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6154,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u57 Z3021 57),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4559,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1095,(R Z5380 u90 90),Z1095,Z1095⟩,⟨Z2316,Z6527,Z2316,Z2316⟩,Z3430⟩,⟨⟨(R u76 Z479 76),Z4730,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1369 91),(R Z5624 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,Z3674⟩,⟨⟨Z674,Z5049,Z674,Z674⟩,⟨Z1606,Z5868,Z1606,Z1606⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7589 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3879⟩,⟨⟨(R u65 Z840 65),(R (R Z5199 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6222,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z3119 u128 128),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4295 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5269,Z897,Z897⟩,⟨(R u121 Z2115 121),Z6314,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3256⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4602 u107 107),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u7 Z1141 7),(R Z5411 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2358 62),Z6638,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3519⟩,⟨⟨(R u76 Z581 76),(R Z4938 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1459,Z5767,Z1459,Z1459⟩,⟨Z2616,Z7126,Z2616,Z2616⟩,Z3739⟩,⟨⟨Z703,(R Z5102 u84 84),Z703,Z703⟩,⟨(R u65 Z1689 65),Z6026,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2943 57),Z7727,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4097⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4398,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z5292 u112 112),Z974,Z974⟩,⟨Z2183,Z6386,Z2183,Z2183⟩,Z3333⟩,⟨⟨(R u7 Z336 7),Z4648,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5553 u107 107),Z1182,Z1182⟩,⟨Z2411,Z6751,Z2411,Z2411⟩,Z3569⟩,⟨⟨(R u76 Z597 76),Z4978,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),(R (R Z5796 u107 107) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2668,Z7328,Z2668,Z2668⟩,Z3783⟩,⟨⟨(R u71 Z740 71),(R (R Z5148 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z6102,Z1758,Z1758⟩,(R (R u121 Z2964 121) u125 125),(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z87,Z4446,Z87,Z87⟩,⟨(R u117 Z1058 117),(R Z5339 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,Z3385⟩,⟨⟨Z436,Z4687,Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5608 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2507,Z6836,Z2507,Z2507⟩,Z3620⟩,⟨⟨Z641,(R Z5024 u107 107),Z641,Z641⟩,⟨(R u91 Z1584 91),Z5830,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7503,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3861⟩,⟨⟨(R u76 Z785 76),(R (R Z5172 u84 84) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6170,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z3045 121),(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4564 u112 112),Z194,Z194⟩,⟨(R Z1102 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2321,(R Z6542 u28 28),Z2321,Z2321⟩,Z3446⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4905 u84 84) u90 90),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1375 91),(R Z5632 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2570,Z6960,Z2570,Z2570⟩,Z3707⟩,⟨⟨(R Z678 u30 30),(R Z5060 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5958,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u120 Z2858 120),(R Z7594 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R Z5203 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6238,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4278 u90 90) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5227,Z859,Z859⟩,⟨(R u7 Z1990 7),Z6258,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4582,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R Z5391 u90 90),Z1113,Z1113⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,Z3455⟩,⟨⟨(R u76 Z520 76),(R (R Z4914 u84 84) u112 112),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u91 Z1389 91),Z5642,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2582,(R Z6999 u28 28),Z2582,Z2582⟩,Z3716⟩,⟨⟨Z689,(R Z5071 u84 84),Z689,Z689⟩,⟨Z1646,Z5978,Z1646,Z1646⟩,⟨(R u120 Z2911 120),Z7603,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4311 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5277 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z308 7),(R Z4616 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5515,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2367 62),Z6690,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3530⟩,⟨⟨(R u76 Z586 76),(R (R Z4945 u90 90) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1472 u30 30),Z5774,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2632,(R Z7217 u28 28),Z2632,Z2632⟩,Z3759⟩,⟨⟨(R u7 Z713 7),(R Z5109 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6043,Z1712,Z1712⟩,⟨(R u57 Z2948 57),(R Z7751 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4415,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,Z5302,Z983,Z983⟩,⟨Z2194,(R Z6410 u28 28),Z2194,Z2194⟩,Z3353⟩,⟨⟨Z387,(R Z4655 u112 112),Z387,Z387⟩,⟨(R Z1205 u56 56),Z5564,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6791,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3594⟩,⟨⟨Z618,Z4989,Z618,Z618⟩,⟨Z1555,(R Z5805 u107 107),Z1555,Z1555⟩,⟨(R (R Z2692 u36 36) u56 56),(R Z7413 u28 28),(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5156 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u36 36),Z6122,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4462,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5346 u90 90),Z1077,Z1077⟩,⟨(R (R Z2266 u12 12) u36 36),Z6498,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3413⟩,⟨⟨(R Z461 u12 12),Z4692,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5615,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩,⟨⟨Z651,Z5035,Z651,Z651⟩,⟨(R u91 Z1590 91),(R Z5842 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2790 62),Z7562,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩,⟨⟨Z811,(R Z5181 u84 84),Z811,Z811⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6190,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u121 (R u91 Z3059 91) 121),Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4285 u90 90) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z5237,Z875,Z875⟩,⟨(R u7 Z1996 7),Z6282,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z247,Z4587,Z247,Z247⟩,⟨(R Z1126 u118 118),(R (R Z5398 u90 90) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2345 u125 125),Z6590,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3471⟩,⟨⟨(R u76 Z573 76),(R Z4920 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1393 91),(R Z5755 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2596,Z7050,Z2596,Z2596⟩,Z3727⟩,⟨⟨Z693,(R (R Z5078 u84 84) u90 90),Z693,Z693⟩,⟨(R Z1656 u128 128),Z5998,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2936 57),Z7630,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5283 u107 107),Z940,Z940⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,Z3321⟩,⟨⟨(R u71 Z324 71),Z4627,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5544 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2393 126),Z6710,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩,⟨⟨(R u76 Z590 76),(R Z4951 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1496 u125 125),Z5782,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2660,(R Z7254 u28 28),Z2660,Z2660⟩,Z3764⟩,⟨⟨(R u7 Z720 7),(R Z5117 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u36 36),Z6066,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2953 121),Z7772,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4431,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R Z5327 u90 90),Z1028,Z1028⟩,⟨Z2204,Z6422,Z2204,Z2204⟩,Z3372⟩,⟨⟨(R u1 Z398 1),(R Z4668 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),(R Z5570 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2458,Z6809,Z2458,Z2458⟩,Z3610⟩,⟨⟨Z626,(R Z5014 u112 112),Z626,Z626⟩,⟨Z1563,(R Z5816 u107 107),Z1563,Z1563⟩,⟨(R u120 (R u100 Z2698 100) 120),Z7457,(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩,Z3835⟩,⟨⟨Z762,(R (R Z5163 u84 84) u107 107),Z762,Z762⟩,⟨(R (R Z1817 u103 103) u107 107),Z6138,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3018,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4467,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5374 u90 90),Z1088,Z1088⟩,⟨Z2295,Z6518,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u76 Z467 76),Z4706,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5619 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),Z6881,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨Z656,(R Z5041 u112 112),Z656,Z656⟩,⟨(R u91 Z1597 91),Z5855,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2843,Z7581,Z2843,Z2843⟩,Z3876⟩,⟨⟨(R u1 Z823 1),(R Z5192 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1873 38),Z6206,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R Z3094 u28 28) u64 64),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4290 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5241,Z882,Z882⟩,⟨(R u57 Z2089 57),Z6302,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z294 u72 72),(R Z4597 u107 107),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1135 7),(R Z5406 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2351 62),Z6618,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3503⟩,⟨⟨(R u76 Z578 76),(R Z4930 u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R Z5761 u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2611 u118 118),(R Z7097 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3735⟩,⟨⟨Z700,(R (R Z5083 u84 84) u90 90),Z700,Z700⟩,⟨(R u1 Z1663 1),Z6018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),Z7701,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4081⟩⟩,⟨⟨⟨Z35,Z4391,Z35,Z35⟩,⟨(R Z966 u84 84),Z5287,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2175,Z6370,Z2175,Z2175⟩,Z3326⟩,⟨⟨(R u71 Z330 71),Z4643,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5550,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2404,Z6735,Z2404,Z2404⟩,Z3564⟩,⟨⟨(R u76 Z594 76),Z4973,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1530 126),(R Z5791 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2664,Z7288,Z2664,Z2664⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R Z5122 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z6087,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2961 121),Z7812,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4436 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R (R Z5333 u90 90) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2212,Z6443,Z2212,Z2212⟩,Z3378⟩,⟨⟨(R u65 Z418 65),Z4675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5579,Z1235,Z1235⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6829 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3616⟩,⟨⟨Z632,(R Z5021 u107 107),Z632,Z632⟩,⟨Z1581,Z5823,Z1581,Z1581⟩,⟨(R u117 Z2757 117),(R Z7491 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3858⟩,⟨⟨(R Z779 u12 12),(R Z5167 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6158,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u57 Z3029 57),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4561 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1097 u30 30),(R Z5381 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2318,Z6530,Z2318,Z2318⟩,Z3441⟩,⟨⟨(R u76 Z481 76),Z4731,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1372 91),(R Z5625 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2561,(R Z6922 u28 28),Z2561,Z2561⟩,Z3675⟩,⟨⟨(R Z675 u30 30),Z5050,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1614,Z5883,Z1614,Z1614⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7590 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3880⟩,⟨⟨(R u65 Z843 65),(R Z5200 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1930 38),Z6226,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R Z3120 u128 128),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4306 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R Z5270 u112 112),Z909,Z909⟩,⟨(R u121 Z2117 121),Z6318,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3257⟩,⟨⟨(R u7 Z302 7),(R Z4603 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5417 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2360 62),Z6642,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3521⟩,⟨⟨(R u76 Z582 76),(R Z4939 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1461,(R Z5768 u112 112),Z1461,Z1461⟩,⟨Z2619,Z7155,Z2619,Z2619⟩,Z3741⟩,⟨⟨Z704,(R Z5105 u84 84),Z704,Z704⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2944 57),Z7728,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4399,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5296 u112 112),Z976,Z976⟩,⟨Z2185,Z6390,Z2185,Z2185⟩,Z3337⟩,⟨⟨(R u7 Z337 7),(R Z4649 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,(R Z5554 u107 107),Z1187,Z1187⟩,⟨Z2413,Z6757,Z2413,Z2413⟩,Z3570⟩,⟨⟨(R u76 Z598 76),Z4981,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),(R (R Z5797 u107 107) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2670,Z7349,Z2670,Z2670⟩,Z3789⟩,⟨⟨(R u71 Z742 71),(R (R Z5150 u84 84) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u102 102),Z6106,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2965,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z88,Z4447,Z88,Z88⟩,⟨(R u117 Z1064 117),(R Z5342 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2245,Z6466,Z2245,Z2245⟩,Z3386⟩,⟨⟨Z440,Z4688,Z440,Z440⟩,⟨(R u57 Z1253 57),Z5609,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2509 57),(R Z6844 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨Z644,(R Z5027 u107 107),Z644,Z644⟩,⟨(R u91 Z1585 91),Z5831,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7512 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3862⟩,⟨⟨Z787,(R (R Z5173 u84 84) u112 112),Z787,Z787⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6174,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u121 Z3046 121),Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4566,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5385 u90 90) u107 107),Z1103,Z1103⟩,⟨Z2323,(R Z6554 u28 28),Z2323,Z2323⟩,Z3447⟩,⟨⟨(R Z515 u12 12),(R Z4907 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1377 91),(R Z5636 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2572,(R Z6961 u28 28),Z2572,Z2572⟩,Z3708⟩,⟨⟨Z680,(R Z5063 u84 84),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5962,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2860 120),(R Z7595 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3885⟩,⟨⟨(R u65 Z851 65),(R Z5206 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6242,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4262 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4279 u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5229,Z864,Z864⟩,⟨(R u7 Z1992 7),Z6262,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4583,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5395 u90 90),Z1114,Z1114⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,Z3456⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4915 u84 84),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1390 91),Z5645,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2584,Z7025,Z2584,Z2584⟩,Z3719⟩,⟨⟨Z690,(R Z5072 u84 84),Z690,Z690⟩,⟨Z1649,Z5982,Z1649,Z1649⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7616,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4312 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z5278 u107 107) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2149,Z6342,Z2149,Z2149⟩,Z3317⟩,⟨⟨(R u7 Z314 7),(R Z4618 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5519,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6694,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3531⟩,⟨⟨(R u76 Z587 76),(R Z4946 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1475,Z5777,Z1475,Z1475⟩,⟨Z2637,Z7224,Z2637,Z2637⟩,Z3760⟩,⟨⟨(R u7 Z714 7),(R Z5110 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1717 38),Z6046,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u121 Z2949 121),(R Z7753 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4418,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z5305,Z986,Z986⟩,⟨Z2196,(R Z6411 u28 28),Z2196,Z2196⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z4665 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),Z5565,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6796 u28 28),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3595⟩,⟨⟨Z620,Z4990,Z620,Z620⟩,⟨Z1556,(R Z5806 u107 107),Z1556,Z1556⟩,⟨(R u120 Z2693 120),Z7420,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3824⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),Z6126,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4463,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5350 u90 90),Z1079,Z1079⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6502,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3415⟩,⟨⟨(R Z462 u12 12),Z4702,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5616,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2542 121),Z6867,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩,⟨⟨Z652,(R Z5036 u112 112),Z652,Z652⟩,⟨(R u91 Z1591 91),(R Z5845 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7568 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3873⟩,⟨⟨(R u1 Z814 1),(R Z5182 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6194 u28 28),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3071,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4286 u90 90) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z5238 u107 107),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6286,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211⟩,⟨⟨(R u38 Z267 38),(R Z4590 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1127 u118 118),(R (R Z5401 u90 90) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2346 u125 125),Z6594,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3472⟩,⟨⟨(R u76 Z574 76),Z4923,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5756 u107 107),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2602,(R Z7058 u28 28),Z2602,Z2602⟩,Z3729⟩,⟨⟨Z695,(R (R Z5080 u84 84) u90 90),Z695,Z695⟩,⟨(R Z1657 u128 128),Z6002,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2937 57),Z7683,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4383,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R Z5284 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2161,(R Z6362 u28 28),Z2161,Z2161⟩,Z3322⟩,⟨⟨(R u71 Z325 71),Z4628,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5545,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6718,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3547⟩,⟨⟨(R u76 Z591 76),Z4969,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1497 u125 125),Z5788,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2661,Z7261,Z2661,Z2661⟩,Z3774⟩,⟨⟨(R u7 Z722 7),(R (R Z5118 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),Z6070,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2955 121),Z7778,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5330 u90 90),Z1044,Z1044⟩,⟨Z2207,Z6434,Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u1 Z402 1),(R Z4670 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1217 120),(R Z5571 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2461,Z6811,Z2461,Z2461⟩,Z3613⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨(R Z1574 u27 27),(R Z5817 u112 112),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u120 Z2703 120),Z7471,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3837⟩,⟨⟨Z773,(R (R Z5164 u84 84) u107 107),Z773,Z773⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6142,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u57 Z3019 57),(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4554 u107 107),Z141,Z141⟩,⟨Z1089,(R (R Z5375 u90 90) u112 112),Z1089,Z1089⟩,⟨Z2299,Z6522,Z2299,Z2299⟩,Z3427⟩,⟨⟨(R u76 Z470 76),Z4707,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1312 u28 28),(R Z5620 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6882,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3670⟩,⟨⟨Z657,Z5045,Z657,Z657⟩,⟨(R u91 Z1598 91),Z5856,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7585,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3877⟩,⟨⟨(R u1 Z825 1),(R Z5195 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1897 u53 53),Z6210,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z3097 u28 28) u64 64),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4291 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,Z5245,Z885,Z885⟩,⟨(R u57 Z2095 57),Z6306,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4598 u107 107),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u7 Z1137 7),(R Z5407 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2354 62),Z6622,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3505⟩,⟨⟨(R u76 Z579 76),Z4931,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,Z5762,Z1447,Z1447⟩,⟨(R Z2612 u118 118),Z7104,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3737⟩,⟨⟨Z701,(R (R Z5086 u84 84) u90 90),Z701,Z701⟩,⟨(R u1 Z1666 1),Z6022,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),Z7703,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4394 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5290,Z971,Z971⟩,⟨Z2177,Z6374,Z2177,Z2177⟩,Z3327⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4646,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u71 Z1174 71),(R Z5551 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2407,Z6737,Z2407,Z2407⟩,Z3566⟩,⟨⟨(R u76 Z595 76),Z4974,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1535 126),(R Z5794 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2665,(R Z7297 u28 28),Z2665,Z2665⟩,Z3780⟩,⟨⟨(R u71 Z736 71),(R Z5125 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z6094,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2962 121),Z7814,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4439,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R Z5334 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2215,Z6446,Z2215,Z2215⟩,Z3382⟩,⟨⟨(R u65 Z422 65),Z4676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5580,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6830,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3618⟩,⟨⟨Z635,(R (R Z5022 u107 107) u112 112),Z635,Z635⟩,⟨Z1582,Z5826,Z1582,Z1582⟩,⟨(R u117 Z2761 117),Z7497,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3859⟩,⟨⟨(R Z780 u12 12),(R Z5170 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6162,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u57 Z3030 57),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4562 u112 112),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1098 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2319,(R Z6534 u28 28),Z2319,Z2319⟩,Z3443⟩,⟨⟨Z484,Z4732,Z484,Z484⟩,⟨(R u91 Z1373 91),Z5626,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2563,Z6930,Z2563,Z2563⟩,Z3677⟩,⟨⟨(R Z676 u30 30),Z5056,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5891,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7591 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R (R Z5201 u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1931 38),Z6230,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3123 u128 128),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4307 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5271,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6322,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z4604 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5511,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6646,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3522⟩,⟨⟨(R u76 Z583 76),(R Z4942 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1469 u30 30),(R Z5769 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2620,Z7167,Z2620,Z2620⟩,Z3754⟩,⟨⟨Z705,(R (R Z5106 u84 84) u107 107),Z705,Z705⟩,⟨(R u65 Z1698 65),Z6034,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2945 57),Z7730,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4402,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R Z5297 u112 112),Z977,Z977⟩,⟨Z2186,Z6394,Z2186,Z2186⟩,Z3341⟩,⟨⟨(R u7 Z339 7),(R Z4650 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R Z5557 u107 107),Z1193,Z1193⟩,⟨Z2423,Z6761,Z2423,Z2423⟩,Z3589⟩,⟨⟨Z599,(R Z4982 u107 107),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R Z5800 u107 107) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2675,Z7392,Z2675,Z2675⟩,Z3799⟩,⟨⟨(R u71 Z745 71),(R Z5151 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4450,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5343 u90 90) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2248,Z6478,Z2248,Z2248⟩,Z3388⟩,⟨⟨Z450,Z4689,Z450,Z450⟩,⟨(R u57 Z1254 57),(R Z5610 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2530 u53 53),(R Z6846 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3633⟩,⟨⟨Z646,(R Z5029 u112 112),Z646,Z646⟩,⟨(R u91 Z1586 91),Z5837,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7513,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3863⟩,⟨⟨(R u76 Z790 76),(R (R Z5176 u84 84) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6178,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u121 (R u91 Z3048 91) 121),Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4567,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5388 u90 90) u107 107),Z1105,Z1105⟩,⟨Z2330,(R Z6555 u28 28),Z2330,Z2330⟩,Z3451⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4908 u84 84),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 Z1378 91),(R Z5637 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2573,Z6969,Z2573,Z2573⟩,Z3710⟩,⟨⟨Z683,(R Z5065 u84 84),Z683,Z683⟩,⟨Z1633,Z5966,Z1633,Z1633⟩,⟨(R u117 Z2862 117),(R Z7596 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3886⟩,⟨⟨(R u65 Z853 65),(R Z5207 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6246,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u62 Z3181 62),(R Z4263 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29085 ok29085)
