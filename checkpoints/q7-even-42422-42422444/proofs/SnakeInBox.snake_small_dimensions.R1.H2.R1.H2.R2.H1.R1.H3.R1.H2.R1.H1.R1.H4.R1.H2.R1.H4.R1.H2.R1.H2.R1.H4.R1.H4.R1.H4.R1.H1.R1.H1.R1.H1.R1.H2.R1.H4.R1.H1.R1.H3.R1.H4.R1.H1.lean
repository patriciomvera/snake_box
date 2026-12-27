import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s34826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1026943867054456843) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 9150539929242110165056) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678058756990325784612) (lf 7453205258689818394636) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 1008918473160097816) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 8265123246295321624660) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 882787997316579350) (lf 17114718439) (lf 17114718439))) (node (node (lf 792721505079361672) (lf 105557411659787) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 136352328261814) (lf 1035944469373550644) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716375) (lf 1103492969715548186) (lf 16577716375) (lf 16577716375)) (node (lf 141303956054201) (lf 891809490222497840) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403094669) (lf 1116998268757737483) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 9371972910223507357750) (lf 4765294659) (lf 4765294659)) (node (lf 1810637) (lf 747672311913824264) (lf 1810637) (lf 1810637)) (lf 3293453))) (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1144040757645852683) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 9372062987713613070400) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214755541699262988326) (lf 8781559983183671934988) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450129) (lf 1035951066443415576) (lf 1450129) (lf 1450129)) (node (lf 12396644407632368042000) (lf 9150593986731289870426) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007699) (lf 747685504442744864) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 139646432870411) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1144040757645852724) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 134703328395332) (lf 53332287234073) (lf 53332287234073)) (node (lf 17181868252) (lf 12348883024) (lf 17181868252) (lf 17181868252))) (node (node (lf 6375612447) (lf 1026930675532202056) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 8412616119798322495546) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 8191210127429340741640) (lf 14967070927) (lf 14967070927)) (lf 3293463))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 1342097980609806346) (lf 900819985864507416) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698520779) (lf 8486484168583169130568) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755017) (lf 738671709728833556) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 9328558104) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 918836583665713204) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 46734814781461) (lf 9372063007504822370404) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019663920054450) (lf 6494001601647080685604) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282224791) (lf 1144014369970962486) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 8486367065097252634678) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232909905947) (lf 7969660047360073564168) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708313116862) (lf 8191327255104513048646) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966841503) (lf 1026932871938015243) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8486484160886587736122) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600452128) (lf 999873891047030792) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 11812552844) (lf 954868679756480536) (lf 11812552844) (lf 11812552844)) (node (lf 121509793849541) (lf 8486457149184428113996) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857051963562) (lf 909808493958610964) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1140957193) (lf 123154362794008) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 981894675969933364) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 134699302060040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 101166210482214) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404224882845061103626) (lf 1144016568994218042) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028256) (lf 9371864823832450269238) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810525) (lf 828750301493461000) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 1335331) (lf 1144030862645379156) (lf 1335331) (lf 1335331)) (node (lf 13490512067) (lf 8265042170506912530496) (lf 13490512067) (lf 13490512067)) (node (lf 1876195) (lf 666609717644263436) (lf 1876195) (lf 1876195)) (lf 3522869)))) (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 1117015860944044043) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 8486484164185122619456) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155788370116) (lf 7453250294686092181516) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1144026463994478616) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 82470352060438) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570207763) (lf 116553870114827) (lf 5570207763) (lf 5570207763)) (node (lf 34638576050203) (lf 1026940568519524404) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621060246) (lf 134700912672800) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1121531563521802424) (lf 972881985465417790) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832378005) (lf 918844284206678088) (lf 14832378005) (lf 14832378005)) (node (lf 13356277955) (lf 7379562422871689527354) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701903) (lf 7305703361494888349704) (lf 69825498701903) (lf 69825498701903)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 7046750245) (lf 102258474123288) (lf 7046750245) (lf 7046750245)) (node (lf 972888033719779464) (lf 8412634141893413404744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941383) (lf 828744804740546580) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 13758505101) (lf 3539325) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 1117018059967332376) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 9371972930014716657754) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 882806692772347936) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 900819990092513334) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956087) (lf 7822257256844736544822) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 134703462809670) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529086) (lf 130854232637544) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 7822338323837052616762) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587295) (lf 7969876220142187741192) (lf 17114587295) (lf 17114587295)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 1116992771199516696) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 8486511190180933402696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032805) (lf 7305658332095684329492) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695889) (lf 102263909990424) (lf 1695889) (lf 1695889)) (node (lf 11437260579116744491030) (lf 1026922976333217844) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 1103464381204840456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 828759099465662500) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 918836587893719098) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866543) (lf 8043681236124437119030) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825608357357895706) (lf 828744803935240200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067233) (lf 1071975465952804952) (lf 17249067233) (lf 17249067233))) (node (node (lf 53330676293649) (lf 1144026464867303500) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 8486511182484352008250) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025179297) (lf 6051198665889813790732) (lf 123710025179297) (lf 123710025179297)) (lf 3162411))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1035933474257109016) (lf 3288719403) (lf 3288719403)) (node (lf 120960038027404) (lf 8412697194487219961932) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826438291503) (lf 7305631311597431685142) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731785) (lf 126452897726488) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 1117002666804314164) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564352199) (lf 1103472078054785036) (lf 14564352199) (lf 14564352199)) (node (lf 17114783975) (lf 1071957877524906022) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 918839886428602432) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389089) (lf 9150539923744552026166) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321749) (lf 8191075019440519381000) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 6644097059) (lf 1026940568519524363) (lf 6644097059) (lf 6644097059)) (node (lf 13893165251) (lf 9371846814931498893376) (lf 13893165251) (lf 13893165251)) (node (lf 15504007363) (lf 5903651734897633214476) (lf 15504007363) (lf 15504007363)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 3691372583) (lf 1035953267949748324) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 8486511185782886891584) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 972878683977744396) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 1035944469373550616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 8486529211176512684116) (lf 53331750412365) (lf 53331750412365)) (node (lf 1949872) (lf 7969876230037792391194) (lf 1949872) (lf 1949872))) (node (node (lf 12013707411) (lf 123154631229492) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 1026943867054456884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777753) (lf 134701315129382) (lf 1777753) (lf 1777753)) (node (lf 1007725) (lf 107764488405060) (lf 1007725) (lf 1007725))) (node (node (lf 120957017735316) (lf 954873077803057163) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624729795) (lf 8265006138411358617658) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357382577569822) (lf 882806691161735176) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 116553870114840) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 8043735289215570313288) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 6125039689778361270292) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (node (lf 12282388643) (lf 1144050653250650136) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 101165808025632) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 954863182198259723) (lf 1237015) (lf 1237015)) (node (lf 69823216672815) (lf 8486340043499488362550) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711950553) (lf 7305541231908302716936) (lf 16711950553) (lf 16711950553)) (node (lf 141304358953183) (lf 7969885260326791331908) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805829783) (lf 1144024265844047944) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 9371864826031473524794) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051105) (lf 7969885227341442498568) (lf 53332690051105) (lf 53332690051105)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 981886979388424216) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 9150611991234194735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040878283) (lf 101165002719252) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302663) (lf 109955994812427) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 954868679756480564) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530437) (lf 1103475376321282056) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 1008908580441292858) (lf 18143619751945) (lf 18143619751945)) (node (lf 9371810785588751548590) (lf 9150485880549023481910) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 122610245066955) (lf 8191029983444245594120) (lf 122610245066955) (lf 122610245066955)) (lf 17249018049)) (node (node (lf 87046201075363972919787536) (lf 1026937272333533268) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172895966150788) (lf 9150611983537613340730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764448) (lf 828743704692031500) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309867))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 981894675969933336) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 2089199) (lf 8191102048734865047574) (lf 2089199) (lf 2089199))) (node (node (lf 5436088337) (lf 136347495104523) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 1008918473160097844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967054487) (lf 1103489670241091596) (lf 14967054487) (lf 14967054487)) (node (lf 16577781943) (lf 891803992664358950) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 981890281211904064) (lf 14698111123) (lf 14698111123)) (node (lf 141300197695649) (lf 9150566945342316298294) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853205) (lf 828752500516749320) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 12013838499) (lf 1117012562409111563) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 8412634137495366893632) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7010456379322219577356) (lf 1876069) (lf 1876069)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1117019160485757030) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9150611986836148224064) (lf 57730333745161) (lf 57730333745161)) (node (lf 56631493189671) (lf 7453376395475658784780) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 1450159) (lf 1026940568519524376) (lf 1450159) (lf 1450159)) (node (lf 101553310987325458780586000) (lf 9371981933915436531796) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 738678306798600224) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 136348502523956) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 1035953265466703924) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426865737) (lf 134704671424600) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711434936395595868) (lf 1071965575314260038) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302559) (lf 1008916274136809479) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7527172404258653405242) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 101164197412872) (lf 17114603743) (lf 17114603743)) (lf 3162391))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122666856742920) (lf 126450682724376) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 120410416455883) (lf 9150539933640156676168) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 7305631310497920057364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 126452897726475) (lf 385055) (lf 385055)) (node (lf 837769598262853778) (lf 1008906378532012084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 9371981940512506298464) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 891800692518862880) (lf 2023603) (lf 2023603))) (node (node (lf 10256632912558071889926) (lf 1035927978913873974) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691405487) (lf 7822284278442500816950) (lf 106115691405487) (lf 106115691405487)) (node (lf 136903762026697) (lf 6124985639985762959368) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203773386943) (lf 107759119499332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 1008918473160097799) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 9150539925943575281722) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332555800609) (lf 909801898499457032) (lf 53332555800609) (lf 53332555800609)) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 11476967565) (lf 1116994970222805016) (lf 11476967565) (lf 11476967565)) (node (lf 44535388872717) (lf 9372062992111659581512) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973761226) (lf 891794095449096212) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695903) (lf 116557292929048) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1035933474257109044) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 1103489669972656136) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421454868) (lf 1116994970222804999) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9371806279240076607646) (lf 8265060179407863906358) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 999920078253867210) (lf 693629116385280008) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162371)) (node (node (lf 15100813457) (lf 1035944469373550603) (lf 15100813457) (lf 15100813457)) (node (lf 12027628456416746422278) (lf 9372062984415078187066) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1153045214430691488) (lf 7453151215494289850380) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3391797))) (node (node (node (lf 4899151881) (lf 3309929) (lf 4899151881) (lf 4899151881)) (node (lf 7449468967) (lf 1117002666804314136) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 9150611993433217990732) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 891813891356016662) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 100059182432267) (lf 11879456909) (lf 11879456909)) (node (lf 12886417590) (lf 1144026463994478644) (lf 12886417590) (lf 12886417590)) (node (lf 14967005383) (lf 134699570495500) (lf 14967005383) (lf 14967005383)) (node (lf 1693419988264583272) (lf 855785096081817648) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618172539877081226) (lf 1026926274868150283) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231119008) (lf 9150593966940080570422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305037) (lf 828753600028393480) (lf 15101305037) (lf 15101305037)) (lf 3178765)) (node (node (lf 15235080355) (lf 1144034160575987723) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 8043735284817523802176) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139018789) (lf 693631313797922828) (lf 57731139018789) (lf 57731139018789)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 1035951068658057312) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 9371900858127027437632) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076771388835266596) (lf 7969714092754625363980) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 900799099506311300) (lf 3359091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 1026932871938015256) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 8412697198885266473044) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 891795194960723990) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 109960223064116) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 1117009263874179124) (lf 16644571321) (lf 16644571321)) (node (lf 16577519767) (lf 1103472079396962336) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315284696) (lf 882809992917844030) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14832328853) (lf 1144019867529101376) (lf 14832328853) (lf 14832328853)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (lf 3326221))) (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1144050653854679160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 7822338331533634011208) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526599) (lf 76972793921548) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1207006482650996746) (lf 3441021) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12953460881) (lf 1117015860944044056) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 747685506053357600) (lf 1007667) (lf 1007667))) (node (node (lf 29138736029701) (lf 837769595309211702) (lf 29138736029701) (lf 29138736029701)) (node (lf 35738356244535) (lf 1144050653250650164) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769369) (lf 1103500669115629636) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 999917876880851032) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1035937874518523976) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 8486403096093294919738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 855758702970912776) (lf 17114587355) (lf 17114587355)) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 1342104577880973322) (lf 954863182198259736) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13893198019) (lf 9150566955237920948296) (lf 13893198019) (lf 13893198019)) (node (lf 8121032807) (lf 6494001592850987663380) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187975) (lf 100064618266648) (lf 1187975) (lf 1187975)) (node (lf 1387172460461588500) (lf 954865381221548084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 51133264076821) (lf 9372063008604333998182) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 828753601907441700) (lf 2007157) (lf 2007157))) (node (node (lf 819742003734659206) (lf 864793387331960843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309487) (lf 9150449851752004452406) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909840411) (lf 8191020976244990836744) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148553160883421374) (lf 972886378143219782) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104918) (lf 1035940071326973963) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 9150566947541339553850) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738332016672) (lf 5534689831825006821388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 11409850508) (lf 981890277923356696) (lf 11409850508) (lf 11409850508)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 81370840432660) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 123151744958475) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 1008916274136809524) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 1103463281961631756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 972878685722574886) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404368998033136959498) (lf 1144016568389681163) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047604256) (lf 8265096208204882935862) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321755) (lf 7305631303900850290696) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 2885984291) (lf 1144030862041055243) (lf 2885984291) (lf 2885984291)) (node (lf 13893181639) (lf 8412616123096857378880) (lf 13893181639) (lf 13893181639)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 1144037459715145824) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 134155788370084) (lf 765688907835981836) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 981901273039798296) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 17248936113) (lf 999881587628425238) (lf 17248936113) (lf 17248936113))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 1035947767908483124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1108004269683425430) (lf 134702523777060) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1040507) (lf 104465953521726) (lf 1040507) (lf 1040507))) (node (node (lf 14832377997) (lf 918844284475113544) (lf 14832377997) (lf 14832377997)) (node (lf 13624713411) (lf 7527136375461634375738) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701855) (lf 792708306576998408) (lf 69825498701855) (lf 69825498701855)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 3288653833) (lf 105557411659800) (lf 3288653833) (lf 3288653833)) (node (lf 110514207752328) (lf 8486421118188385828936) (lf 110514207752328) (lf 110514207752328)) (node (lf 135805726941351) (lf 7305586274501646270484) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 13758505101) (lf 3359103) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 1144039658134208536) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 9150621008329054142554) (lf 1745107) (lf 1745107)) (node (lf 111830139851395718072385586) (lf 891813892027105312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408787) (lf 918834384642424839) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956079) (lf 8043618185729653817398) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564368585) (lf 16442523728) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 891817186803892286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596055) (lf 1117002666804314123) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 8043699252721969889338) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918371161129118) (lf 882780300735184904) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 900822184887795736) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 8191102047635353419796) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302667) (lf 105557411430407) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 1116994970222805044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974708232082422267924) (lf 1103466580228128776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958517) (lf 792723701350400036) (lf 958517) (lf 958517))) (node (node (lf 18143619768329) (lf 954865381221548043) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551866527) (lf 8265042165009354391606) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584816600607743361050) (lf 7305586267904576503816) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17249067201)) (node (node (lf 10625612834976808763408) (lf 981901273039798283) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 9150593969139103825978) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890961569) (lf 6124985642184786214924) (lf 123709890961569) (lf 123709890961569)) (lf 3195179))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 1116998268757737496) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 8486484170782192386124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648378493358686254) (lf 7969714098252183502870) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473609) (lf 126450682494987) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1144024264971190324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564352151) (lf 1103473177566429196) (lf 14564352151) (lf 14564352151)) (node (lf 2089207) (lf 7305793449980110340134) (lf 2089207) (lf 2089207))) (node (node (lf 12550660251) (lf 954868679756480523) (lf 12550660251) (lf 12550660251)) (node (lf 106115691323553) (lf 9371900852629469298742) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321741) (lf 720650714149552136) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 87650737709102135901454371) (lf 1026940571136852058) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503777987) (lf 7822338327135587500096) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 6912663591) (lf 1117018059967332363) (lf 6912663591) (lf 6912663591)) (node (lf 57730333810761) (lf 9150593972437638709312) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 101164465848332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1117009263874179096) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 9150611997831264501844) (lf 53331750412361) (lf 53331750412361)) (node (lf 17181819056) (lf 891797395594592282) (lf 17181819056) (lf 17181819056))) (node (node (lf 14161191059) (lf 125351036878859) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 1035951066443415604) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 134702926594110) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007709) (lf 108863999836230) (lf 1007709) (lf 1007709))) (node (node (lf 120957017735308) (lf 954873081494143048) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161633475) (lf 8412580091001303466042) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 891813890416492552) (lf 15101321435) (lf 15101321435)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 7046832165) (lf 119852807651352) (lf 7046832165) (lf 7046832165)) (node (lf 99739700883462732043010058) (lf 8265096218100487585864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 6493974571253223391252) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1679501) (lf 3506559) (lf 1679501) (lf 1679501)) (node (lf 12282388627) (lf 900819985864507444) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 9150612004428334268512) (lf 1794259) (lf 1794259)) (node (lf 2007219) (lf 7305793446681575456800) (lf 2007219) (lf 2007219))) (node (node (lf 30238247673875) (lf 981884780365135883) (lf 30238247673875) (lf 30238247673875)) (node (lf 96114251527134608588390430) (lf 9150422830154240180278) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16711885001) (lf 630578721601978376) (lf 16711885001) (lf 16711885001)) (node (lf 141304358887647) (lf 8191246189211708604484) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819112095) (lf 954875276826345483) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 8043735281518988918842) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 8191246156226359771144) (lf 53332690018385) (lf 53332690018385)) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3162463) (lf 10000343173) (lf 10000343173)) (node (lf 12550758563) (lf 1008908577555300376) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 9371972920119112007752) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878251) (lf 7305766418486741418004) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433735) (lf 109960491499544) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 981890277923356724) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530389) (lf 1103478674856214536) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233365) (lf 1026922976333217803) (lf 48930482233365) (lf 48930482233365)) (node (lf 9371810785588751548574) (lf 9371846809433940754486) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 122610245066907) (lf 675614717875765256) (lf 122610245066907) (lf 122610245066907)) (lf 2105569)) (node (node (lf 12953329823) (lf 1026937269984591883) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172896167501956) (lf 9371972912422530613306) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9445746397716005191840) (lf 7010429357724455305228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326251))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1008916274136809496) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 1958095) (lf 747680008495218710) (lf 1958095) (lf 1958095))) (node (node (lf 5436219409) (lf 136348770959384) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1026932871938015284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667271) (lf 1103492968776024076) (lf 16577667271) (lf 16577667271)) (node (lf 2023607) (lf 91266445082662) (lf 2023607) (lf 2023607))) (node (node (lf 14698373275) (lf 1008911878707740736) (lf 14698373275) (lf 14698373275)) (node (lf 141300197630113) (lf 9371927874227233570870) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853197) (lf 738665111048454152) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 15235063971) (lf 1117012563684425818) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8486421113790339317824) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162520133) (lf 7231817308207136849932) (lf 59930162520133) (lf 59930162520133)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1117019159478976523) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527523827993837576) (lf 9371972915721065496640) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61029808136231) (lf 909804095912099852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1117012562409111576) (lf 12953460911) (lf 12953460911)) (node (lf 12396576851988690042896) (lf 9372062998708729348180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 6494001599448057430048) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 136347495333899) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 1117018059967332404) (lf 104466155454618) (lf 104466155454618)) (node (lf 48933972287513) (lf 16443179112) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105589) (lf 972888582535184458) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 1008916276754251848) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 7822320309438543102010) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 1071957875511640072) (lf 15101321375) (lf 15101321375)) (lf 3211543))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 1333122667527847944) (lf 136347495333912) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 13893214411) (lf 9371900862525073948744) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 3489857543) (lf 647199) (lf 647199)) (node (lf 29140480991253) (lf 1026920777309929524) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 9372063005305799114848) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7969885240535582031904) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856673923078) (lf 1035927976698888203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691405471) (lf 8043645207327418089526) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904298930377) (lf 828743704423596040) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153061708850118878) (lf 972885278631592004) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966579355) (lf 1008918475777507404) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 9371900854828492554298) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 972852292208951304) (lf 53332287299617) (lf 53332287299617)) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 11879620749) (lf 1144016568389681176) (lf 11879620749) (lf 11879620749)) (node (lf 100344827939109294114947140) (lf 8043735291414593568844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973761194) (lf 7969885233938512265236) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695919) (lf 119855827861528) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 1116998268757737524) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1103490769484300296) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 882806693175001126) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573015638421454856) (lf 1116994971229945914) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 6051252706886319079432) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195139)) (node (node (lf 15101075617) (lf 1117009264881107028) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 7527172407557188288576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 666609716033650700) (lf 1859683) (lf 1859683)) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 1144024264971190296) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 9150621000632472748108) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 972878684648833046) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 102263641554996) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 981901273039798324) (lf 136352328261814) (lf 136352328261814)) (node (lf 14161600663) (lf 134702523645972) (lf 14161600663) (lf 14161600663)) (node (lf 1693419988264583256) (lf 972878686393663536) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805797013) (lf 1035933476472012864) (lf 10805797013) (lf 10805797013)) (node (lf 1153027620231053472) (lf 9371954895824997842998) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1843421) (lf 7305658325498614562824) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 12013887651) (lf 1144034161448697946) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930162274341) (lf 8191048000041778364428) (lf 59930162274341) (lf 59930162274341)) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 6778429477) (lf 1035951066443415563) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 8265123235300205346880) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304034852) (lf 828753600296828940) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 109960357789828) (lf 3391859) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452199) (lf 1035940071326973976) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9150566961834990714964) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7969885235038023893014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 109955995041803) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1144030862041055284) (lf 1531963) (lf 1531963)) (node (lf 1108007568621060294) (lf 134702523744288) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315284664) (lf 891817192172601406) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832328845) (lf 1144019866924613643) (lf 14832328845) (lf 14832328845)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034767) (lf 765686708812726280) (lf 53332690034767) (lf 53332690034767)) (lf 3162383))) (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 3288653861) (lf 1144050653250650123) (lf 3288653861) (lf 3288653861)) (node (lf 119310502109321) (lf 8043699260418551283784) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526567) (lf 5903633724897170210836) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1144037459110920216) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 8486529214475047567450) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 792721502327144480) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 837769590141796363) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956091) (lf 7379535399074901999670) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426767385) (lf 134703328591940) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826438225983) (lf 118759604682840) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 1035937872303685643) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 9150485882748046737466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 7305793433487435923464) (lf 14967070879) (lf 14967070879)) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3342681) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 1008906378532012056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 9371927884122838220872) (lf 14698537163) (lf 14698537163)) (node (lf 7047274569) (lf 828753600833699860) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302673) (lf 102263641554968) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 981886979388424244) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 134703328747588) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 747687703466000420) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 900822189115768890) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911309471) (lf 7527172402059630149686) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608357357961290) (lf 666607518621007880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067257) (lf 999907975907491910) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 1117004865827602443) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 9371927876426256826426) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944727638820388896) (lf 5682263784414951669772) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408169))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 11812503692) (lf 1008911876090232856) (lf 11812503692) (lf 11812503692)) (node (lf 120960038027460) (lf 9371900864724097204300) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 999880488116797460) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 125353386082328) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1026930672914726964) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834291348) (lf 1103466580496564236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040055) (lf 999900283486847014) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426299748362) (lf 900825487650652224) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 175926222913568) (lf 8412670160794827784246) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241869909) (lf 720650712538939400) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 2886000675) (lf 1008926172358901850) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 8486403099391829803072) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 5682272791614206427148) (lf 15369789603) (lf 15369789603)) (lf 3408183)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 1144037459110920203) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745221) (lf 9371927879724791709760) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099004218327990436) (lf 8191120057635816423436) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1008922871206674456) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 2097390) (lf 828753601236353050) (lf 2097390) (lf 2097390))) (node (node (lf 10134659219) (lf 123151745187847) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 1117012562409111604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108007568620961942) (lf 134701181108260) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1007707) (lf 891820490707484740) (lf 1007707) (lf 1007707))) (node (node (lf 14832279693) (lf 954873077803057159) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 7822284280641524072506) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 792708308187611144) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 7046832167) (lf 109955995041816) (lf 7046832167) (lf 7046832167)) (node (lf 118760746303624) (lf 9150503904843137646664) (lf 118760746303624) (lf 118760746303624)) (node (lf 131407143297191) (lf 7969669061156398088212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 3959840787) (lf 1117019159478976536) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 9371981937213971415130) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 972878685319921696) (lf 2023669) (lf 2023669))) (node (node (lf 14295408773) (lf 918834384642424843) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 8264979114614571089974) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711885013) (lf 5460866824533992112136) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544365527102) (lf 104460584615998) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858207) (lf 1117002668079775816) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 8265060181606887161914) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 7453376393276635529224) (lf 1843297) (lf 1843297)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 1532075) (lf 918836583665713176) (lf 1532075) (lf 1532075)) (node (lf 44535388921925) (lf 9371954905720602493000) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032777) (lf 747678908983590932) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 105562176487448) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 900825483422728244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 1103469878763061256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2040053) (lf 101166076461092) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 981886979388424203) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551833759) (lf 8412616117599299239990) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 675614716265152520) (lf 122610379350219) (lf 122610379350219)) (lf 2105593)) (node (node (lf 10625756950164884619280) (lf 1008922873824018516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 9371954898024021098554) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441441) (lf 6272559594774731063308) (lf 141302345441441) (lf 141302345441441)) (lf 3244331))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 918844280247222296) (lf 4228259887) (lf 4228259887)) (node (lf 120960037978252) (lf 9150566957436944203852) (lf 120960037978252) (lf 120960037978252)) (node (lf 13503584176538181550126) (lf 828753600967917590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 136347495104519) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 954875276826345524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967054535) (lf 1103475376589717516) (lf 14967054535) (lf 14967054535)) (node (lf 17114783927) (lf 891803991053746214) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698143899) (lf 954868683447631936) (lf 14698143899) (lf 14698143899)) (node (lf 141300197744801) (lf 8412697182392592056374) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 11208532131) (lf 1035947767908483083) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 8043699256020504772672) (lf 15503843527) (lf 15503843527)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1117018061242564708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 9371954901322555981888) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 7969876222341210996748) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 4362477585) (lf 1144030862041055256) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 9371972926716181774420) (lf 53331750395977) (lf 53331750395977)) (node (lf 2097328) (lf 84669375315994) (lf 2097328) (lf 2097328))) (node (node (lf 10403111059) (lf 126452897726516) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1117015860944044084) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 134703329247300) (lf 66526963769429) (lf 66526963769429)) (node (lf 958573) (lf 972886383511928902) (lf 958573) (lf 958573))) (node (node (lf 120956615032972) (lf 981894678989979720) (lf 120956615032972) (lf 120956615032972)) (node (lf 15235375299) (lf 8486367067296275890234) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862875) (lf 101164197216264) (lf 140202833862875) (lf 140202833862875)) (lf 3227925))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 7046733833) (lf 123151745187864) (lf 7046733833) (lf 7046733833)) (node (lf 12175202411205714526218) (lf 8412670170690432434248) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108012517094375590) (lf 828750302298767380) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 954863182198259764) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 9371972933313251541088) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 882793493264105504) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 1008906381149601846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 7379562420672666271798) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709622493385) (lf 5903624711100845686792) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358887615) (lf 891820485338775620) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966595743) (lf 954875280517398604) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 8265096210403906191418) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018337) (lf 891787499989942280) (lf 53332690018337) (lf 53332690018337)) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (node (lf 11879669925) (lf 1026922976333217816) (lf 11879669925) (lf 11879669925)) (node (lf 51132727140421) (lf 9150620998433449492552) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040681643) (lf 8191210134026410508308) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695879) (lf 112159246352408) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 1008911876090232884) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 134702523547656) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 792724799251415078) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945329673) (lf 1035930177937129530) (lf 48929945329673) (lf 48929945329673)) (node (lf 9371810785588751483038) (lf 7822338321638029361206) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610245001371) (lf 7305604282303086018568) (lf 122610245001371) (lf 122610245001371)) (lf 2105537)) (node (node (lf 15100813471) (lf 1026937272601968724) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 9150620990736868098106) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 7231790286609372577804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1026930672914726936) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 1958063) (lf 855785094336987158) (lf 1958063) (lf 1958063))) (node (node (lf 9731940489) (lf 139647037456408) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1035940071326974004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564253847) (lf 134699570298892) (lf 14564253847) (lf 14564253847)) (node (lf 2039929) (lf 972868785957175334) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1008911876090232843) (lf 120409073901723) (lf 120409073901723)) (node (lf 869299194036617376) (lf 8412724203990356328502) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810651) (lf 738665112659066888) (lf 1810651) (lf 1810651)) (lf 3260681)) (node (node (lf 11476983971) (lf 1144034160575987719) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 9150503900445091135552) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930430971973) (lf 7305604284502109274124) (lf 59930430971973) (lf 59930430971973)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117019160754192486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 9150620994035402981440) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798918) (lf 8191264172823892541452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1206973497100812292) (lf 3375485) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953460881) (lf 1144034160575987736) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502292496) (lf 8412724223781565628506) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 828753601639006240) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 136348770959412) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 1144039658134208564) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865689) (lf 12349038696) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105565) (lf 111063023288394) (lf 2105565) (lf 2105565))) (node (node (lf 2214846487) (lf 1008916274136809483) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 8043681238323460374586) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862863) (lf 7305766411889671651336) (lf 140202833862863) (lf 140202833862863)) (lf 3227927))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 139646432870424) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8265123239698251857992) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498697) (lf 8191075026037589147668) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 9060122648) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 1116992771199516724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 891800694129475616) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 1116992772206690358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117051) (lf 8265006136212335362102) (lf 140200686117051) (lf 140200686117051)) (node (lf 1117015867454554312) (lf 7305577260705321746440) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1153061708850118846) (lf 972886377069412422) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12819095703) (lf 1008918473160097803) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 8265123232001670463546) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 74773770665992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 11812552868) (lf 900825483422728216) (lf 11812552868) (lf 11812552868)) (node (lf 100344237589254090412032012) (lf 8265096220299510841420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15973564586) (lf 8191246162823429537812) (lf 15973564586) (lf 15973564586))) (node (node (lf 7600842271574581133446) (lf 119852807421963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 918844280247222324) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 134699301863432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 891813892429758502) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421438472) (lf 1116994970222805003) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 8486421108292781178934) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 6125039683181291503624) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227907)) (node (node (lf 123708011454609) (lf 1117009263874179083) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106405347334) (lf 7822320312737077985344) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6913040483) (lf 7969660049559096819724) (lf 6913040483) (lf 6913040483)) (lf 3473717))) (node (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702699) (lf 954875276826345496) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 9371981929517390020684) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 101165136936982) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 102258474123275) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 1008922871206674484) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716423) (lf 134702523662358) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988130267224) (lf 101166881767472) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10805797005) (lf 1035933474257109003) (lf 10805797005) (lf 10805797005)) (node (lf 1153027619828400288) (lf 8486529194683838267446) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832804045) (lf 747672310303211528) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 15235113123) (lf 1026943867054456839) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 8412670166292385923136) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304280644) (lf 8781343810401557757964) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 1117015861950873696) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 8412697187890150195264) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 7453232280287582666764) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 109960827576454) (lf 3424627) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226795) (lf 1117004865827602456) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 9371927890719907987540) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 891795196571336726) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 112155286732811) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 1008926169741606964) (lf 34638576115739) (lf 34638576115739)) (node (lf 999917878626533526) (lf 1103489671583268896) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9445854497302812229816) (lf 104465953325118) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805747853) (lf 918844280247222279) (lf 10805747853) (lf 10805747853)) (node (lf 5570617411) (lf 9372062982216054931510) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701915) (lf 828759097586614280) (lf 69825498701915) (lf 69825498701915)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 100059182432280) (lf 2617548809) (lf 2617548809)) (node (lf 118760746303684) (lf 8265060189303468556360) (lf 118760746303684) (lf 118760746303684)) (node (lf 127008828350631) (lf 6124994653782087483412) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1035953265466703896) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 9150612001129799385178) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 855785095008075808) (lf 811059) (lf 811059))) (node (node (lf 10182836929063844724740) (lf 864791193073483830) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738356211759) (lf 7527109351664846848054) (lf 35738356211759) (lf 35738356211759)) (node (lf 12691900407449987383320) (lf 134703462613062) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529118) (lf 1071975470918910040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596059) (lf 1035937874786959432) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 9371846811632964010042) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114587343) (lf 882780299124572168) (lf 17114587343) (lf 17114587343)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 1433771) (lf 1026920777309929496) (lf 1433771) (lf 1433771)) (node (lf 14698504387) (lf 8412724213885960978504) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 7010510426915794632724) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 102258473893899) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1008908577555300404) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 1103458883646619656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 747687705076613156) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 918836583665713163) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866551) (lf 7822320307239519846454) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608357357961242) (lf 5903633718300100444168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 118754235842640) (lf 2105599) (lf 2105599))) (node (node (lf 53330676293657) (lf 1144026463994478603) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 8412724206189379584058) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212121) (lf 5903624713299868942348) (lf 123710025212121) (lf 123710025212121)) (lf 3457321))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1026926274868150296) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 8265123241897275113548) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438291535) (lf 828750302432985110) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957261) (lf 125351036649483) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 1035937872303685684) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967054547) (lf 1103469879031496716) (lf 14967054547) (lf 14967054547)) (node (lf 16712130743) (lf 101166210678822) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 918839882200645643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 8486457137089800208438) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 7969714090555602108424) (lf 6241869901) (lf 6241869901)) (lf 3449251)) (node (node (lf 3422871587) (lf 1008926169741606923) (lf 3422871587) (lf 3422871587)) (node (lf 15503794375) (lf 9150485886046581620800) (lf 15503794375) (lf 15503794375)) (node (lf 1892579) (lf 7453160222693544607756) (lf 1892579) (lf 1892579)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 6912532515) (lf 1035953265466703883) (lf 6912532515) (lf 6912532515)) (node (lf 48933166948361) (lf 8412724209487914467392) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 765688909446594572) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1026937269984591896) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9371954912317672259668) (lf 16040845519) (lf 16040845519)) (node (lf 17181819056) (lf 101165405372442) (lf 17181819056) (lf 17181819056))) (node (node (lf 10403094675) (lf 123154362794036) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1144034160575987764) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1108007568218308758) (lf 134702523793446) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007675) (lf 107764488208452) (lf 1007675) (lf 1007675))) (node (node (lf 87971266199692) (lf 954873081225707592) (lf 87971266199692) (lf 87971266199692)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668928030) (lf 855785093397463048) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 7046750217) (lf 112155286732824) (lf 7046750217) (lf 7046750217)) (node (lf 118760746287240) (lf 9371864833728054919240) (lf 118760746287240) (lf 118760746287240)) (node (lf 135805189808295) (lf 8191029990041315360788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13758472325) (lf 3408255) (lf 13758472325) (lf 13758472325)) (node (lf 12550856883) (lf 1144040757645852696) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 999900283084193824) (lf 2007267) (lf 2007267))) (node (node (lf 116558232961156) (lf 954863185621057590) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705591) (lf 8412553067204515938358) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 5682227753418909384712) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953199) (lf 891820483728162884) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805829787) (lf 1144024265575612488) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 9150503897146556252218) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051161) (lf 891787498379329544) (lf 53332690051161) (lf 53332690051161)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 954865381221548056) (lf 11745452195) (lf 11745452195)) (node (lf 59928820162635) (lf 8486529204579442917448) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282196222757368004680) (lf 972878684514615316) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695883) (lf 109960223064088) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503480342) (lf 918839882200645684) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400518164) (lf 1103472077786349576) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007269) (lf 90166933454884) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 1008908580172857402) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084410014100092207262) (lf 8486403093894271664182) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 121510733373595) (lf 7969669054559328321544) (lf 121510733373595) (lf 121510733373595)) (lf 17249018081)) (node (node (lf 10625756967207516225552) (lf 1008922874092453972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 8486529196882861523002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 6493920523659648335884) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260715))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 954873077803057176) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 747680006884605974) (lf 1958119) (lf 1958119))) (node (node (lf 3288604689) (lf 136348502523928) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 981896874993221684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716441) (lf 134702523580428) (lf 16577716441) (lf 16577716441)) (node (lf 2023655) (lf 7969885243834116915238) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 981890277923356683) (lf 12550627475) (lf 12550627475)) (node (lf 106115288670369) (lf 8486484158687564480566) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305051) (lf 6493992579054663139336) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 11476967587) (lf 1117012563415990362) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 828747003226963980) (lf 1859747) (lf 1859747)) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1144039658134208523) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 8486529200181396406336) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 882782499758440460) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 1369129474381430800) (lf 1008926169741606936) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750363153) (lf 9150621005030519259220) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007735) (lf 6125057710773940551712) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 126450682724363) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 1144037459110920244) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 16443179088) (lf 53332287332377) (lf 53332287332377)) (node (lf 893021) (lf 108864000032838) (lf 893021) (lf 893021))) (node (node (lf 120957017686156) (lf 981894675969933323) (lf 120957017686156) (lf 120957017686156)) (node (lf 8338874188302428700867) (lf 9150449853951027707962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 972878683709308936) (lf 15101321423) (lf 15101321423)) (lf 3277077))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 7046832137) (lf 125351036878872) (lf 7046832137) (lf 7046832137)) (node (lf 12175256455500754599946) (lf 8486457146985404858440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720617126) (lf 7010483405318030360596) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 9059893259) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 981884780365135924) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 9150621011627589025888) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 882793494874718240) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 1026920777309929483) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405495) (lf 7527136373262611120182) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930389) (lf 6051198663690790535176) (lf 136904298930389) (lf 136904298930389)) (node (lf 141304358756543) (lf 972885277557784644) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671579287) (lf 981896874993221643) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 8412670162993851039802) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 909801896888844296) (lf 53332689952801) (lf 53332689952801)) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3244383) (lf 13221568645) (lf 13221568645)) (node (lf 11879669901) (lf 1035930175722176536) (lf 11879669901) (lf 11879669901)) (node (lf 59928820162629) (lf 9371981927318366765128) (lf 59928820162629) (lf 59928820162629)) (node (lf 15235375275) (lf 882786897804951572) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433759) (lf 112155286503435) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 1026926274868150324) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237781) (lf 1103486371437723656) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 792724800862027814) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 1035930175722176523) (lf 48930482233353) (lf 48930482233353)) (node (lf 9371810785588483047582) (lf 8043699250522946633782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 120410684874907) (lf 693629114774667272) (lf 120410684874907) (lf 120410684874907)) (lf 17248821441)) (node (node (lf 12953329809) (lf 1035944471588290644) (lf 12953329809) (lf 12953329809)) (node (lf 56629748359235) (lf 9371981919621785370682) (lf 56629748359235) (lf 56629748359235)) (node (lf 1153045214564909216) (lf 7305577262904345001996) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1035937872303685656) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9371954907919625748556) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 882806692101259286) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 100064618266676) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 1117004865827602484) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577667223) (lf 1103503963892465676) (lf 16577667223) (lf 16577667223)) (node (lf 13872496543863466164312) (lf 101166479114282) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120409073868947) (lf 1026926277217255488) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620231119024) (lf 8486511180285328752694) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 12013854883) (lf 1144034161180262490) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930430971941) (lf 7453178237092054122508) (lf 59930430971941) (lf 59930430971941)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1144040758250029158) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 9371981922920320254016) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214782563847118798886) (lf 909804097522712588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1581233) (lf 1026943867054456856) (lf 1581233) (lf 1581233)) (node (lf 12396644407632502259728) (lf 8486511200076538052698) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007715) (lf 7305658338692754096160) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 139647037456436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 1117019159478976564) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769417) (lf 1103490773510832196) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007261) (lf 118759604551760) (lf 2007261) (lf 2007261))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 8265042167208377647162) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862815) (lf 855758701360300040) (lf 140202833862815) (lf 140202833862815)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 837769590141796376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980291) (lf 8412697192288196706376) (lf 13758980291) (lf 13758980291)) (node (lf 7047274597) (lf 720657311219318804) (lf 7047274597) (lf 7047274597))) (node (node (lf 81605370723245044590002182) (lf 3489857547) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 900822184887795764) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972369429) (lf 9371981942711529554020) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 87967910199328) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 1116992771199516683) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372703) (lf 8412580088802280210486) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 666607517010395144) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 108858631127110) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966579351) (lf 1026932874287022156) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 8412697184591615311930) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517664) (lf 972852293282758664) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359011))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 96768433094796) (lf 918839882200645656) (lf 96768433094796) (lf 96768433094796)) (node (lf 100344827939107644646129676) (lf 8412670172889455689804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15168258218) (lf 891794097059708948) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187857) (lf 123151744958471) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 954873077803057204) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 1103500665089097736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 9150503894947532996662) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 6493974564656153624584) (lf 990912328639266970) (lf 990912328639266970)) (lf 3252619)) (node (node (lf 1008911880453079184) (lf 1117009265149542484) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106338197510) (lf 8043681241621995257920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (lf 3506485))) (node (node (node (lf 79174032212100) (lf 3342703) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 981896874993221656) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 9372062994310682837068) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 7305793441184017317910) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 105562176487476) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 1026937269984591924) (lf 16644513974) (lf 16644513974)) (node (lf 14966907031) (lf 1103475377529241626) (lf 14966907031) (lf 14966907031)) (node (lf 136905775325369) (lf 891809488611885104) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14832378011) (lf 1116998269764829248) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 8191102041038283653128) (lf 1810645) (lf 1810645)) (lf 3260685)) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 8486457142587358347328) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304280612) (lf 6272613637970259607564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p34826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42de0d88fff80e23ffa84ec08d213942d62f68038a1671d4c34a50b186e21c82857c5331efd3f9e0288fe6839703bc0e5505b834a01ac163905aa15b014407a8f74a15716ac3e7c4b30abd1d0633887470e811ec63e787b08fef216c3fb48258ff22092854c0551f251eae44c87aaa14f04140a28134a14b08147b0478b8362037205fc0bf0f1621ec42c858c8f971f2c12250a380de015404150a18f1602fa84fc0551eed427608381608f2f21ec3cb41cb86ba072a84dc5c90a1541f6408876e8f0b02fc83e8784a13341540e8509782ae073284ac8131043226c4105093812e09f406e509185420372847c82d093d4236039827f01b9422e2058498a113409c0e85087834a023408582c70ebd4216225849a814300f4050478d817e1e3442d887d0cd942062388067070a4202841c06721030ffc1ed507f814e099283ec899105a126a83dc06707fe0f723c7c78f017d41e626c853c826f019c0a58136a0ef0c8c0e54f6b8b6e3daa83ac77310611d963b283dca0e71e1405f48859142221435550718b6e127a837c0b304c541b6033814b0275401605f900503a141ae3ce87ae8fa3216c3e8480b9112202a834c20d20cf07bc130481b8ff2206a80cd019017d1e1e3c380bea01b0c2405f900d02c141961b783029ed702fc24f8f6b0f09418e141868ca0c30a7c130501583da405282fc06701c2027403d905d8ee61df282dc10b026908fe184823e9fe701cc7f950418d8a410282cc10f032d415e192835e8fdb22843f650558f3a1ee23e7c87b0f9d414e41b87f90f05414644787fea09f016c0ca504d84fe086a825c6f920931c6444688a1113d1f1e44087c6a08f01440cb5045818a034403f46fb8d8a129428e85650df51da63b488409fe709fc7f950439f3e16fa820c6d50df140fe45788499142212281ec6d90df20b2c116835ea0770a4c7e5c6650d1d1fae7e587ea911f224444750398f1a02fa41dc8a1107540de36582a9057d40d61af8fd19fa21faa819c2a9057940c60dc8358a05f18ec7b0502d85560cbc18648ab915a22ac7ec502b891e16aa811c6cb204540a603881bd05b2050a811c2a92045402e12087cb817e402c3e547c991321f22813c7b90ee722243b9502580d204da3afc0690ebd408e15e8fbd0619408645687ea9fd31b2c15e8fd70df1020602980808ef7226c3bd472b9fd21caa80fc6c51fd23f623b6c76d11563f0280ec89b0f95406e0cd80bf013e40663c288990ef11d9640d80bf0eca1e3a3c4c789017d20564448814a02f0e141ef407f80a601fa3eac7d5017d1d8e3b180be8f3b22243ce47d58f3a22243c447638f163e1c09a475f817e1e243af879d02790a5e14b87630fa91e6644c8798a00701a48014ff9817e3fe43b75015851601cc16b821aa02721ec3d85011834604d2807c28b05e11eb644d87ac90232264408500d8f5a402e44d8786a0130dac1aa50078f6a0732802cff90f69400e0859001817e1e243af879d026d3ffe08681428f3f1e7c43d87c09ffb1e6444c876e9ff71edc3c9c89b0f251f0e3b187c282f3025408a81789ff322643c24ff7818a031c1ac4ff580e60a2c7f9c1ed0435021603780849fe313640974fef80e60a2c0f6821c9fdb3d5c37b4feb8e523fa6455876d113b227438c4fe781f601fa7acc09502f10d4e36a8f5886a30d4c06b83509fcb1d1c33b873c8fd31b441da857d09b91dae3b587e89f7b3ef43f54fe38da214b43834fe183ee07e436046fb8992210437d87698ed222527efc6d10e413f76054846c9fb71b5c32086f69fb31b547e04fab9f561faa7ebc88d0fb322843ec4767911e1d9c3ff835e9fab0a4c1af47038d9a1d343814fd39f0200e27e8c76d0ff53f3e36e872a9f9b071c1b04fcb8eda1fec1b04fc986c20b347e3c7fb0fc722b43f14fc58b7a3f0e41d88a110c13f06385872a8fb71f6c1b087670ffd3efe4558fbd915a1f5a7ddc57f0e413e0e38c8f830fb53ee636286fa9f6f15cc3904fb58ea23ea27d9c2a704260b2a443c8870d5520f6448883c9f631b8439e47a98ed21ea27d7c84f10ce1fca7d6c839108f22b44234fab915a222a7d4c6cd0e053e9e3b387e705993e9644887da85370a8c14d80dc8eb31abc7b244a9894a12a41d18019100e22643ac4fa38ae611042324fa18b7a3e7e447889110c5182636786089f3b1d143824f9b8dba0ca41654f99803e00d41e54f9783e207bc18f4f9589fe13e408f4f9380de03f403f4f6987223da27c8cf911b760ff46d84f919f1a36f42008dae9f1f1b943844f8d88260fec6da4f8b80ea1bbc1f7408180de03ec040400180120014000847307f60f6409b8f89902e3e1e43d879e9f0b1c644368f839122228a7c0c1f103e61b02283c6ef0a0e01d424283ee9eff1b943814f7d8d1a1a541418f7b891e03727bcc57908d117062c385c09eef03ec7bac06f00fd3dce07d806f084a0202429c89910a53dc62bc846c9edf01bc07e80829edb12644088f6b913220b27b4c099090a1122286c50d0d6e141a7b3c71906be227c45087fc9ecb16043904f638a8a1c6442388ad11393d8636286f90bfe3d7e446886b914221aa7aec5790e413d6e2b185469eb31be43948f5791163d5645688aa9ea71b1436c86fa9ea312bc25880389e9f1b1437d869d05793d3638782ab06460c2a7a5c1f5050a088a37bc6c50ded) (ReplayFast.packedGroup 6 0x224446888b10763d542648fc109460c842af831b02220ad42238038a31b145409091511442023404785bf0b06161c4f684b3231a22343f6883b09921aa48bac575062245d42ad518d8a2a462e8a88a2123131b547dc5187850e0d528c2c88d1f71460e3aa8720a3032184431883b111e132434d8fb8a2ff071c2e251518e8e45428bec2bf122d45ee09684e2a2f317942f18038a2ef1454263839908d945d60b98956a2e705cc8b8c4b30ab5424614c9090a28315948a0467f8cfe19f48b485d4a2df19fc06e516da0a20d828b5c5290ba545a60ec81d501b9459e2888fb8a2cb023404885610ade15dc4f6914113b1458e1908360a2c3093432d515f8d9e1c828aec7190d2e3ee28adc5e10c15456644e82a920420c428abd0490ded45567ef89d8a2a7093418c51518ce21a328a7c6710e79453648b914b85520c428a4c5390e05451e8248fb8a28b212c4478fb8a2871d5c3905141894a152a818c287062e40c223ec09108fa207a89fc09301ee037289ec5730abd44ee02f820ca2731dec40948a780d2229c7c4813c9133011403480e3013a226489bc7990ef144d6367820ca267179c32c51318af6065a83ec04307f20f6c710d07d00f53866710861b1c31175e2d084b30ab117462eb871d0ba144be259856f0b26156286ec0e700924372896c189218d44ae0d8836b03bd42d62f790b48c53188c31486c0a253024c0ca51278316431a892c74f0e41448e2cc85cea01b023c139900c8f97023c13983090f9544862bc8464a23f41c41e5511d86e61c8288dc4ab09b944663818302a22f108c041511588ea207a889c03d08161164888c07b20bb417404f510f882a01ec886c777106e127a885c12f0afe064a884c1bf0285441e3458720a20b1a1c39d5029a052440e00f8f74a203178430450ff8ce219723c5c0710f1543f60e0834ea1f70c2413987ab0f9243e40098244a1f30c240d28160a1ef0d541ab90f5855e0c7a19dc33b01b943ce0e08f7aa1e314ac3f4c4ab0fd143be2dd8498a1db0e041ec50eb8ce60372874c61107dd439e83883ce9ef70a3c7bd50e58bc2197a093c09d024e438e3ca877ca1c30aa418550dfa0663ef418550dd88b2027a86dc425010943663cc90aea1af0af43ec87fd06bd43562dd81cc803340947c38018a1a70e241e550d1806e0f32867c00907b143362da81cd20ab415481250c981e24322865c4c5025143262dd9007903e401a835d02520d6058a863c5cd0e414316246838907dd430e02a8f74a1830b1417c50bf8c2e0e041ed50bd8dd61cea85dc1bd1ffd42be0d1810b2049429e1db8608a1171ce41478356a10f3e14301508387120f3a839c71910060d82838c38f071a1b0282fc1a7103d1cd6147873506ad40b63a486eb0b321cea811c7e30fad407e0c48720a03703ec80bc0531ee91f063e08f8702793f3e37982ec85e71e7409e42eb85d61ae41794f8f807a02727c6c10b02793dfe0d390028e571c2c39544a981c6406a253c4a70951141e2838508847f023c11f4f5b81da422a456c47520e122a613b9086914f11ec80b48a58e16407a451c08b20bd0d4e385835291431b347bf489b8d9a3e3a44cc19d214d04de0ce8136912311cc84140a181160282444c70f2045221e387902c91071c2c7e74881882a3e3203dc06700f5152638685488a8b1c342a246018d8e1802301c6c70c05058604681608483023c1204163811a058a0b3c08d02cd0f6e03683da813b022c04e4435812210d21ecc06d07b10f7e03683de87bb01b41ee421580d6085209ec069027904e60348138827701a409d413580d204d2219c0910865027e045809e8147022c05142c18d960b0215fc6cb057d0b0e36582c289971b2426544cf8d92133a266c6c90999132636484c8857b1b2c15e4245811e091221bc091086d1be636286f88e4f1c2c393430b8e1e0c2a2a5c70d0a95151e386854690ff1c347ad43118e1e0c42187c70f061d0c36387830c8dfb1b1437e44c78d92131a394c70b0e511cb6385872c8487023c1214165811a0592302c6c70c0917f636385fc8bff1b1c2ff487d8d9a42ba03fc07100fd21ee448888690eb224443a47e791221f9a3d3c8910f4d21b6448886c90cf228444148279142209a3aec8890eb91e564448794903f226483948059132207a401c80510051fd640287f48fc320143f0486590ce2192427c867109d210643388409057219c4154877910221da414c88110512076440881c90df220443746ab915a1aaa0f5c8ad03d51fe63fc887e90bb1fe442e48458ff2211241bc7f9106d203e3fc880e90b7216c43e487990b621e242cc87b10b11eee43d87ba8eb7226c3ad48099136202238cc8a90e31227e45387189107227c38c47bf914a1c623b0c8a30e311aae44186aa83d71efc0f540198ec200623aec75d00311d6e3ad8018a023042c0349010a13b066c84e504d80e64132819c6cb20653f8e3728fe29f3b1b347ce444981321122305c6cf0c15086e039821a844701cc111421f80e6087a10ec07304390886039822089bf1b4426f43ef80ea0fba0a1c0710285021e03780868c1f1b3c307460d8d9e1832272c6d109c9138636884e089bb1b4426e44e38da2138a041c06f01051c1636687048e131b3438447078d9a1c1a85cc6e30e053dbe02a8f6e9ee7015c7b94f4b80e63d2a7f3c0711fcd)) (q (ReplayFast.packedGroup 6 0x1f567168e2f09da38aa09dc19d0faa04ea8dfc1b9062e0a1c1a7501f9f4a1ffa1bcd01f06f146f60c58720866f0cdc1578318a3770cbc7a98f571f8146e62c080b3032d46de1408358a36b11342de51b39eaa1c9a8d6c5dd0bfd465e43288b2943720f44584a0f8ea21c82502c5770e4127b62bb84dc91d71d3438247e991d61fa450d874d141d276633191ac922f137435d860891d7465c4f687e91436276450291b30a22158c8c7891711d527663f48a1b232e27b4288853711d627642b2918f122f049448b51b38a5a27628d3c28706ad465e2ba87e9143645563669154a30b0e441f7516581660992160c2c10d4e180a1e9c6cb0f7d0f261e4802307a545563a687209c0701742318a2187160f2a507c7e91142286a4e1c2a70fc20af24d2c841113d25f6414845e92af161c2b185be927715c425684de8fd31fa44469151144241047018649141d1fa64248e03141e4544510808d012224ec38b866313861fa48b28573232e28123f4c93b1c06283c33189c30e2e21243f480910116255c4f6918512fa1c840598cf292fb1fb48a88a21011a023c3aa897d231a469a4abd151144202340489141232227648d58a049277454451086c50e16219c4ab8a050ea621248b2893b13da15948aa493b92ae28143a9884922ca1c8435886d1127627642b689c292af1fb44358e03141e1fa4046808f236646d42b1856b0ad227b44e189d9088212ac89e84e302e60e641da8957134a0c4432386a70bf946d68a88a210d8a1c2c43351b3a2a22884362870b0ac2219a8d8c83b10d617f435284c6a35f15b48d6c3a108bd459e255852909bd380e8b38a050ea6380c446884922ce28148b2915ea34f255c8d1c325061d459e8b38399220146362b980b302e606528b3c7e91c062234413884922ce27642b485151076131c35487d90bc2182c10082bd122d459e8a88a21011a02440459167231a46444f6857109c60e641dd83c1134a270c24a845ca2cf15842b1856b13da270c25683c109c5380e8b389a522a2288436a8e03140a147c7dc518b8de6143a8c0c6f305dd459e8a88a210daa459c7018a050fd2454451086d51f7214544ec83bb22eb12ac2704e038fd2380c2bd9181234627648ba918aa3470eec2725181a2a2288436a9166a2fb1d4c2ec514d854e0ca41664e03a2a2288436a89a51c063ee21c6c6bb0c161824031838d0795380e3f485110a3227642bb88b98956137a3f4d181094645f470187e913b215b44e188b913da04848d1888d1076132c1cc8fa292771fb48a6893aa303380c3f489d90ad2281445c89ed0ac2454451091a3111a222c3f68f55229a255c0b991810ab6160c7ec51a3a31645f63f489d922eb1474475512f888244ba3f4c8b913da12b470185610242245c3f489c30ad628148d6895702e6164c2ad47e9922e23ac45c89ed095a380c2b081210fd222343ec90371277255c0b984410abd22e67018561024222e404485630ace159450289c313b21b44095812d11d6245c3f4888d0fb245d415f82a7127614a425586f309ba1b0483885ef00711fa68a88a210daa3ee428885250fd22692701c1211c0628148d189ed22fa469c48b51ada29a1fbe3f78fa5206d469e2bd91a713b246ae36891a0a34f454451086d5011a02448a084a510963e94447883d05861be426682010bee0e643078a0ea2fb468c4f6812122a22884362870b011a024444e8761108e3e942a586a922f9468e25991a31c06469c50251a9849a0c7a8d3c56f22a22884362870b113a40848a68957230205cc45291a58b06156a8d1c4b31c0628142b785930ab2461450786cf23431d4c39051858cc646128ccc5e10cb1461622089c2a3030c842b79151144205cc18d86b3055e1c8449d8757065225f28a6c08d011e45328bac2a522f94516190831a9c0745144ec8515024246040908e03228a276428a9185231e27b42de8583233222343f6883b09921aa48ba519f8ae611042ac5175811a023c8ba4e918aea3a428ccd151144245144ec8515231146168c784b313d945162558e030242454451086d50afe245c47585231f72223444a87d910ca40dc2de89570b06161c4f68e9182e6156a701ce030a4623aa70ac3bb0c11380e090915114421b5404680911c061bdc446888b0fb221247aa8e150a923f044f68321122e40dc4ab817306360a9415f4e15a30a2764424918d0fb204848a88a210b06161c4f685710ab605cc48b903712ad380e8c289d90116466474889ed228a160c2db8e150ae212b42ad84d9030205ec7014e1591720224046808b0afe3854269855b0ab2043c29589a5092a191c4e18a0f08da10f43048059233b179401c5145a2a2288436a8fb9111622547aa88650e4e16fc332868d11d61d540e3897c9d23454451086d5011a02442c391450a91385670a81811d2146668c289d907324664255919b8afe13728ccc409134a461429589d8a32f27b48c8c5870a9146360468091094612b42a589eca30b048428a918f13da4614430883b099e0e648c88fa3138546160908515231e27b48c2918ca32b210444a8fb8a31f02340489141094a212c41e84c8a30b04848c789570a2a454451086d5230a023404787ed107613248c9c6a90621463e2ba85b7038a14548a88a210daa05cc0c98059231e3ee28c8c39907424404507518f8242454451086d51172) (q (ReplayFast.packedGroup 6 0x23ac6b986e500ea01c428786bb00e618d46d08d7f004e006c0978d431ce2051c0a58e3c9a8701c40378d511a8635a26d0cd7f01a2030c03a806f004e006c0ef836905ee04bc72a8db31b8236847454e5580ea39c40a38e551cca39741638e8b8c2e24e2738c071045e3a2a6a1c1451a853686038806f1aa20b1c6d04d7f80e601c40378027003635fc7388147025e392a8d9d1b310bd35ce4bb8d73256a48fc46188e112ee23d428888cd0652220c459852d10ca4abc46c52b581a60344039807105d61b9c1789245055e0d526b9c8e112ee23d428886cd003600a438086ff1ae64b1c46182f7119a083495a92a711d21b6c7e088b310ca16f42b08720a58f23d496386dd0d9a1c842b085bd10be3d547e58726a58f0b1475552b580e601c495a52c58652220c961c35f2583200c45a52bf844a363295cc7210316099295ac321064a0bd415788c4a56715d40b98190a563266c46781c712c93b5675a84111d7d18de03a80730cee18da741ce831d8b10147444e6f824a35124bbcf9d256225dc17b86e12566362e039806f003600a46b9820d254e39bc6de8d7d045a0a7c6c54e6f80e601c403c89291346084c7798e6f046e052c76a836f1d894ace3708073003600a446788c31ae64ae410692bd254e3bcc10988e892ef1d1437086cd256a25dc95988cf00ea00ac00d92b9257a3cfc1fc8f390e4215fc2c083caa57b01d40398405257708bc77652b980ea01cc0378daf1b7a35f430b864b11d24ade95388e4a56701d4039806f038e266c03c8daf1b7a4acc6be497792ca233403c807500e601bc6d78dbd12ee35f26b7c22d1add4ad606880c303be3b124bbc6170c9625ec9538976a567185c3258a03254e27fa958c74510f9357e6ae822d1abd3a6e11782371d354abe2b485bc9c7f15d43904e3180e601bc71f8e31045e34d2956d20f206d4aae15782f49d8b01cc0378d651d4208bc75f4eab853e0be26b9c07300de3aac9558ec5045e35ca955c07300de08a411a8d7c9d5701cc0378dbd1de6089c7674e7980ea01c40378e791b26052c7554f9d8dc23e72954c22b044e3b22953c07500e64a962ef8634a547153c22452a19eea008410d529f8eea205c1ff83d9001201ea94ec6550cae18c294dc2af06354a662ba8196a52f0e041fa83d8a52b466c09747f980a21fe286dc05721b54a4e24683ee9d4b3a941158ea2a20b1d1c882529181b203240ef528f88c64a361c58448a517031406385a306b14a26376873c8aa7154c7ac52879fc2086a0b3c54302cd3e360d18f8ca50b01a40d59038a5070da418c5281896a0e54360527f84e2085293ec1a9027949ee2b984390bad41ae0d1810b028a41aa3fcc0f501051f4e12087d30ff219aa93cc3c700be183293bc1c722da1bf293ac1932262043c7ac52738b321d2429485cea4e3057c186402f80e6087401780dca4df223443585fca4db19dc374873aa4d71b5c37b52698956499e37986c0a4c3198c930460380a60212160c39f0582132c35286a90c06488c15f42c1907e210c43787e10581484e34d869d242549962bd85d4a4171bb41a0920aa4c712cc2ac8e2b0a1d49861ce86470bf9497e0d991caa4bb1104235525b8bbe1822415c63d0bba198c2fe845b105621c2510c60b0c12018c51052598bc2091c32d52578de6141292ac5630b0e1512929c0b304c149461d683bf0071493e19483609f071b2c7c1524d9af23b6c1fc8edca497084c77352498bbe491e1f38634a48b1d4438252438ec23e9415e4fe58dd23f92920c7550d1d48fe3a8923d8dca1c1291dc841098d48e6049802d003a02540978194a46f15fc91652358b0211a2919c6650e5148c6337868ea43b15bc90e522f911a1f6481b522d8da2460a915c2bf24531f8444b8fb8a44f024c00e8097005e083413152258bfe488e43787dca4430a9c15f521b8126025490d51678aee459a508c6430c9228427c1cf832065487e44687d92065487604c80950b2a157290dc57b03b6064a90cc093012e098290bc517242b12942644e378d9a3eea719ce311a6a3894163822b1c6e0d9c71952138992484615f920f8fc2210a885c093005a007404a910b031d4836049809704c5482e3a5873ea41344d413152078f7e21bc2fe5205803a00bc1065203859a48068fc86f8a0c3024c04b9060a3ff026404b90fea3f71b648fd51fd8fda1f927d3cfa7116147be3f091eea3f70b347dc91f98ed6225a8fbc5870a8d444601e9110a3eb1b6415582bf20460b327e4c6d905560c8c7e4487b90f622c21bec29f06f947ce4d284c6a3e319c434951ef912e1be28f6c28503ea08728f5c27f23d307b410e51e78c360f728f2c2371dcd478e2d9858ea3c31b6c39451df81fe47760d980dca3b703fc8ecc1b501b93d3e1b087fd0ffe1f644478f4e915722ac44542cf80e20b3a4dfd1cb01ba025418f4989a3b226241cf89bea3b30e841cd899e8e0f0c0437281b30e0d388671083d8a3af37740a78dc28e0f077c298874f05f21c1a167c0750a190b26164869d059d43061b490c0a3ab00f4228809ea3a7150c21951d180be04ba8e7c62d0445473607684712001432e02690caa397025c14380dca3931e5409451c782360c547ac85a306a1471608d8f58a00301a480051c380c600e28e0c29d015609828c2c26903c60902717c4810c260f6a715c4852309) (ReplayFast.packedGroup 6 0x3f6e1fb8da69e8b23bc7dc8fdb0dfa1b4c4748647256d35fe09d8d7e9e83177c3054eb38d761ad42854e49a57e36026bfc6e912ee01bc6bf92451b7535fe03786e907e225dc83c8da707ee36f2254c08d095104ee72486e912ee04ec6bf8e851d6618dc799c51f0a26276c75dc6ef1c793ace2018f469d0b35fc1f8897720f239fc1fc8f389cff01d479f4d7f80ea0fc44bb8071083210442028eb30c6e41e47998e7f09de052c9538e848c6f01d47a086370dde35fa759c0751d6504ee72486e907e201d475d813b083210447a28eb39e7a25dc03a90791a3e3acc29e84d71fbd3d1620883f112ee01d403890b120f239fc0a58f44a163106403a8073045e3bba7a2c8ef0c8223a209dc3f112ee491403a8d2900e23a1c0398ef11e8a25dc0328f430a7a135c7ef8ebd01d2052c47488ef116e49ac36b888b112a3d5443285bd0ac6236c2d188f51fb21c9c333813a9d771ba41fc84051d763ce27efd1831ced3aee20184051c921ba41f8897720f23d1a724c6e91c92398e2028e629d531f641614e4980ea01cc724822f1cbd3a16477864711c939de06880c303bd39a620c84031e2d396e73b814b1d5138e62028f249b730fe478747d580e63b741178f168dd301d403786e90faa364c20b8f168fab42c420584150dd20fc44bb807500e24b1c3ea8db91d7641e473f814b1d6536e64bb80d10186077c0c4837122be3f7c96647d5a58e42c420a86e907e225dc03a80710faa38e472d81471b723a1272dc6e921624b1c03884150faa38e41f8897700ea396c6dccdb90a791f560a8814b0fa938e603a80711cd2051c71c4db98da203440618db8a59b01d4015801b0a7a0f3c79852c7a162102c20b84150dd212541f8897700ea23bc46a86fd111a224c445886b10ee3d5496388e51e863cd41e0853ca5931bbc95352c7a59223a496386650cee23d4965c6d50e4d4b2636b85dd0c42089c30052c780ea01cc95ac6ef0bce18e2957c4410cb104ee1638277027542c64bb90b1248b147c29088eea16301d4374806f00e635ec0388d4b0926125c06880c32162358c0ef83691b3a06a41638277115235540be817b1a6234f404581050ebd42c61f8897700ea1ba40378db10a7a01c46a584951b6a10246d290791a7a051447788d50c8e0f044724d37816611b2374c3ff07fa0fec249849507e225dc0378d991b7e14f41fe83ff00de25dc1f883fb1b7e0fcc6d590791a8a34dc73780d501a2030c85887550e8e077c2d58e43028a1ba2858c06f07fa0fec1ff8dbf07e636ac26a8ce10e411ba61fe83ff00de25dc1f883fb1b7e0fcc6d590791a8a39bc6708d3701a2030c3748e430a7a36e60ef857f21611ba60ce853f020a41ac8128d590f36155441084331b7118de3748636a47f0c947ec4433870a10ca801c1a3200548be3758e3ca2732234871c7d90579435e1029032a0fb48bc37e4e3381a2030c0ef8d429c63027c8718128933f37046c94977933e39944bb8e330a6614b47184f0d80ea01bc6c983fd1b31393603a806f1e1938c606880c303be01d40378027003604bc7188e4d1c8639bc0a28f0d9a8a0ff469e4e31804e006c09780d10186077c958898f1c62240a755cf9d25693a0e2b485be9c6304947184e6f80ea01c40378d5307fa352a726c07500e2105c1ff8e8702963af2721c07500de35ac1fe8d629c6739944bb8e33133e034406188e103be125446a852d004e006c09791b89c831d3491e4e339c8239924cfce65133e38cc720c533119d38ce4cf88e10ea225dc36684951eca23526a1c07100de350a713c5630e5537061ff840b1e1936363b7881107b134e689c809e933f399417b8533133d0bde37382f72489267e3a88e6512ee267c91e80711a720ffc03783fd1aa60fcc6d580731b021bfc015801b00523704953820d079e35d426c82251a8a36340a2836f1ad537060378d3907fa01cc1ff8d810ea2009c00d8e831b82084c296812f1cde24ba6e0c07100de354c0398d8112720b1c34a83671b4534e603a807300de01e46bd8db5045a3aac6c44d3780ea01bc69b8f45082e36ca69bc3ff07fa37024cfce65125234dc0398071004e006c372852d131e240c0978125133e389a69bc07300e201bc013801b0dca14b4922898f120604bc092899f1c9a34e411b814b1c860dbc719499f920601bc00d80290426268c953899f041a081469b822f1c813ed609284ce9d7701d403883ff1d0a052c75d4ed58dca3ed275cc2a721ad3ad61c0907c9d4301d4039806f07f610546bd4e8b80ea01c42854e8391ee084c48a4e71a4460af271ace711c7a38d2738c8e1119e38f428988d89aff0354068807500e235fc2d5497792ee399637287029cab1b9471ec07500e212ac2854e359c6a146c28b899a9c6b2734290898e9b431d4443e4d8b926a084c5014d7f8966142a6b9cd97029a35226a1c9891a8634ec038806f1ad305146a44d4380e226240378d60931326240a581511c51262671a81471ccd25de6b989770a6626246a147c18f8208526a8c027003604ba4c4c0d501a216ac29684ef0d9a35a447587011aa23edc03a80730056006c1e58d7f1b163afc75c8eb51d423b5430b898f13464a9c4c44d8b80ea01c40a58e83256135fe03a806f1aca36f46d78da707ee4ac26b4c0d501a216ac36680c303be1d4471f4d5185ee362a6a1c52d0dca)))) (q (q (ReplayFast.packedGroup 6 0x135c2888105066600ac00d88ef1a660f3c46c90250f46217474f8e771f7211fc2c6888d0aca129495e4e9f8da61b5c95388e89cef0fc426b813b028a23bc69988d90056006c1e79079116e06741b883990a220414199807500e63ee44468893111620ec40e8f551c8623d47e087270cca120413d92b5200223a407486130839390e03a80710dd61664953850f24c6128c46d8565098d34ce969813a8dd31c9c7ab8fb886e304ec1b881450dd203c40ce905486e30ccc1ff83f109ae3c346998e431e8600ac00d83711cee4adc1e54e779e863d92699cfd706660ff41ff83f11e86135c0378e771a66076c74f4fd78666135c09d8f0d02423f5c8b384d507e23d0c7ef8e7787fe390a1b8c3711ced4b4e09091669faf0fc47a183ff0056026c969801b079611847eb8e430b9a3d727ebc3f11fad4b4e1f8802b00360f2c2c0802b003611a41e552d18ece1bf2967c66f25693fc60ce8ff0a59b16042355055839a06740829054a45319b41b39228a58f186c6c052bd9076131a26bc4d70665449e7b283ca9fe303bc8004f2f8e8e1c82786c06f1e5e3c346ca4f358f720732797c333080a0ffc7904f01833a3bb608290248fab06840e645cb83564092199c33300ea172c3ea4db392760f2a2e5c3331b66172c7764d1f8afe34f22e5cd1f0b953bfe77f840b08223cfa77fcf2f082e3cd22e5c0751cb20dbc73b85cb06de431c73b4e9fa24e39da68fc3f100ea3d0c68f4db3866636cc03a80731d3e08bc75e4eed80ea01cc7808eed04563bfa780c33300ea01cc20b8f0104563bc2780c0751e0136ce6d986e90666105c205813b02a203a401f812107e201d4015801b1fe204140ce81cd0f721e548dc8129097a0f2c79a46e98b5a1ba27f8c07500e23a1a6d9c33300ea4af479f4db18ae611a268fcd1f082234a26c4c57b23410cce03a806f0276364c1998d631b1236bc2d6806f00ea01c46a5819d020a0514812879d0f7203c40e64d8980de01d40388d4b0276364c1998d63033a04140a290250f3a1ee46d780f1039a1ba62db86e89a630114071809e866701d403780711a9604146d88daf1cee0d6c037807500e2352c1b48d9d035201cc6bd836f1b1209ac163813d0f421fdc199872301e636cc3af88a9011635540be8d309b6701bc03a8cdb01aa034423a84711b6636b42d5854d1fe148a639183569b6301d403792c7245236c2963c07500de22046d752bf8afe22e23d7c1290f2a1eba83cc02b003615dc83c522980de01d42e685cb245138c602280e31c6134f625584e2827704ec69e807500de3a846d28daf081236d2750ce7f1d413f6e03a80730dde18d273fc3fd1fb534fe2c084e29a7b34fc208840b1a7a39fa7f8d1a11fbd3bae377850e9cc71bac47a4d3f80ea04ec69e80731dd608bc09d8d3d00ea3cd269ec13b07f20ffc2028f388c6f163442e87a2827704ec013801b1fe218da265c83b099518de69e86371cc634fa6a2c8131043208421a4d3f80de34fa69ec63700de0ffc1fe8d448c6f01d403786371a794ade26a8720a5571e3c41b849ca4d721742c646378c6e04ea3b4c7690df9485603a80710d761ad42874fd78e421c0429e4d238d7e1ae4287413b8276160c1674cdf8df23f5c15f44d780ea01bc0f48f9109ae0fec6de41e9880607a226bc07500de3e446df41e987fe10147a3413b83d204ec26b8cdf24d60fc41ff83f90806485469191a0a42b485479b4d239e86348a935c4d719be01d472c4cdf89ae04ec0f483f100ea01bc66f8db11b5e101c6d2875300de01d490a922999b61c8266fc06f07e248a466f8dbb07e636a490a91a0a45301bc1f883fb07ea369c3a99228a48b22ac8205229a42a01bc66e8720a42b00ac00d84db20f315e41e549ed895627b20e8c14d033a07427a1c02b00361b4436783ce9e63009c00d86d1025d3a160b9929a9cbf159490a44d783d2135c09d4d7fa45240da31bc4d91aa1135e2948d50827704ec922813b09ae35fc5018977140e190431b81e900de397c7504d7f8c6e135c09d81e91d0a25dc503806f1cbe35fc750cdab07e636f2742c3ff1d0918de31b813b12ee281c75d8a030c823a8231bcd5103d1135e09d8977140e01d4037863709ae273428c8f431e6236c27a1c97707e214f226bc4d70276491279ec325126a253c37992aa89af07a479e84d70da225dc03a806f2162364a79ec63700ea01bc79e8db11b4a10347504f3d8c6e01d47a18f319e62102c79e4f4388323a8272fc3f120f118de09d8977140e0fc472f89cd0a3214f44bb8a0700ea3d0c31b86411405397e09d81e912ee281c72f84d9078227fc3238ea09ddf1a7415f4ea1827625dc503922f1c7a243c50586f3208224d444687d92441397e1f8802b00360f2c26c8e5f1c7a1bcc3778d8a9cbf01d40398eef1d423bb272cce59082a105c7a14e599e7a106479f41e983d201d40378d3d9a7a396420b8e5e9aff19046bf41e983d20ffc731524580f22382726c6e50a621d3c7d44d7f8c8e280c96489fe83d301bc7268d3e83cf07a40f386aa827701bc2d686e9027635fc69f4f33902e20547c38789001a40926bfcf330b5a25dc09d83f100ea01bc6bf8cdb1b2636c429e84d72163460c1814f338b5a25dc09d80d501a201d4039807100de144428f85131e66276c50c850d245e38f42d586f3127624f46bf82131af5) (ReplayFast.packedGroup 6 0x1454909d21325e94e26190835ea70f12243495385897605dc2ad5383840a46b29c0c63b0df11a863ef87e110821c6435084cca6ff198c26b537d868e1bb439f52f3a5e613329bdc6cb228d4de6213805708594dde157834506314dd67c285fea2730a9c89c4deb811602346fe8df52662023404587e923da186c6f553738dde1b029b8d32b1f714dbe04c8f5109ba137c1c5812b00714db606c8356a6d71a6c7e053698dd61b029b3c57d078645ea9b2c6c50d8e2c6a9b1c17b0ba54d86191930ca5ef1d1497b535f80ca26ba4d4c065135125960328964a6bb0ca4986535b8d8a1b2c48c535983720d528a5c15f22954d5e01a8023025d45de28a91770df94d561db8d36a6a7049415f51258d9a44929a8c1c503254d3e09286faa69b0c0c685534b8dba0ca4394534982424d1e0af8194a2ef1604446883b22ed4d1642788b30e4d4d0e3a9868ca6834244349533f8e961cea31cc6ef0c713ef67de90e0a67b0c948208fab21c13ebe7d79140872b0e5499dc38b0c1107f60fe81ef0c154c2e98588b0a6733efc3945337876e496a97acfb9111a1f6441d92f4a66b44e437e53018e164c027d2c88d0df13bbe4338761111a3e9477786f8a663177c99849a5934a1332999c6e50a661412998c6e30c614cbe3eb82bca65b050c287532b9d522232994c4a524a94c9e01c82b7110312dc36041e983d222027d6c4a522823eb42635325a3622232991c6bb027e047a990c4b7023d4c7e2c39244a14b1924852531d8046083298dc7530ba941561f39054941f1b34507531981ae077a7cfcf9f0df94c5e8a58fbd20654c5681a90e0915722ac7dc5313864a2f42988c06308d94c3e1dc846ca61b45b47a9442b876e10aa985c88f20814c267d282bea60f1b143648b02a60b06bc06e5303853e4902980c867111a41027a1c6171e854bfe19288889207019448152fd8a26145462852fb911a1bda97cc4cf241e0b0a4c7c065131d4bde370873ea5eb1324979c6a9057d45663879158a5e31c2c36a9146a093412437e52ef8a26145457452eb8a2a145c51d52758af649d293bc52324ed46ee36e91baa19b0684866500d834a40323e5c1a50f953f7e0768fde89af18ec26b529f81de0272752c0ed253d3a6e74d8ea4a497190c925482b873a20aa84bc0e9212d478e23a91e2a38f07048e348a78356229a7bdc0931ef544ae07f912a9c6b144471a4047808e027a950c27f254139fe2028e7ea42f159490b4167834e059a92ec57324b949a63689268a3cf12048f351df8502477a8c8c5632321444e0739112847f09cc11f48ad81e222b2451c03d11450d4e36283528b83158c2e052dd8aea4baa969c57125b907de0fb92d29d4306ec7504d378b0234da1bec75506f9473e14691cea5db0ca4441508b8382422a8b9c57522e5463e2b2918e8143038405043418e960d022a9c1bb0aa539562968e54a4db1d1c9364fb18e8a3ec2975c1730ab94ba60b992e78ab61afc18f511b8a56446a972c08d011e452a144c48f05120372971c70b0f7d4b86385870d13f14b7e29a85cea4cb076c93252dd82e63f5a96dc1ed04354b662c9852f0b9d0d061a09288a5af09fc11052d58066007c10652d385a6087a95ec1ed043d4ade40f92a780220f6293fc6bd0c69498e35f82f08e0f0da4383522d86de39da893c48f03821ce42d5507983ca49fa82ac6eb0966168c2824f918b4645c272cc0ff0ba107a60f48f90910307a46de88811b7d07a60f48e589fdb1bcc27f82f08aa704742a94f7b80de03d47bd4fdf882a16ec24f4fd7895a156a7a2c5eb00713d0e36a8fed0e4d3c3618f83588aaf04742ab8f589d8b013c20485f907493a8624385550b553a7e2f6843f0cb139de07f8d8903bd39be011838b2529390e08682d50285359637786309a67093412e49d784fe087245bc40708b20124073847307024a5c4098815101220c41d1851709311c061c0847321ba1df437fc81507b1190633185fc89af1b5c2ee926f0df110762b5845c87af198c7b043718bba18ec37c888d10d6221438885fc8667238403a80710a2a23bc286858312ed0196032833300e201bc7378d4c86670ccc032807107fe3b12032c33306e20fe41ff840500ca3ce21b8c33300ca01bc75041e78afe138a09dc565094a131a032c37107e2135c199813b024201bc3808065028e079c6b284d507e23d0c8b38fde83cf00ac00d83cf259201cc03781e707ae185c6be43d793ae049448a41e780de36f2032c4d700ca14b478684d700ca1bfc38083710732144403a807111b214c447089770ad2160c28784a3098e20ec43085c480cb22dc380837107e20e6426b851102760414199802b003623bc3628d33079e14f446c8e9f20f23ee44468893111620ec40e8e4311ea1c2c73b92a711d20f5c320841d007e01940d581a92489019603290250f361d6c03a807300e23bcc75f81e70b92128c2874e7791de0fc469984d71e8614f483c870106e21bbc47486410e42173475f4d338e020dc426b85110276041403a807109aa134469988e11e8a223444a87ed10ca170c2e285830356172c2b1850f0f36236c37986eb0f5a45cc46188f502c6231644388c48e03135c78683f11cee16b4380853d09aa48b4181470187e23d0c26b8f0d0056006c380852d224d39de09d814509ae2384298813b028a23841f8819d0732)) (q (ReplayFast.packedGroup 6 0x24e617d88ff29ae536c49c947ba8f64d2a49cc9390c8624f2a6eca07126a492c50154db92fe249c925897aa9b316048839252a9af288c4a0924b143d2456a2991550aea112247fc0711e163b9c73e82c71246249c192894091f7243c47d891f11fe245419291e1116a200c1b081c7117953561098f9aa9a705040e154d1822e142a3e5c1e50f95533e3678d88a99b01c4068835505d5508e0538192a4eb45a406e80a724e94fd625d855aa6771be482094229d730c8c75c52e7845a08dc6bc46198c321aaa015c5e1049a196c015933b02e615d4973831d051e1ce40e090f6a6774fd42f0824d0cb6197c244933b0891532e1949494a7eb1784126865b27ea1a2c929530ba6164b2aa13c31902d61cd219dc0a704c100ae367949f284e09342f0865f0cb61224a628099089200ac19c831d02d619d406e433986720ceaa64c16b0639531e2bd9142a98b029c14e8260a9872a7428d8c449ef310c47bc545d894a1594a2e54c18dde18caa5fc50b22121412a5ec1730abd52ee54d8567150d52e606380c506ad52de2e785d90b3a45a2a5ad4170ded52ce1408356a9630ca41af54a78742529aa57c2f90e0952b6297917ca2471d2489154ab824a0b02a2ed45d113952a69608728990b32142b2856718c53216642856d18d9529e1cf8c2ca94b0e841cf8c248cff1d242bd867f0e75528e2bf84dea9431d541bd549f8aea460a738ce710bfd3d162f48f44a93b20dc3de549b894a4516446888b10923d548a2854691571b54455549982e645cc2d291a6a92f0f9c21354958ad2161c8fb903f1105524e8298498a9231d1c33b868c900b20143bc473d8e8e1cf2a47c7472511523628a85171491483e90784cca9170e841cf8c26a9131d3471b53b3a766323aa43c1210afe52029a9c2a726a552162b48563190d520e0af8190a90314b445c547f8d3621fa384c5330e1146ce8d985bea8fb4bb4a3dcfbf272551e62b48563190551de2b48563186151d62b4856315f551ce80f82bea8e3084c30f541382e6504a4bec97d109951be02c812ea8db04949d6546b9f723d5c39454698a4230e2a33c4b526d1519625a83e1072d4bc636292f0a8c71d3443e5461896a1b02a2fc793102551764238546a8b70e6c24a85131f8b3f1409d5459909620f409d521780ba0652908c1252422485aa2bc57522a951569288608a34f0c7c8d3831aa8a716048aa54518ad615a4576544f90ce22bc393544d90ce22bc39654418bbe5102a25c125242d512633e868ca48f1bbc9235447851a086aa22c3e70859510e28e93b0a8830f9c6b2543f8b061cfaa1bc1c706c9319e6339436a87b144c1cd8495098e116ca1dc829107d465636c919502753e867d08fb8a873049453c5437a86e15ac2b18c5aa86f31742b38c80a86b308c2b58c32a3ef12948fb54318c8650c2a17d42f283950ce28a85190a3a29caa18c64d186d50be28b851b189550b6647851f187550ae6478523152950a615386d90595509e2c094258d9e460a650c5690aca3282a10d42117f5508e36b8b20a5df4bbc5748b150a262c0a977d42325de147c56f542395c6146457e54218a3e2f72a0fc5690aca3012a0ecaa314f2144c54948cf80ca233a012c095004a50327d6c5651f59506ea038318a833158c64254178daa1b6436b8b84a82b121c244939aa827500c18d941183660642824c6c52091503e2b5856315dd503618d831d012e501aa05c095012e0c72a04c0c10196077c8855407856a0adc01c5129812a44a28e6c091239907fe2f281fea80b15ac2b18a7ea80706440ca80f703bd457644b915ca8030e5c01c53ff82523fec0e653fd8e960cf439f53fb8d9e3cba9fcc6d524554fde9618728a7c315fc25593e0a7eb1b3c7b253f382be152a9f8c2af068e0c6a9f7c5df0c194e6e3a2939a8b6316c434b86a324554fb67b0888d0d4e438a738c69d1ce14fae331889ea7d34cac37e53e7912e3d4a9f2d223235931a62b5856318d14f8e29690b8a7c314b426e53dfa7be159c2b18c74a7bf32842b58c6ca7bb1bc42f586c0a7b72bc42b38b06a7b301e40ae52658eaa49922d8c6c50b614f5e9eb85630ad631ba8a3c6c5228d4f5e63b856719454f5624a85bca7a731c42b38c9ca7a31d1c7b251578d8a455a9e7c6bd06314dee8218fb8a6130abc93445b980c20f322d8d37b0ec21a7498445af865216c42dc85af06c24b0444145b186523d4c9ae888b0b623d5444153cd8ae212b49e5c06300be138a8a2cfd902be45124e1c6cb13854f2636588668ecf1d9c37c53c7873234da9e2c3291d714e7e149939ea47748ec4384fdd8b023f729e1c85b1031132609284c8a78304949b853bf8cc60e848f953bd8a260e7c26353bb8af6173a9dcc58123054ede34e82bca76b15942b48b0698cf15942b6856918cd4ece2b2856919454ec60929212a75f1ae435e8630a4871b2c92152a181fa4a829d6d211099d4eae0e29162a05f177436b902ea7530a9c36f86aaa33b183c30583c523394e9e1908fd4a74b1c2c36a937aa0c7418c34a53a38bb6080430551f38d9247ca89cd1391ea54e3e0b9938ea7430a4c7b3539f838a0d929cec5191ea54e6e370873aa73314ec38153818dae4e029cbc2930d214e5628a937aa7270a9c15e52e98aea4ba29c8c74d0d194e3e2ad938d8d621c824e1c9c30e314e2e149825ca5eb) (q (ReplayFast.packedGroup 6 0x39eaac1c5871105560602b8084aafb024c04c846aaaeb025404c855eaae304fc178556baa16220249cc095012603040658938aa771afc8c055278cf61a42a07c6b70d72047a054c0a908d1009604a80970196033487b8024a7b7503c9ed551d8bc60ecc3044d699ad22fb42b68bf8896b15d425a55058d7a1ad417754eb8f5a1dc2a1ac62b0d8144c60ed9130a6bf07041aa44b5896a157c2eb81bb01b93c6ea1a85690ada309a48ac6f10c6923ee78d88fb11ff0f0488048fb8d9e362447d8f4104123c6c92d83c70766177c2bf95392a76502447f84d91fb653f247fc195032e06bc0ef82a12a3923ee3678d89005623ec30782012a7223fc9af85e1047a245247fc8fb0c1e0824a9c8f1b2812082c2bf8f5109c604aca93803891f71b3c6c4802b2a7223ec47f8303299923fea9c8f1b281254ec2bf83b328620f1c0158039025606540b88115060623fc06d84492ad523fe9ac821d05d523eea9c8f1b281250c401582fb06a2087c47d89a900ca541447f48fbaa7253ac47d8690a9d715fc36783b3078e54eca188039025606540cb81af2a7239daa18c5e50412182a78dcf1b2a3a551478dd5392a763c6c8ad95752ae2098298cc0c726313c6ea9d9539060600ac8ad86cf04163624abe8261047a14f410085e10c1228841e5837f07123c6ca7592ef284250c4a16557f835e3d62abed5392ae955ee0cb8193021e4742abcc2550d2555de1168f0aaaeb0954a99552daa5a3082ab9c1b3031d55c6a7f86550d2155be2f08a20aadb00e40b7940ca8c31bcca304b0795fa04ec583556b91f64662ab4c20b22b55166a2c9328a6730c9499c9032aacf148c62e55658bb2173c0ec81d51ef9558e33a865aaac3164c8b84d698aca159c5f54989931235846b48d3aa07740ec1af555f85525542aaec70d0e1e2f12aadc3b3095e138aaacc66f0cb5544e0d9951303bd555eaab8c8d0ad6318aaabc5690ada31d282cd059191e15b463b4e2d813238b2aaac5ab1d42554e0e0831aaaa30c94186554f8ad21712aa6c5690ad62faaaa5d50b24cd4fd60b893f4a4cf12cc9335549a1561572aa3c27d0506196aaa2c5e11e8219bcaa1c2550cb5550637994d8aa2f06dc08a81429c77018c3044e2d871600e26a7cd4f173e14645da4d4f8a2a545a6a0cd4f1c7635040a58e2caa7f084c645553da04a003440f4e6b853e09926b3c515149d353e6b38d4f02a239aa6b3c145028e359aa9dd50d2a731d54a9bc29f0d2954d61c98448aa67178448a47db8fb60af22a0c7ed110a150418653078d964c1aa98c28b043954be24583ee82d305a40c881b1023d453636e914caa5b2f641918b86aa570c941b055299f7e40caa86c5e12a1a1822791cf230e4a3c9aa93c5e30c11408e9c99023229954960b6855aaa4705cc93491a6aa432d1c5a5851516a1547e29e9256aa3b19bc34854f38de2542c3604b43a9e62d0aa8dc32516494aa601f807a92ab25546b892a91d85546625684b4aa2f147c5cd548598020c945dc53b3a90a4ecaa8ac2f102321b02a89c0c7018a0d52a88c3fd082e364aa72c4e709de3e02440c6f311014b9e97394e4aa170ac4a8554cd80e6034ca66550f89ee13ac3604d87896612d24aac9551b0d54368ad82590c0e245648a865aaa170acc01c5509851a0872a83d50714de148c61955078a3a1454539546b8daa51aa374c6d50dd151a60e3856b28d153a6a74940296872e5c1978b42a8d312542e2542fa85e5074a348c8caa0b190c4d154e782e2157aa71c287037a0d5282cc5690ad6319250fc6c929cd255611882251af123ee33789150caa092c1238097047a00ac2f094e30c16095412c94632a0a182c10086090d9e36243328a1f11f6494482c821d12a9287e10e8a1f24a20c0c9739059a13e1a5438e90590325255618192e691f723eca6f8fbd12b6190c4aa5505843a18241818efd1dce53ac210822b1b31540e37984b705661b02a71c91529c6456c3a6950184aa1a52a72cd991dfa08ac77354e38d9e19bc48a86550496091c2f094e30afe1c8434586090c16018c1d9825925260874a7254fd8afe3d4401c812b09bd5396042830325ce53aaa71c6cf1b1219bc48a865500561784304860b04b2018c1e5838906fe0954100823d0a7a538ca10942d25de5394a18d4311f7a2f2c5dc8513174950c6a188fbd0a3214545cf54e586065392a71c06307960dfc12a83031e37384477d8f1b1e3e0394228847129c553ee2c1930aa85b53f4a7d942ca9ff02cc91a51598d964562a10d42117ce30042898c12a843508428c851517c153f662c8c9b0a2632eaa7dc5190a2a3132a7cc3250615361e76992a91b0d53de030812ea9eb2e341978b38a9e70ca41928b32a9e305048c554ef9816161c60954ed8fce22c2089c11102261b02a75cf1d29ca0e1478b52e7a5ce3b4c1178d86a9d306d40c854e78ada4562a72cf1d1e2e3bf47098f2108f2039422894e3886a2014051535f92064d7c03289651f7a2512a6cc30305d912d62ba8558872f12d41cb4fbda0660c947de493983be063a48ac66500561784367865f01321224a6786090c160e2c0318201041219bc33a821d122a536422485750e421a2c1308939014e00e406e8171097616942ad493981a20d5447d893906065332a70c6431405537e4bf94db8c8625ea50fca230c86287aa6bd21f2081) (ReplayFast.packedGroup 6 0x4140ce93fea71315fc9c451958a2a4652ae1c06109b9570619782ab061556fe2f39558ab7b19bc89955bb8e3e06425cacf050c2e3b625a0cc1f172a0cbc5a055b9833e03c43c755b7847a057c184831d177156d636f821311c140d67a6832320693b267648ecd1dfa08947734ec99d9208cc1148ed29d933b241168ec2a8ff161c7aa884728fe1c9aad9c57d09c94b061ce8640a49f4b0492745378e9e14dc7d455b1808201ea6b9cd7302ae052c73d55af8442087416e8fe0ab5b042c0b155ab8d0a093c32d55a9890e155494655a78a7e5696243928cab470e3c1e655a1870a11e41ed559f807a01eaacdc01f2b350c36155830cab3b023c0468decab3700d41e65099833a566484c8134ab3305146e8480f901e1e0aacbc0fb0362077a86ac0f121a907d60fa828504354116086904502855656a0181b10321548e029812ea9d703ec0ef50ef87f643ba9e1d3c30cd516f624184770b795386220913ca9bb0a3411053ed8ab6157c243838b06725032738d3ed0d3239c29f6d3ed0df15266238849a8e131b9438446358bd20fac31a487b90f63f02a1fc487089121562c681630f5a2152a09c57d08d94e267a884dca70f4e1c3398658867f0cfc1ba537b888e15629adc29f29414c2e84892531a6e02cc1dc826503de00e297ac0631c59408e36e9022a59f186c30a8f169f4f1b747d38882a01306cc8045289807e041c074816329d601ea762c44d1d8949c60d58eeca08711fc94b4fd788e64a5a7dfc479070a0f627d2c1070336058a7a1c5b50342425a79ec36d0e413abe0d5813c9cf313141d14e738bc2196a731d3a70d25281e50387fc944719c432d4a198ae23f5a505cee3058e3c22472c321287d183630688e493ef1dd403d495b8bce458249ec1730d7e0c6a466c56925e91b4e50582f481ab1b9421586d301aa148ca9c88cd0dd610ac36980d50a46144437982cf0b0623d446188bd06524b14a3e823324890356a9c842b123e03540e388ee8c333efc81b40d5aa72247c35c80d501a21bac51186190b0616ac3799499127a256c97692c12a55231623b81c90f091b4ea9c88c5123e1b4c4bb80d301a2186427786f30dd624f4511835706520bec78446d3918a160c37286198da61bcc37786eb059e26a450c852b0c31247e372897e918b54e4013801b0dea247c2c188c5119a259437982cf0a560bf40978e32918b247c21588c513ee236c2c38e6293ef1bcc369842b1f72225c40186f52a720344061807300de071c0ef836505fa35841158e9c918b15d4369842b1f7222343f6891f0b061adc2ad815f1ce6071c4fb86b70dd63a4446288f49ce7247c3698fb9112e200c1b083210b061d0435b85831d221b4c7dc889710060d84739935d06462582739c6b70b063a443798941064a248a72ec2ab24e1391e2b588668b87225c401889510ca07242e18d4381e60d9248fc6f30856247ca9c8e4700ca030c06881df0dea01cc013801b05fa39e46a1812f0dde39740e392b112f614ac4f2c9e51dc5397675784ef1d59391e48f9539119a22ac19489f78de6230a48fc6f52a721bcc17e891f1c66398a48fc6eb0036009c09781210da610aca9c8fb9111a1f6435a86b901a2247c4fb95231c8d394e2ba94129c9705cc18d49f7930623d44fb8fb9038e158c8214e47a06e25826c5c4310cb1282e19088aa940f1fb44ff4a03a6fe23924ffc2a9061927be15582ca93cb186c7a149cd82be221a4ddcf850c81266e0e289198ad214549bd4619923224f4153842b1446276c9ad807500e6009c00d88ef025e04944cd861922e627ba30cc1250e16161ca2584a51c96397430c8838933724f451180d301a201d4039895b06b240dc19787d71c8e394c7aa861b23c125ce375807500e212cc2d1850e929f01cc03886bd0d6a0bc249acd790c36364a487c533059d10ae2158a0700ca518c4cd48e185560c8c165461f840208f412e442ba59e280c36b94e11f4a10ac30f86712605187e2158671259e538450186d70dea1be444b880312e61d1c039868f0526187c17d94dc8c3f4e24944442ba59e280c36b94e100e601c450586f911163d5421589ff0c3e160c98592450cca0c84981897325da3cf230fd2cf14061774a7086d70df2224c43b86f500e623846c594dd0602187c3aa829f1f952386032899b059e14ac4e6807100ea23848c584b313ca4d3c487442ba59e538450186d70df2224c3e3883b0fb201944cd807500e601c4037842b13761784304860b07320eec10089cd0ada24d416795950a2239cc2638d8b0946462a49ac6cf1416035406885830b564c2c922866523321534acb893524ce243c1579033129d565e3678329230625caacad2cf29c201d403882cf11c2144426384cf0946051c8c58d8b04714b3e03a8073259d564e8b0824d279d56461dd925aab1f1a2c132529f808a4a7a752c4731d493c060a28f00a59b02cc96654bd8aea52f27bdc1c11ef5011e0728046aac315bcab053f58aea4fd2aaec70b2ab94d9636593649cdf0e4c737503d8d8a40f21b8c6c706e11d8e03487629eff02347bf4f3380d23ccaac6c40b008601ea710c14b1d4a0ffc7c38137002a0014710558b811a400aac4c0551fa5561e2b38760a4e715dc939516f80a6020a8b6d16d0df1441633e916e8b3b167488255858506476aa39d4732a55393e7278d97028e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e8619093a0a8e7200c82b4a11812e56fc5084fab9ea63eac7a6541d8a6a45f2a06c6d51fd5284650890f4a49f493c976537d8776446a9bcc7470d194cae06780cb01320254aa440258062007401247818af61e02753cea7029639d2885c2a928e543d606590f50d9a418488592189d8308bc11b82351d8143d604b8cc921ea2852885ce77221549fe35c927ea61737242fc8dd4a1eb18fcadf8a1c9adf025c04a90f49adb35bc6b652838a5a0f3a898c4ab0a52142a892c4d9079d438e40a83da9d17206cadc4d29819e032c72685aa91d71b8c4754d098c920814995904099af00dc01a82b899a7095c140831f03720372668c717199f1924ae54ccd807205dca064ccb8bc200d412682b722c2439418f848902ee1122664c09701324392663c5a321792a5619294a92a552a461928a072a551b0e67086c31a55166e2cd8b0293a3104420b84051a4257dc69347818a5e448a361c3ff1a51166e1d08af68a8f21ac261d0e30d4e180225fc6631ce110a6082813887c713fc21443718db247bc9c942bb8c020a5e35382bc8247274415d81531a120aec4e881230a3a148c0aa815302420a5c36184c30d9e1b44644820515f90a5e28882bb13a2048c28e8e8b0a4a148c0aa81530292577409086cd0da23354664830305fe06c414b84bf186610a409f86d115fa1b3c644820507ce0f841f18c8b26161b5c2ee83d718b90a5e36682bb02aa3354181836f13a2048c28e852302a6048436786d1097e322457e82050f01048e0aa81530292048436686d10a8e579458181230b360a5c1b84781999e018c106803703de494c1e843718e3e0dc40cb429786b61b443668b030d9e324c10286c319aa333c1b4836f19ae0a5c0be8259199656dc668429799a609b466380e5013a0a5c3c046c3a13e34322cdc6cd060633f4682959719a9151e09084c38d9a57f425fc1db22620dc68568ccc8577274415d86cd02421444aee86d11526131425f84c31476151c551941d0d9e2aa410288ef0d5a1ac49bc8aad0bba180443488730fc240cc52c86c32bc6166c2828a9106064a441b84a918d5e2a44243848f0cb12a460eb86b306e2037412892828b371acc36683e31a360c0c94181d704a203722a3c6cd14761b3c554820511de1c7c38d85470b2f07542cd45478e3e1c6c2cb8371224a076c2ec43718d9e1b4468a8d0b25aa018c106803707a24c2c1e742bb93a2144436786b30d9a1b4415d8a3125d628dc51a84c5097e130c28c95f9145a28f4a4686d50b06164c5199379147241049228371111a45144248a29060e151a15dc9d12b764df428895dd0da2081438f82bb07322a54548937914de147cab29552952b1abc35986d10dae4e047f4888b05523d545279161049a19943388319152a0c848f042bb8da20814aac8a910dae0aec3548fe8aab3144436886af26f229bc28f8a8d2bf22a54aec9559149d4df628c84bf098a56ec4e886af2bfe4df415d95d914ee292caacc24d2ab157feadd89d12bfe12fc262851105764de4aef55ff8a22274438f917d0d9a076cafec3031a3557ee9e183dcab77274428881210e3e1b3c35986d1151e12fc2618515153e57e45559041111a2124a4685830b26491454c91450a8e29540af83250322076c533548d8e3e1c6c2e7537d8a221b44a8395f914f51b0e42386cd0d9e2aa42ee871b0d8656ec959815f15361c3443f91f72752160c558937d291957e638f91228ba7076c2e94337849a0cda15dc5dd0dae1be41b8888d057621ac30055f780c6420aafac77b1a6157ce40888069edb3db47df4d3981ce3efc2288d38abe306a477655ef8bba481aaf6c0ff04c957ae076958c8b37166c2e945978e3e1c6c2cb85ceaac71abcab1516d8db245b2af4cc4725fa30d2af3c0970132197aab2ce8b0e3e1c6cab250838d9e1b4484155e58d9a145c0928b14abc71ab435881b503621422af0cc8b0a462a42aefc5150a3a2a82aeec1210e3e44a2745c6ad0d623a2a4ead5850d19274628889d113aa18fc324864b2bba57849bcc6ad0d5e0f9c31886b10a0a123c28581bf0e3619ecaef9378abc31b345568125163d57763669439a8722ba24eac51113a21b3c36689d50a36146455449d58a22274436786cd13aa2c6c0928aa893ab14444e886cf0a2a14744ea8a750a22274428e86430d9e0f9c55349d58d9e29d428889d4a6f301c4090871f225203724eac71f0d9e1c6c21693791eee176454f49d18d9e1abc356871b0d9a1b4435895e313aa324c4e886430c9a324461a95dd2bc1578e35786ad0e361b3436886b10c7e19243258c9713b6277c61c83e72bc3142c3188505037e123c33d80dd2bbf1a5407e842cabbb1b3c3688c3507ce3242aedc5e70cb5576610294d6a8e31b7ca3855d78ce24e42aead4dd25ae1a3aae9cee71cfa0b1c78555d18bce1a0432d55cf86463d341af938b847a4e2aae3c70f1ecd3eee3688fbaa1bf0aa486f5553aaa61464ae352fba3624beaae6c249063d434601090d0ab87570c45c55cb840a39c2ae4c57d07821372ae3c4dd151955aeab58038ab0b123cac255538a3212ac54652dd88824b7276bc32f0db2190c4f791f920813b2e0dd95529d8f12cca9a49ef842627ba724cec71c9235d2763cec70456089c7654ec79d8e08c476b5125a24a0c0a0e7c5b7039d571636885710e414b2e2c392caa7ff) (ReplayFast.packedGroup 6 0xc0c68a4cf384aa56fc8f58d11045e34aa538c25b053e29c2678c71b0d1933a6674849a99d711346ae8ce9904220ba673cce901d20384681825b19cd33a63618ce919ba0a7c67a8cf319d6341c6ac8cf099d71b3414f8d4d0d9e018c10681ed19ba0a7c6ab88a319d608bc67c4cf7853e33ca674cce919eb0a7c12d8cf38d9a4d32674c29f1aa6010c1cc8cdd0e3e11b46ad8cf519d2102c12a8d5719b601ec3bb8837115a33dc686848f1aba33cc22485550325357622694989ab7337414f86c30d9a4d346acc8a31aaf1b440a891d11a49354e3668d4d86063412694c725185d3436357865a94e329c46864cdd99ba0a7c36683030d9e4b546858d27853e1b3418182351a353496366830319f53486076910e99c3048c67d4cdd853e0a8400f8ba28fab1eec3ea4ba39eea3352538c6cd046a4d324e8d05309351b0e15083f10d8633844e88d2b1a42349c2028d5519b927466928a7119c21b0c1f8871f0d9e1c6c368868d19ba34844e883c9174634a26a5c303230134963618d2a99c31b3414f830319c2104468d4ce1853e29c466ac6cd0606335266dc0370046482266cc77b01c23e3a538c3f11a951b0e1f886c30812102c6a58ce08d870fc453887f90d862e8c692841719b12e8e02e90828d871b0c1fe841719b529c638d868d07e21c7c36786d117460f245388d2988d219541314ba387e2349420b8d4b19b129c638f86cf0da20f24031846914370e2c1e749a7a0023ccc4d0c01507b1264e4c98ecd1dce089c6cc4993932608bc1148d7093273b0c11a8d7893174b5c0fa95be91530c7c0dc831890873a6c6af8d6a8ef31de474b822f1ab51de611a82291ab9171e35e86531e19134619283291659124e2d5932b01b90fd672483f51d8235b2200c3292a350fe65b58bbb0646300a1face49046608d41148d7685eb551c33a868e82c31d340b088a083ef1c2c3878ba682c339340b0419995c640dc5cf416183ee440428881610e9a1a3433786730cca1a5414990630b065234aeb86cd0dca14b427384f10e0a0664694912723b656bca298c6705ea30dc6198c3b14de1b6c39388b310ca134217acc6705ea0fd41fc8c2f0742314a1fcc40107420fe45364401987e30a462786db0e4e22bc459884910ca46d499443f9a94a0e8461586db0e4e22bc41d944b15b90fd6a458c4685eb0fe4200849305ea1c9a0ccc52d03ee440428881610e9a1a3433786650b06575c37a8fa31e36066487a89a71362264c4d0898b0db60e843318727236222ba0fbce4d291a1d34346867320c61a546c191db073214440b0866f0cca0a4c2c195d707ea1b948159127037e14b40fb83f905ea124c39388b308022194619947709a316fc0e3935b17b9124e6268c3b188a4ecc09d883b10c216fc0e3935b17d10bd617a8c4d187631149d98c5702761b7c41d8b5310c20bdc2df81c717d10bd636d86dd186e31045a7813b05ee0bd4157884317ca51cc5d14401915e20ec09d8c3d28ee133c0928ae087f329dc5378a7b14e21b6c3938a1b02750fd66c181998e9a1a343398695291a169484841618e9a1a541fc8d630e9a1a3483186950cde171c24983f507f205840cc840507fa10040e081bb1b3e355c29681f71afa185c13b82c71f1a1e843d187c3103641e410a8d85002e19541ef84791b6d10063a6868d0b8e124c34a83f507f2360c339948d21210586200874d0b8e124c0b0840507fa35320b0c4010e9a171c249816107fe354a200c74d0d2a171c24984f107e90666a46874d0d1a1a542e3849307ea0fe46c1816107fe06646d182a121e506663a685c7092605841ff8d990e9a1a54346866f0b8e124c1fa948d0ce6418c1fc8d8323b605841ff8d6b01e211cc2688d81115255646ac4161a91a1d34346867320c61a5433785c709260fd41fc8d8323b636f475f8f2108023df48798199037e06ec7968e891d2a0584711825b1d9e089c2688ef282c3052c074803d013a042c3be87790efe1e743d587bb202241dc0b044018e9a0a8434a43f98e9a171c2498d7b1cfe100479c83f91b7910061ff83f31b550fd60f480fd0106015c1fa840107ee0ff479b43f59b3a3ce41fa8f469b3b0fcc1fd8f3a8b8f13b427e8fa88927171ca46874d0d1a19cc34a8d7b03d236d477f8d83092642426c1c01d0062332494144938b8e3cfc6bd8db51dfe07a43a6868d0cde418c34a81bf038206d40dd8e871d263c5c26884931de1134636681f709a256ba249c0ed03323cac75e814b0216023413b82c720b61d8c3ce84931e6935ee3a68d4b0d29171e3a686951a96171a6b1c0fd1aab015c0414d4b81fa021a2e3d48d0e9a1a3433990630d2a28448ed866f2bae07a495d8daf1ac610246d285c71c9a03c42d59127037e06ec2968d9d1a9635540fb810b1af652a416384711f1a36b43cd86550f5a43e46c145c78e9a575c34a868d20c619cc3378daf291a476c6b185c72aa655660dd9090aaa71f3c22086510a5a552651083c88b8f03c426a85c708c207dc6d68d7b08e215d4a54c5ab224e06fc0dd8d9d1a9622a46aa52bb8e9a1a3483186950cde1b3477f84170e4213540fb92ba88c311842a695a483ef47ac8ad81f70446008401b83ce83ef1b343738705043a07dc01090e6a91b3934aeb80d512ee160c215807500e201944d785870a1e12cc4ca4a11999228429b9c4ab26e5)) (q (ReplayFast.packedGroup 6 0x545417490991b85411e13c8de3091237642468dd7070a123c6ef82711b9a09dc6e980bd02060c1418b8dc50a86059c3d98825086d1a1e13c86871bc540469cd83009ffb20dc6b04fd79a5a10542d98db71b9e378474b8fd72b62372411791eb1b953f5e23a8e972219388e0d08e229f1f11dc6ed4e679b6a373a004c1a9029600247338eff9d2e224677f807a801306a40348e97000600240028041026a37243d1879d23d6206c30888911bae18b46f18f7d88ee09ec3c44f7787b61d6e40a8831115913f642e881b1baa10bc7eb8dd6885f0fc42dd8e97085e377c23a81a1094312642258f6b1ed110be1c883f10b76144474b8de1085e358425084770896378c3288f690eb615446e4805500ea338c27e954b1f02473c7604f6f9d2e376438f8471093134ae246800f050634ac6d24f6b8a7e163233ec28f00de003c07e83671a560d5c33e80dc9e7f03a40ab807a9e6709d41204f2d8466372278dcf3307b108a66f0822907220e246ea8ddb08ce1c7c2048a6c8453122c0278dc72a5e13b427f8ddd1b8608a46e5862d1bc637845088f1b1bb63cae23b8f2a9e37003c133826f1e353cae0ce80691d2e16ec2098dad093d3c6e6d28dce84533784114822d1b923dbc6e74eff882e3782779c14d1bb91f066e587c11de33b146964e9781da03c474b4ecf9b963b161178de09033023c04888189d7f0fcc8764d7b87e210946f090bf1ba9003e6bd8dcb1d7e34b46f0800f1bc235ec760c22d1b953afe6f08d7b1d7b08bc6e54ead8bce19543194e9b8caa3762075c0ef01d63a5e6e3804f1a593a566ab8dd29af735ec6e180c501ae3a546968f750042356c10d4e959af6370c06b8dd11cfe0b6c96d4d7b9d2e35ec74a4e97818a035c10d802103da3dd473f8d2c9af735ec0628217026237841938dcf0466430c6e44d7b818a035c6bd821c9d2b378469680d7046a08dc6e48dcf23d20954adf4e7f9cfe3722743c0111b9a0f7c30891ec9afb08dc6964427858a086a193c0fd04fe08747ba86f11b86013c6e38e871bc200ec02a805726164fbc6e882d71ba637546f08ddb0812013c6e380f100d203f413f8087064e108c6eb8473070235f440988151012367c1d28dcd253a1c7a193cddb1b8e378450880731bba109c2dd814d0c5a0f9454f88e71bc603742e8847703760c9c6e24e93846a37246e882db1fe5343607f878a86df11cc4188815252d013e1b78dd71bc2427c6e4804f1bb50dbe3e08de101f6374484f80871b92108c1198dcf25420dbc16e91188f83372c6f08d4d001f34346e7400d801a003c3e047658c220fc41f38dd700da1d92744c26704fe0a046e58dd303ca0b1c10a879f1f193a1e0ce819f1b860b946e94e7f846a378268bcddb08e611d468b8dd69ccf3ff48364e618296050c6e14e5b8516338c019811b1cb61b0444086ef0445396e019828b0c4a355c1114e4987ba38962028de09c4711d47b54db79a5a36d611b8de09b5f189c3604dad906220b43ce953c9b4b01bc07e80dc9b47067c136881e9b3f023c13987889b3b374416d8dca9b0b41c48e14d839ba20b6c6e14d7d87b638bc30886171bc6372ca848d7b80423dd26bbc0f307e620c46ae4d7187e6375402b83f1010935b630b8de09ac711dc6f1487981fa373c3adc2331bc1193e0d98e76809f08d41198d2d1b9e37446b18ddd1ee637548548dc9009e193c1c08d5f08e601b4671836f1cee06bc0d88dc51b86023408583d9102620243ad8ec503c620666ec86551b99193e6b18ddd1ee637541c08d5f1bc634543098e2f1b9e206485488792616193c37a90651ba1358e07d83d50a22358c21380869ac7015c7bb4d6181e6127a6afc3ff07f60fcc6968ddd1ee637526adc2db1ba1356624083dc8fa709d43e94d5785ae37426a9c4211aa935361168de09a5728446f04d2788e6376a692c85b1069345e27f8dde9a2b09bc30983fd08e657ea2e3c28f0e72171a688cde11a1b08a48548dc89a17186c1c0848107bd341e3f789fe9a0b426c2874d03814e065a67ed42f2a0e50cc546c5250a3e2a3267dc51d0a46322267bcbb90a2e2f2a5ebd31318312e165fe8325176d2d065a08bd706462e1267acb8118360c8c5e94b3f99ea2cfc1978b9299eb0ca41928b2e96632d041948325166113ce27984e90d8133ce7568d61029e399a5a1cb432a592e467a98b80967b2cf41978b9099df053c0aa81571c492e8e2d28ba299cf16cc01f84751a41338628186c099bb16042364cdbaa16460266ac1410de614225d1c5752a492bce72d8d908e3f1c7c73084531bb51c7e22c844d1bb107e601b81f90c160f42193c0f100d205342dd8413093e20c441688330f3a207c3dd9011064e0742361c29f0d863354366829f0606336c5d1871f0d9e1b4414f8d0519f642a46858cdd1a323dcc8568cef19ea346c68b846d0bf2116462f8a83024a2bca66ecce119b73374368952297471b0c14f8cd519ba1b44a91829f038a1b0c38f82a1208e2e8a538c4730b760fec24f46c39a4e1b0c538829f19de33cc5388cf704aa336c367920519ce33741508299053e340c67e845919eb1b3467a4cfd81da1b34368911101421e0c18191d119f9340e07686cf0d9a1b4403183d1089644440508783060653dc67ecd25106e051c24d8cfd08de1e2a67cc0e1222133be366830319dd33ce6798cf699eb) (q (ReplayFast.packedGroup 6 0x375c05b8027005a003c1418e25027a03746d280ff1a5a371c6ed814b08e6400a09ec2291bc604646e181a3011a001c6eb8069016e11bc244878f1bb2376c40d838504f20f6209acdcf01d604646e181a3016e023403487070f1e21743c3901d026a372c09e8dd1058e374c162842f0452378c0af940f006a007c013802d001e338c2e38ddf053a373427e81351b96079408c8dc3034602dc00787230b1e0914182834f06d2371c2db8dda853b04646e18ce3001e057ca0782291bc6373c217813d058a04d46e582c71ba6171c6ef80eb034602dc04680690e0e1e3c42e87870f5a040c14e87230b22150c74d429d801e0d6432a83050539171e0168027006a007c01987390b8e4c9c1ac47078232370c09a8dcb027a0b1c6e982c51b9e10bc1148de302be001c6eb8035003e009c016800f08fe11e46ef8dd90e72195427ec359280e3c3209ec0071bae349c6e780eb027910be07582291bc604d46e581191b86001c6eb828f1ba60b1c693813c845304d46e5842f0452001c6eb81351b96186c08c8dc304fa3a246e642299c4a04d46e58229085f35346e742298232370c09a8dcb045237441638dd3000e375c24081a3016e0234034903910b610bc30d800f245108a600382291bad10be0038dd7090204646e181a3011a02dc08182c51c4a1d7a09ac033026a10bc07589d71b9d10be0af8135085e00cc412813c885f001c6eb8119006612046f1828d0f96088a179c35b211508a6240813d8232370c04681a3020602dc3af4135800e375c6938119000e057c09a828d1c4a370c0d1808d00d202dc8508f871a163e3209ad40f275e18c435d811e800f001c6e581351de1001e09a8d2d000e0b14019904d1ccd04d609a83e7003e021209acddb026a04646e18027005a08a409e819d0352371c6e991df042b36dc6e7413d842a377c2768119045234b48eb8e971b8602dc081813d239a37644408ece845300d409a82151bbe13b46ee83ef07e204646e180b7020600b4027842105e6371c6f08dd5033a16ec79590251bc61e8c695883710ba373c2178f6e842b3a5c01a813507de0fc408c8dc300d202dc0d58475027a34b402782f31b8e36b4456413d806a04d41f783f10232370c05b8103027a40948008f87000627da09ec007058a04646e1814b1ba2371c09e8dcb058e43046e9413d8066087a09ac007058a04646e180b70206007c01980db019211bc24584850446377c6ec8ddb1b9606ac0488e97058e374c6e89001026a020c3838d2d0273052c6e341359b860bcc77840078232370c05b8103000e11bc24584851bbe37646ed81ab01223a5c3af40079bb600d409e83ef0c2204646e180b71d2e13f46ef84ed1bba08a46968db50272475c20a8dcf0f423e1c09a87c30eea372c03d8007042908a60278229029a371a27ece97006a04f41f78611096e04646e180b70206338c0d584750ebe02340068dc51b96046c317413d827a34b427e8dcb026a399a440cce308ee22046f14135806604d413f8d1089fb3bc409ec13d0f4620dc1f8802d009e10842118dc71bb637546ee85bb1ede13f46e781351a56358a09ec1191b8604f40d5819d1bbe371c0278d2d027304646e1810309da475c09c413d8232370c081813c85e7013c2118ef31b8d04d608c8dc300d202dc0818135050209f46e98dcd0352023c1798e250f111e7e3cf9078826b04646e180b70206009c016800f01ba369406f80ff1bb634b46e3814b033a04d43b18f8700061dd44484d119f1e378c316821c9a1700cc2134ce1816e040c019875f104b0b1410f47cb85664c8208cc1190f96373c13f8dcb1a223bc23e5cdb70232031c8814687a14221642c84119805a046434384379b96059c6f04119819204646e986871b963b1469690291ba1059e007822d045e373c6d28d2c8233342c0b38e25022a37143438dcb022e0464670806b19c6140436086530f95059e6858e25022a371404680b7034a1a1c6e5806b022e0464670878f104a4024809810319c6377c8238dd90a86059c1848dcd0ca61b0421b83850a06375a823cdc500d619543e5c7cb1b99338667190471bbe11fc23d8dd71bb21944670504799c613fc6eb904708f23762823c6510a021b02804ce25022a37140d286871b9601ac04680b71a2e42827cacdcf045634b2685cd0b1c4b3a5c6ed4d0b9bc604546e281a50d0e372c035808d016e3e54850878910b220548048dd71a16479c6ea83f12b0238946965009822a37140d284ff09ea377c6ee872523c6376a7cac117022a120c2408ddf1f2a375a343cd5b0d0d18be313862f0d81229e019821c910300cc8e786512a0502de05b88a71d2a0acc671827b04e6378c6e686531101229e05b82670d0f00cc10d429d82ce376213cc3ff1ae234b2135c8a71b8502f63129434816f372c1388dcd04ee374c14e8317006a00b4013801f280e09e46f1803319c6194c05b8ddf096e4c9c280811e816f372c1388dcd04f2378c32a8dd904ee374c14e83171b8a0c141358dcf005a02dc01391df1b8e376c05e80b9020616dc2a1816724d61eca14ecdcb04d6373c007802d04ce02dc13b8dd3004e03741388dcd04f2378c6718653053a540c1a740b79b96376c1388dcd04d6373c13b8dd304f2378c05b82670206003c671848f1bbe1a1c823835920120d5416282b31b8e0d6c1b386530b6e) (ReplayFast.packedGroup 6 0x46944554245a72e0d7a11ad0a90d2908c6126865e845f110432f422980723d4410ac3af03cd059e65094191919047638686c928b9046635e86b505d903ae23a81ad103d02de14791dc809f014c88b4041837255ca017c0f12229003e02e8e2c801310ec8994007800e046406480c7018210dc6ed8d271bae013c696847508ee377c6f1862d005d001e00382151b96355c0278d2d1fea39fa003c04f1a5a3b3c08e8dcf0012374c0278d2d1fe637240208119000e370c07f8dc70296376c0d480df00ce07d46e68d9f0ee63bfa004c2151b96013c6968ddb1cce04640278d2d01fe0022006c5330605001e08c80df009e34b40338007001e059c07f8ddb1b8e00344088d17016e39840ab80eb1ba237746e582d909ea374c6eb819f04ee0ffc95b40b7816e1f02108c5b70b1d02de6ad81670232013c69682111b9602dc3778228842304640b380ff1b8e08bc6eb84ff1bbe06846ed847509ea37742dd804f1a5a105472c800d01be019c118823507ce2d2c4ce8210846b2ddc3f482118422207a118cddb045e375c27a8ddd09fe377c02786111fad08be00688111bb6013c69683ff08e635b41ee4229801a204408c81671bb6031c0278d2d19c602dc308928709f6375c68b907a801b04640b3804f1a5a338c10a8dcb016e1bbc0068ddd09d63f8482682151b39003608c804f1a5a059c10a8dcb016e1bbc3b780ff1b8e376c06f80c30182001c671841502ae0034ac68dc91baa3fcc0f682e31b0908560278ef082cf013c10a411d809e36da08ccde10232013c6be41199b9e04646f040098012371a08cc1190c22047208cc04f1a5a04640398ebc823328440278d2d000e003c6718119045e08d408e8dcb1b9237448468ff303da0b7480a846f05a638946c28dd50822059c6eb8eb501d648b46e341679baa374c6f1848b090a0f946ef874308ce1c7c69441399fc2087208cca11001e0a0c06e8119023b013c696822f046a372c8f58dc88233003c5088ddb009e34b42448dd9091a375c840881b0eee123c6ef84171d2e338c08c8dcb0c560474749807b1b8637449168138823b013c696800719c6001402180411baa37247f981ed1b0a0b14171826a8233013c1178d2c809f003c0378de1142208a46f1804f02ce04646e782830cf2037208ccddb02ce013c30882311bae08a46f18de1142201bc007847307fa047414680dd091204646ec8831070a438a0b3c04f0c2208c46eb82291bc63784508806f000e338c06380fd1b9e376c23983fd02ce372c31582331b92374402a92db03da0b4c01c80bd1b0a0dfc1c98dd507b6376440a8d7682cf378406480c71422059a027cde1142209146e5804f018e03240b3404f8462375c6f082451b96185c1148de31422013c6e3806f001e04746e78283027a376c06e8dd908e60ff424783851eee377a13cc0571ee909161148de3051a54248f480211b9221e47ba42319bc208a46f18d2b1b9e3cb41228de10452378c6958dcf0462031c8f48ec0848b37841148de31a56373c3168ec0846308a46f18d2b1b9e12346f08a1100de003c06e828d1d8108a602786650d1a088e38e8196826b11cc0ce814d07f604d400889a6826b05341fd8134827b12241418da4826b067478d4119809e371c239848f1bbe35c42db8d60805f003c2458e6704fe02dc01740eb8296360a05bd2d701fe371c6ed80099ba20b1416d82d71b8600246e9400d80823cfc6e3823101fe373a003c0071bae349c6ed81351bc603ac6e5800d1bbe009c01680b71b8e013cac28f94816f04d46f188191c4a03ac6e580071bae04646e18069016e040c00f819d1c4240043c48d2d029a205409e41359c4a001c6eb81191b86007c09a8dcf1bb6088c6e38e211f2634b2111cddb01d6372c05b80071bae186c6af93c323cd04d6075811d9a9a372a075c2231b8e013c69681350c2204646e18069023a09fc6e780eb016e0a146e6808f0516374c0d48789102a001c7248dd68447047409a82851b9a023c05b827f1b9e03ac08c8dc300d20a2c6e981a90f121e74081801f026e34b43b28084826b047413f8dcf01d604646e1828b1ba606a41428dcd011e338208ec1351b8a047408d81191b8602dc081803319c638941148de3017a206411182c50ebe06a472d8dd28453376c0038dd70232370c0818033045234b41ff88a70c220f7440b8f8704360b1493e8e948453001c6eb81190066086c6f083271a2a373a006c033001a372c114828b084e00346e58229051604646e181ab000e375c09a8dc5023a046c05b81030066338c75787a3103638943af808f012200446e68dd907be1844111865705ce1b02114cdd3000e375c08181191b8608a475787a310361e740068dcb035601a405b8e250ebe367c7434229801a372c1628119000e160c09a8dc5023a00cc775821e801b04646e1800d058e09146e9400d800e375c1148de30c3604646e181ab016e040c712800d0ebd09166a68dcf000e375c1148de30c3609142c1800f058a37441b3901106ad091608c8dc3020609f41408dcd1ba60b1c3cf8eae845335346e781191b8606ac09a8dc5016e040c00782831c4a20643af8229058a0b1c6e38dd306d605bc1a742299a9a373c71281191b8606ac05b810320021d7c0a59599058a0b1c696867d1ba504f66ee8d7b010904d609a82291bc604646e1808d000e)))) (q (q (ReplayFast.packedGroup 6 0x92c32d506d849a0982144c0970511417e046905ea0171774102900a8def487c37b4f579ea63d5c9a549c38e16270a835c05707a141963858da4904b3ca49678ee68cc3198435785751e7a06cc0af956129d519860af806f01f62094330857520a2026405b865aa0b7326c28b8cba8cc315d482881b30aba157c35d8661051e02dc39c932b03b643da828c0cf088a15742af90f30d761982412c57501f601bc04b8825088a15742af90f30d761962093c107024d413e0c7929902f1412e04782690f1110ce21990951f7d411e3a391f09ebb3d74a189250a053093473946338d721af43195027840a435c31f93e4a02b122494650118c7a1774960500f888244ca805c63f0c01281e0af8a069c87161c72150098db6161c7e04d499a920d82801c23d061d3fee77891fd2b690b4e29682d29feb10c4ade47eb86461fac7784ff38a424f62777c6c51ddd3fa62008ba69fc7145472f4dd38c8e198c6e94fe18dae190c37c4ead864a3e52472c8610ffa071c4728fcc8ed3191c3b48eac9faf161c67a48e591ca16fa503ca0706c13f4e24484489f8f0c8c15582bf0fae1f843ec87e3112e1ff481e4f9586c241448204f5d9eba18227c7c23d2bb53e163318d3a9eef091c32e4f6f8d7a4c8a7b0c6490c9a2f8a7aed1790416183a798d43128a93c3678687b89e5b01d421689649e573da4a9a850a99b70334a858cda9e1b1e748574cdb8de6403c66d4effa55a397a75ec5291d7a459a779c32105dd3bc6191830c9dd71474ab34ecfa3da0fd2762cec5184e145c5364ec58a26146c5404d859b0a4622685c3230556342c9764ec1979e374460b42778cae1b02139c27704e63b4271ec0d51c79186630c923e9d7f080497f4cf5864a22aa59fcb3f19e93af6ab0859326c5331e3388cc69d6b0cbc4414ddd833637726e8c1c71ba122460cd88908f87010c3e1413581e204d2757c19d20d929c60788a709d5b15a49de4ea78da24dca74dc6492bb13a5e11591e4886711e421945d38eae174a74ac7552b89209603788249d2711cc75f4e898e8e453a1efc6ef07bd04f604c813c8bd717acad54e8781c2567a73fc29f04b918d637786349ccf05249384e61811656720bcc1b702f1150638785409cb701bcac4470187e61c0272cc4872aa912d625984b49c9f0acca8a4e498d8a4572350c6c90d41390e2b4945a9c5315a4a1e4e258afe4dba199c511066538863a394489c2b15948fb4de385624f726f0c575271d18de31b8eec9bbf017c7e94ddd81c607326edc14d2199376635b92628f1b06b4392878c933f267c7894dd7825a04ac7a24dd58ad60e8428a92fa9ba71b143b0915710da1a649304dd1aa564144688469f90d61b142b592610cc61a7c4334dcf8a8a10c49664dcda64a1bf26a6c52d1a9a3f8a6e5c7e70595372636f89ee85471d5415186949b8f15fc88d428d8dc64cc49528f41051a4b6a6e2d1570dee1a7c9374dc3838e145c7414db78242520a6dac6c52601174e2bd85d29b5b1774a384da58d8e18f42ee86631f0a4b026cec7532775164636885909b0b4144a9545d58ea615e42ea43c18782496a16ec75505b9360e7538d8e9afb1bbc2854d7b9f9e050a6bbc4b5088a2e8c06e42b9822e0ae26b9c5e1214e23ea4eac9d50d2913762be84dc9ae3023c8054d6d80c244926b1c0ff03bd357e2bd85d89ab715843b0413985de0bc4145813882973a74736814b1af1355e2ee84369a9b12ac45c84dd00c20f3401a838f0712141428581bf0286390c9344d499f8e0b2a69fc6d90d8a412a3e2c6df059508e63e282389a7708146934d2d8b4634ae259919e9a5321d4a3848a58d961c2c43388a5274a1ff42da8360893711cc24d480f80920e8c407809e9a4f1b2c3df871910de1f8414b85fe9a2f176c34c92330cb5345611786bb29c1056e034806702b5344629191889a173e9c45788b50fb21fb440190372a5641acaa84cf3a43e4622671c5692729328608c8632940b0a6ca50499da16a197a453c48f038226740c98095140a065c0878ca1114e338c368829b2a46040243cc87908d9338e4ce9183140933862b593d499bb04b426c94009943267450281971e62460a502c28f03821ce44ce819306aa05cc893848f032e0c5c0b787530e423eec35794f70cbe4d5c66e844893ef11cc71049d7833a07324cec5750af6449a453c73903820a3c24790f32396025487b8193243615d4815489182a24a22443c6bd05660ac4a2a48818c761b5c7f4487980c24d5c1e743418ce20d02412c0fb24bd20665cf81c717111f2e191832f17d11f0e20787c19e86409c79f47a182a643547fd90ca8f3f11ec8e9478f80be413a2fec7610d3e17f23b2c74d1fc51d7e3248c528e8719c439ec6eb0e791c7e2c391b28e0f197c131867d89124a3a1f2c20507ca0b0a33cc5ef045d18c602a80848c573ab4adf461b849a098a2f4c20505523fa22e3c7531eb916463a98a048b1f1b2c7b344fdab7a56fc7b4929c891b19bc4ad446f8cea43aa21bc3a10c8110be1e18d3e884f1a7c7b043e5a44618021efc5e907d618c21edd5df2bc10e4e04c848723b10dde0dd8f5886b3393c1ac8e2902aa35221acc14f029234ea193ca7d1502145454342e7aa12196a16ec29f06ed0b6e8cc95a30cb10b5e6b98cf285a712acae4429d876a56ca13ec6b51c2909ae443832f02be) (ReplayFast.packedGroup 6 0x3425c937b007118e6360860d801a42d22e9c68112b514be1d08bdc89bb17b4a1f4333814e41b20fbc1f70e1e0ccc5c4874b0e1a331c5ce43338e1e2afc3878333174a1c343878b9d0aea07dc3a283598d9a1c82199c70d0e1e2e740fb87130e22292c1998b9f0a46392440185a306b110aea218a4a86b307dc3a386711cc61d02199c70f06662e943868b9d0ade07dc3a487131496510c75e8b9a86671c343878b9d0ade07dc2989122844f55fc0cb40d18e1a3d8a061c3af09b901d61b5864e80e70034059916505320a842c091b9032a395c21d94fe80e30e041d1406f8eaa1a52032c663058d00a60928d7e804f160c2e9400daa72003200dc56f2341003630680c301a21b0c73b800d00e6009c29789770b06019412d82231f7646e4038833300de0d646a08075003600a417c820d0a660e348c5402780ca009c8e88e55060501ce039806f0ef23a646b582271d4500360068333038e183421543f58d863622061c07300de006c01483f5018644d46c440c38666003406880c300e601bc21581df038e210a199c60d00ca233c19983028c1b393429745f382be3bc22ccc47307b114be181806486b301c40378cef1a8e052469a4333921e25da16bc6f506050b3e100915a858f1c34ac340b5816a01ea06ac6631ba9034e33185dd13750196032882501a6035447788d9058e15dc29a90f113da3aec9be88d50732280c47442c781a6035446c80650a5638f206ac0d501a622f206ac0d300ca209400682c701aa10ac03a807300e223bc19982d70b060b3c36a86d90dae23d446188e905d6253c39c8638859f15a47d08fb9111a222c41d88491eaa0b3c47a897311b61c34252813b228e0e6422b8dcf11a90b5e2b486c900ea01c448a850f242a230c25184b30db20a9c89c8f5311b60804446870d232a219c44283990be61832163c52f058d0b3e039807111564bb419082d6858f01d403888ef059e3acc2cc858311ea3f6c4748983058d0b5e17588c2858f01d403989e51e29034e032807100de009c00d80d3097a0b1a069c06500e201bc013801b01a60b1e09783590a5e38ca069c0d300ca14ac91740d380ca209406880c300e201bc06989db0a560b5c1ac81df031246aa069c065001a01c4037891f01a614ac16b40d380ca034c06880c300e601c40ef853511ee0b141ab82c7141639ea163c0d301a223dc1628357018601c4037806503be14d41ac817b038a003403a807322621ae48d38903029e363c1638d7891ef0344061807100de01940ef853506b205ec09081c5001a01d449388f71282442c49191a70d7e1ae46824927929e4c24a66491f80e601c40378027003604bc4f0835913121b5428881c51f724d7444b892f1006458c175491580ea01cc0388dd92315240e0388fc91cea0ca44b04065928a249c013801b025e00344818945104a26a4032897b01aa4ac471a8915123e24a24bdc8cf00e201bc29482d6928b25141cc88251352019400680d10186071446781df131e25ec4948903123e14444f6498f838a01944c7851d122a2654494491580e601c4175894f0642019403a807306c21ffc44789151f721b5c4d149959206247e7a98897100644e41b282010526247a4bdc07100ea26ba4a2c94512f601c406880c300ea077c4ca89af8de644c24cac0d1128a25ec06181df119e01c40398dd900ea01bc6a883590b92462a4bdc92700e201bc01388cf05ae25ec4bfc4d929ed25ee038806f15e52516038806f128a25ec16b88ce92f70194494800d01a2030c038806f038a233c0ef8359024225ec48192210fb21ff41b09273065226ba4bdc07100de233c6a88358928b25ec0e288251352019449486d9001a14447dc88971006223441d80d10186077c2e4897f131e04ec4ca897322e626bca95894492ff25ec06880c30a52077a4bdc8251352019449486d90a223ee444687d9124e04849108902924f01c40378989119d20967558824923f01cc0378954904b1c2406980d11f3a0d5c0068f9d00ea01cc0328929135e0ca43a6897f0e0a1b8c5ca89a2801b20944bd800d003600a4964820c801b0034039806f13252096308891f0dea537c00689271049260e03a806f0a2210b2412c07500e62092493c071001a01cc4c1832105d6249c925891e93071994006807500e601c4796892705d6376487589830e72462a87ac57725bd260e48f8353130543ae30894db123d3cb648f800d00e6492a4bfc07300e2574a48fc97f0e9a003448f8704801b00340378f2c921f160c4874965a55e1aec8cf400d801a2592871c577283943360eb9422a183018490b49a5849a46a418e86b30d7a0abc0e087210e6a458248bc917197a192c62a49178c8a18fc62846a18d420afc35186a9134914e61dd85391f521c7448b4d81abaa084c6c04f1b8cca51ea75bc71725f117962f281ed0c1527be19189ef23f23f82740c2a90fb240cc9d188849caf025498248999132395a70bcca70b0e32ca44cce171d6e226474049a7890a3b1a008c9a700223c6a6fbc08b012237da692c551090e54d2336d0951a4a11dc137866ca17f1b1c3648c92a0a711c4228849920a6027a84fcf5109c5426ea30956aa1331b0425cc4bb097200e2093c04502a6049a84ac477093d4236118848922c1420e02d820ca1031c2c3878bd8a0f7198c8ac507983ca09c412050778bde)) (q (ReplayFast.packedGroup 6 0x1fb45a588ab0b06161c5a4857522e2057c4ff8ab2804f15ec8d58133061a10ac01381db0af61d542e7861923751db637784fc804f076c8a88ba1004e0c849ad40278eda1924013476d915618662c1926488571b648a88ba718a6076c2bd87550856173e28885d88857192457582050ded0c368a88b53169a377c5924199888e1962099d15108021f2c099842b1032173c0cc8be114ba148c68891bb1116161c1868bde83330664288857f117204843b68a73145a18642da910a8edb374457191f5029a442a0ccc2ab1ea6361471991fb111a05146e887d90331173e3e58819055645442008133085615fc36c87530fd6459c2948acd02421db42e747eb8ea60aac2bf87eb0a22459c09085cf0b063e9c9278619029a28b23f5c753237636142c187ea9033454420087cb026610ac5c48843173e292c40c85232619210e5c4857f0db21d4c421851122ce2afc09085cf054e1db615f85830eda1f5a421c7530afe22ac2c1935d0fd707148b5442ba2a22e9c5f4842b189a1fac2918a7a8fd74d840e38a7a88572e9c8b38aeb02423f1a099c7cb0db245442008b350856344c421813328422f848dd8fb90b06161c4468bdf0fda15d472e9170826704cc6198dd11c661fac32492448fd7160c2da85870fd630c40af857522e104ce09985150df73a6c571413385561b647a991bb1eae36148fd8e33111a120c0d081451ba204cc3f686fb10aa5542421cc3517c6311c4218dd11c65344e8a883510802344a719c2ab1ea646ec7ab8d8523f6223444b84830fda200cae0955120ae09a471a4d138af60bf468991a09187160c685442ba2a210043e58b3517422e6c5c4842b11862e7c2b48abf26ba4e9446681c50cc6048471945078a7a545c286850707d638aa215cb89157e395c38b842a9caf395c28e8a4a9caf1b640fb935d1156451c0e285830ada17545cc4b35a2a22e9c59a8c3a9c9302cc2c08192966b1b645758a7b0053147401447cba2a22d4c5928b350f962d2c6e88a408f972d4c59287cb0afe2cd43a98ab322ce14a409085cf0b0618623e5c6d515662d1c3e5802914810c361978f552042220c2c18e490619389e2c38e269cab493c3f585831c93057c50c4e3d9f1e438271ac0ef1efd38ce8dc8b989c5b07d4a604e258eae076c1bd4ddf9d362aca3e5cb470a3a2902013c5111a9e2e9c01392448e27160438946858d061a1406e440188022cd420087cb171110067f4832308022d4a6ecc6c7240d094e143825291030a9c44048f78dd623da6ebc643189d23de3a388f6885f1d1c7dd411f823e10bc01c429b82d60a6a2d3c5a701b937561348ed0844f089c0ca4dcf873245d26d8c1211aff46e49cf91649aef06f42874d6baa2e56526a8c1b9282119fe2bd867e9a8f198c667400d801a427a144c00d051135060068e569a6b003484c44b9801a12e2682c00d213533be0068dde99bb00347ae4cdb801a4142669c00d19b533360068f30998f00346eb4cc5801a35da4eac00d13a92676006899c972b003466e4887801a221a1c9c00d0725282e0068f44940b0034502446f801a11ba007c00d001d280e00692f4816f003405b4229801a08a24f2c00d19a5278600694f293b700348bc4493801a124a4dfc00d271126ee006941a935f00349f649a9801a44124d1c00d2b09266e006956c896b003425a4995801a38b24c7c00d2a950ce6006833893130034a7e4983801a542a4bdc00d24e925de006940692e700348ce4961801a38924a7c00d24a12516006925e92830034849493d801a476a497c00d239524a600689be924f00348ef4923801a424248fc00d227d24560069168921f0034879429b801a0a6a06ec00d01b900e60068038920700347a848f78ce20934129873a91eb17b4a3348ef874229b2474c60d22c119fe0068749296d1656006921d0b2a1bac33f48db8aea283a320c35f047a0a4c92940d58ada0e8406a86990d3648ec32048d9840a177415393a9265d235636693d0919f17749d487d721ad230e6a78ba490874bf462345f58bf617d499a471381664b340ca843127e51676338902c8ae31d1c7b286c3208d13762c08a0e862f00343a3859d2681094e87f84dd144507de385870d03ee45446228173001a1c2c8a881f7062e1c3462289b1119e230c2b885e1095a210c2af8447280e0c7c006870b0e1a454462281f713620c5c46788c30ae212b42af84470bc2210c12987132ad9233e00685e10882197c12988cf09720f1488048cf801a11042f0865f04a602947d183c507623332461d1510e161c34622857522a21c2c3868c4509661c2c8a881f70e1a31140b9870b22a20c5c2f0870d188a28842af43178e1645440fb870d188a05cc0fb8317063a09340fb43178e161c348a88c45062e15c450c81f70da2460c38991a90d7a0abc845865a8e2728640e08571095a157c368918304a20c4c32b926706ad0c5e8a8870b0e1a3114259870b22a21c346228713088252f40fb40a5801a53840bb919f08820c5c4ce865d21e602946d848bd849a4f3c1184713a2a21c2c3868c4509660f248a8870b1876314c61783a1198a1c3462281f728ae36247488c59285a31342c1871315d5210e1e3927909c5209649e94bc8ef3123c85547138e161c348a88c4503ee1a5c389812113364aca389c71324251d2e3a38cc68e8330e4a538c508c9f) (q (ReplayFast.packedGroup 6 0x1e36241878c9337145497849458dde49222e6c16f1336065418f8191014e17341b6929112892d1e9fd88fa880b54446ca84051e252cd63eb87e31f352c96a4888fa957f1b6415381250a3a48aa50dd221229a05149ae4a0b8a4a146454749ed8aca2db213fd1ed04fd25ce02d805f032d24662bf937c9207253c92d40bda2a202f2177c3b305dd233e25c85588a131424639856d1915230e092851d26e1210e3038d0484ff087413f825c85df177c1e382ee8dd3007c1e386e92a3a1b3c50886090d761ad459a47cb8d9e1784a814781958e0c9456a42e7a3da0b9a313c94f13b6182205ec0bd0c4e1b3c508875f8bc2540c666473f843a542492c471b930649a2374ca110c1e182c1e389da8da718c4ac0860e8cf70ec430446778c1e0ec44b9462d8dea23ea313c6f511f602f22cfc6ed069a167c39f45098ad215ac630436391863a1211bca9f0a2a2a3a0ecc3ab131107563318e46817b02f411b857b0a1207540ec83631b111426a5683ea89970934190831886c728442378cf0846f18b431a80bd0c4e54e431682af09e6192428484cb0c4a34440e38895112e1ea4432880312ae190c6528e851ca60c840908363046e057231ac3470c671bb4744462d8c6602f4a9c86650c5a18d4279878107d518d63a986d50c92190c60b8bcf064a2a54a3581c50a22357a316c6332a7202f4316867109e518ce9a180bd2a7218b49bc84f28c5b192428484cb0c863b02313c6490a12148c26546258c86305a279c64909e514263218aa68a0b15b464444f38c8632fa265c64319610fb62598ba287b7190c1ed43eb8c9219346eb40bd817a0f7e3379302868b1d4c87a43438da212b4360432d8c9232a2177c6d112062782176c343068a0372122c71b0d2902f605e82198cde0f9c17742178cc62f1a08cc25d2106098205ec21709561b441f586f10432199433b875f0dd2160c08c862d0a1e0b8c05e4119842e086433283eb0cee1d7c37a830328d60c8425586f1142218d417682eb023249fc27a857f1941086648c821707be1bd45088303048a086419693af13060fb4255857f025a138c860805d032e350407f8690865b1bd4181821707d61bc41968583141622ac2788ef2865b085c12284ab0da21bc419682ef0da2189c279432d8c5e1412122c4ab0de24ad431985090cf60bc466a813f1085085e122858307d6085c33286770dd21d7a177c5e71ac9085e369821707be09142c18bdf07d63d8437886f50a7a0c0c3128f2729221d7c36a88ab19ea0c84196832b13da0bbc1578b49157e2d1c3e584cb119d27b6508813f09fe00e478a848100da112c0578e111e3e022c07383fd0f091b4e12283eb0de24ad431986d3123352443afc64d0ebd09163378bdf0dea14f49368bdf07d63d8437a83031232462479188971006091248cca1b164a24643e589ec8cf71bc495a863309ea0bc2312c6490c9a29d46148c3516a22b921f5c5110dea2f7c62f83eb141619dc33d86d1095618941818b848c4b18b43128d7d02820b8c933902a970b28445ce81c1224e0d5449d8cc72611282e1ef84ab14220c0c2848b851afa189c5058ca18da2570c4f04b85842e0f7c2558a11027e00e4ae18a0b8e3a1a32284d2b50c663fb21f5cbdf18be12ac36885110de21bd45088cd50a121414181813f07d6282c421862313c215fcae14a0b8de20b8c6d7484387da12ac50894c11416210c06e95c305422e12421c8430d21317e37a864d0c9257a25efc66f26852e7637882ed05d613fc93f4b898daa158c2c38fa0970b1c743474b518ada510a5a4cb850c8e2e6a5a3ca4b0c8e2952369c58309fe1b4a59accef09c52afe55f864715912c9657586471639286e65a8647189927b661d864719292466555864714f5233e54f8029178d132e0928fb926e248ac44685f90d52132a461d3ab256521562bf86bf13060ef48bd48438de20a041418ca0903340cc80f90568fd70d1c74247cb8ad24ec2006c12b00191bee2b5856918bd18663858fea8be74594a7f8d3700c6286a2e7c0ad0799141e0a293fe861b1f8ca144133861a1d540138b51174a04cc6258fbb15d230e42b4829f22a23164197850724a6459411e820121bd141e62881f7185a198c1028f8282670c3417f813286fb1594252920f206d0c360138d131896454462c8be7174a2d446288ae9061a30e41be8c431caa071c53c437d8b0e0814a3e430d8d8e0cbc0fb8569061a198c616858101660df462184412b7a315446784a31186467a1bed4950b0e057c9a8924e861b0cbc36e81f71c4e22743958c432042160c2ba85f322e109ae29489ec8267076c1be4027826648dc013830d0b9e09ac6a795e91d364bba135c027061a173c8c4888b1eaa141c19786190df6560c3e585752312222c7aa832f0df6560c3e5888d0fda12cc13547cb9d362b8230cd1bb0b060cbc8c4888b1eaa22343f68c472b0630fc2ba917102be27fc57245078266009c18685cf2312222c7aa86d922a22e845cd8b9f0a0e4d6c19088ab2b06160c5ce857522e205b481891b70c9203549298b988a0f2e7c5cd9189112a21940e2891912ae160c2838b9c8b9f4544629942d15d6081489c430d804e04cc8a88b53164a0c34190935b038a54848c4889510ca1b545a58b471232255c2c18b490a0f15d4215d1710966141c6c3430da2a22d4ca909189111a) (ReplayFast.packedGroup 6 0x481a6e2c51f1b89374e06b82871e6137163318dd3073a3712678ca83151e0e6c53a48ef99e223ba66fceef0d2e1a8c66f4dad8c7e36b2734c7531fb514e62f68e68818712bc061427d84fa14e210ac5652935047e10a811e89a704ac269478d84f61e32711c0f11c4533ae1c18cea91b31b2c46c464f8aba193a3b4c5150ed1336e0648cda93cb03e44f250518dd64cfa818c20506e1373e2888dcea05b081468850058ada4012815c29f1a65407e118908d0891401633193c88537093445e831d2b26122414d4fed8cca564a30ac6d10c2938b62f38e2c9fd70e843024e8b9d160f627f4d49d115936a62828cd117392206102888098e336a4638455d812a02642ae4fdb8ade4b62467c995119d04e609f81389f930c8414992d09b17039c829471b8cca362a1d9ccc90c1e1f2c1d943c78bc2197c80a8e7285171aec14581e687670f1c1d9871a9f8f15fc00f812d044d3eae362940c9f4f1b3c4c7433f83a60cfa2e6c9770afe262401c84d90b993e8e2ba9424960f2bf45788ae307362c1a2ecc0fd04c9165e3388e7283bb1d5c92085d90b2e07742374fa186424382783cf051e0e0ffc6c744b7896e1baca689368954b14545524f9d8a3204ea7c9c9931f263b2231bc1ab0c6d1c1e12587069f1f406c2164f839c564a4c32e4f378e6606626b3c5231acd094e33887470dd61d0c79b82530e753dfe28e8a529ec71b6415592029783084c5e04f61847a3eaa793c4410ae653842ae86bb0e664aba069c3a101a5087e2f2821e969332341d08c7488571bbc2ba8b4907ce10aa74cc0dd0b4e0d34a6946b7851e3cb235ac6b50d6e3c9c79647419d321d027aec6c7210d2f5e5eb8cc09e6f1d1c3388f371d113d46244873a9e8f1c343878b8e9e8b1aec2f683cd09c53cee32d865d0bda112279cd1a90302186a79bd0fd0e753cc6237865a9e5b4d649af855a8333397404b860d033200e2793c28f050e196a791d4e305e134567788d151e991ec60cd810b02c61ec483c4b7b8ada2ed259ec6630e3113465bd84d11679345611e815f1a293c7e385870d195d3c6636395ee9e2b0ed4a094f138b0619944b24f0f8ada4efa779c31911520d5a760ce2b218a1962477ca6f11de29d26e2c6971b893af659f839f07f13aee75d832f06522e2a75dcb27064a2cda759c0db26d92dee5e68c1506462dea6e5c6dd0e52372c4584eab8e16513a751c70b0e1a321a74cce991d46324a1fcc3f929ea0c941948b289d470e6c1cf8c789d330e741cf8c629cf7579c2378e5c9cef1b1c9ba4d778d721afc0e08d769ceb579c6824e69887e197a552c51d154938e682d8ab08baf11142eb4dbd8e3a0dcc0c94daba82e1be20f4d0c503d131c6644839b18e136a61ce839f18b9369e231865704c110366d58da9083210342098da69b77179c7534dab9b5236ac20784071b7936ae6d584151e7136a66d48dbb0812102c6df4dbb9b7610447a34e2d8cde38b4adf4d979cd2365a30bce751af118562bb9142829f3b8c0a78e6c8c27184c30a86171e31184e76e86131dd1365e78a8e391b2d39d676e8e6f87fe3b8272ec65b0cba02643064da99e763cdc20b8da89b8301841e74db981c640126cac03f007a001a6c8ce5d1b2a105c2048d909b2b36642058f10880b1014737499f933e37046dc8d949cd339a46ca83fb1b2539be6cc8f2107fe3c5a6e0cdc107e63642731d53105e139767908d9508223c3a72bc57522bd1c6e4ed871a9cab28bc2b38a329ca72fbc1d08bfa94c32984291851d17f517f637c888d111e21ac2fe4e478d4a1332389ce5f027604843894e358ff235e2297c39d0a5d38ce906892320fe0372494c92928f2159464e4e1181da01ea6fbc56b17512e565618569158d29960598b9494c3298428a8a649bd728c428a8a349bbf08f4ae04dd7840a4e4a39ec58126aa2d1a145c12d0256276a110c22129ba0a2c39e4daf821a35aa006c57f168e305c66e83bb2862082c00647819a6e2654a7f45a98f022c5a2d3c5a90b4d30ee8a88c3a922f03c428340278dea009a06ac51501a90fae1f589169b4703cc84a49ef8dae27ba213c697084d084623a821083f307b40fc4d1381e2344a0e7c0f1039d27de07489f698a74544629459f8e92167a33dc5e30cf536160468df69afb1b1485f4215895e08525cac56922ed134e2698b948e0f1c1c32d45fd8d8e17f2675c47119d526beaba89ae90f71c2c43d4d65806a39ba6a6c6e51a9917a632485e88e3f158c38f49e581262792662c4b31989109e38884269abf03bc6d1402f834200ba108c1a1042107e601081f89a2711cc87741cf8342073a688c70f1f0533ee6f58e609377502c4dd4c6998d24f4a678c39f073a29f266ac3291e15331e64a8569196932865b2856916e924a6a3c8c8886930d2c1a489288dd328441dd857f2a3a1ba400680388e270e643894c5f928a511ca204a4395ea15b458046fb8df614542918a4298532aac523832914cd305e1dd860e8e6b06e439a4bcf8b5242f25a0c8032b9d05d60ba8b410aba1afc7654b4182ea157a598cb31168127b64f68b64948b303c2b48bfc8df7291428e8b62868b1d4c1a289d521c5141637d850518e12e8e64c851d155d18963248624846f33ec11b4b9da8a22bf42b68af0970b2e145ac856d16c52e162b5856916a92d261f684b327ea4cb2336c0f30cd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff43ec87ed206e4d244ff4eabaa56415c0e282931c9245940af8ebe95232c7c1fa8cb70aea54e46618c1d22e245cc0af8bd51522071c55646a18d921a821fac3f5216539a611e82011f79391e7bb83388f0343bc3c04e399082391a38dc58726521c6c7554e25a2ce325a6f1c29f1c490b060928eb7058110365a1862b167d07a60f4840c9b9f1b7c36d8b86940b31fc5d78af71f7a2fd24ddc03f1a4120162aa943e89030114083808d00da120413790a10f0e404c3bd8163013e14fc22584488f3f0e0c229879f100a027a453cf7b114d239650281d701b9220e36e82cb29da220a37dc569024a145c47284c98fb220ec15f86a909910ad6126829f1cfe41b408c92d51dd6016c0f982b51f2e2674846909b254515be775901e87ff0c8483c8118872b0ffc37d43458d8e1b2c572432f98b22f9c1928ba480df0e5403784492202456c24483c705fb0954348406f8ade1a44328860b0cde44e42b786950e3a1d3434886510c1201bc1dd8b4680df373c1ca856f0d221954328860b0c12018c4dd86950e9a01bc1a2874307960bf419785fd1e4a3b8c1168efa8bfb1094973432f8bfa1a2c1978ef92aee3b626e7c0990ade1a44328860b0c12018c1ca8fa69b2b3aec57c4cf78416082401c4a4985f21b9c18146fb9b2a01ea2b7c5e10ade182a2feca490df62da428b8b78865f0cbc6b38cf70bf91a2e5528e388adf15bc3458e5690ab263c0a1456f8bc2550a1a2c7530d1a19443a184890c124a341a28e6914410d163a9868d0912418c34a8099068a03fc4ea8d4114310d1604c83450ade4c6c0b088fa857307c415c45fd95620cbc52c44fd80da024423c8788887f17f46e790488687024c04c84688447088c2f393091c59088e71686f12b7a17c421f8223088e13f2111c43f0de2179caf3822310aa0d0c3b64223887e1bc42f395e72b7a56fc2bf86d10956378c360905b056604b427190911406091c7dd90f904ca088c7da84450542350221fc5e72bce56f421f84ab0da24d9c82d4fab8e163eaa19ec33d05353f6e5b4856916f1345e3538fdb1a2d45de879820ca2d705cc71f86b3063d188631f85dd0c41292637d8a48869f031c062834ea13f223444588491eaa427a072c0e520953d6e238844d1eb5126e1f9849a93430c548e2447f8f32204423f89a10b9545a61238262a287065c8a1819484bf07d496b825ea2c74a04224515da15a17640434d9380ce01b46c951578e3a088c0ca81af29d5334e8f782c2877f3b7423f8ee4849302f41a941ff849207fa138c3bf075a334c4a741e583ca09c46b8514f87760a2e1458608a28f47b4a9883188bc71b3c35d85e3027119dea188039041619da09cc6f3130604e401c4cd3827e446c669821c9f873f0c4ab5143835e358a7e1cfc31cbd446e379911aa27f30e42b68c2c821f043c69b513d8bc24aba89cc1ed05cd44d656b81c7146d44ce304860b00c634121e2cc530b0e30fa1d8c3b1078a260a898c08313254496237868c83ab1b1c0ea5123873249726eccd3729fe0e642189458841f47cc3528dd883d7083c0f5511b856655c288cc141036a54ec8c551178a560ef40ec4fb58afe04b486081e6877b04b41de81e6877332ec2b48c9a815f0ee4057925c931332dc2b58c7a89cb146c7da43c38d8e15b406940c3818626241e1812d09c9445658a85691605444660085691825443e1579152a21b31fc1d08c9aa21710ec1764deba83e37aa882c6652265440e342865aa1ff57cc03850fd849642fa87cc0ad1f8d43de1cf839d17d50f3e3598d888063007401883cf2af926fe2b68bfa93171afc68241d983b226fa315d5390b0202cc315906d0d860a648838f2f216a1af48b0462baa7217c437a90f713160a84a7f843f087634dc17d90f9004e355420283ef1f1618aa87cc6f52a720bec2f890f70d861604883907713160a84877820d1eea264a87bc0b322ca43d683490f38b0202bc988410f816616048dc810f032543be2c080af261d43ae1239252a1c705bc18f50d1887e00e2793cf2702e937ae5fc856317f505d66f586bb02e93c9e2c08f27271a37aa793c1731e4d43169da947515f942fe2ba93f50c9d2a96552942aa12b12cc84a4f5187263d42087c10f29ed0b7617f82dc9eff3bac677429b853641b26f5c44129791de66f5851d0a462bf20bac58108824abc96e817302ea1de2775c03726390c9e37a8eeb064d359e6b38f7f176936de81b8db713fd4246868959b001d3dde12694c49153424463e46b18eaa1ac229cc3990c010d26126861b016202ac29c809312ee26ec4548349135210ec32e49e5849a34cc30d8539012602c44bb89bb1d6627923e7c4410ae64cac259927b0f9e467c0dd84690156124c2378f769e274d2c78992eca17b1d4c33786930d86171a85ac24d1de53ede2c189648d6315cc2208fb70d621abc2ac913d255e06ec054846ea13f4b2c38d9254814b110411888bd0d76029284dc24d22a642348e08338a13312b484ad2af233e424e33294faa12332e406a8c989f3b0e7c7ce4f619ec256fa81dc88b112e3d54401903b0e51420e1098b188b3f0abc84143178dda167c33891ff062d421e8a88c2ea107454c9d38d32a0ff0c8483cc2930ecd416e2f389e0a0a7198c1d085fc9fb708f4a7c4eef8642564a129c74b04a51a5e11e933c8bfb1b142fe86990d2e) (ReplayFast.packedGroup 6 0x3dc05f8d791d3a3b8420480df07c2055c281c14b09d313d477143e180ce20c44168773005e000c03d40bf88123b8406f849e80fb3b8477284750812037c045807d1cda01a40d580be80fb032406380c100fa3a7407d8d0d104904e66bc803d1dc210246c5407d9dca06840458ee108ea102406f807d017f207c05f882d0a7e12642258451137d01f60e284090182343c0338d7901fa13a4211842100fa3b8c2e888df02a63b24a4b83e10a0613ec7228f8102724112274c99909ea1742204cee108123b8c209c4131dcd10261f88ee10192030468789291dce105c2048d791db603f407a80fb00ae0e242768ed31c0a3a741f784f509d23b942db81a11cda01a4522826d04de09a476c8ee91da2188c314831313c224ba522cee108ea022c06f92ab017e112c228853f137f3da476f492f84da3b643408ff692533b8476e83fd1dcd209676987eb9d2e35e23d8c4111dcd106620c8ee68d17195476845e59f7e195476f45af89e2052a284cd311c8910e674e8d79029605447ff8e44869f1794a23431f869e24ba186c82d1fbd094e22094fe82cf54e44c4830d02ce555c6338253063e1fac7429059064249142c19172863f059c5568989061a059c21c831f111910e663395570df2410437e86d720b21424288905519f90ee60ca823d22950c7e3ec9557173a40cc100915b1b51094e0b38c670a7e26fc4c49557061a15845c286d90df2223444587ed0fc608dc55683231ec63d3477888e10f6245b211bc173049a094a0b3c989063e15a41dc8167222208dc5b4911517aa3c9c5dc423793120ee48888c97046d0ee618f8989046e02cc237830d0ac2489c2d783b90402459421c871712510ee638b8e71077251d22d7c717125211bc91380b30ac216bc1009165087311a421c83ed124516be38b8e710ef10ee637e8f5f10490c7e4c48237063e18ac8888fdb183a3c9c0b3431f93120c7c0b385af1a5a0ee22d7c1671e4e16bc888856113fe445218fc989046e02cc38b831f0d1637ac220925d2b7a0e6426b8c10863f08dc186831e9253333c862431f855e093438b906f063e08040b98e7121891a2e4c482370e2e1a2c6678b948d1726242b8868a904b1c5c89186048d170c343c7868b163e2c5a3c7d0411d5a0c944468897038a1fb44018e4919420d7a11bc46f061a2914655878f104a24a45e3823716213286149815f2006494a494c46f125205cc3f58e851c92331c19081c51f2908de2378237163f0aa437e907d266a36c444b48258f1e11bc522892919423c9c5e38bd516211e3e2378a45125215a43c78ca11e4e2edc5ea8afe8f1f15a42378cab148a24a4186878f22ca0a4c41286fd25a2225c19088031d0a35fc5db812120fa2bfa412c23719551e3e237856912521e3c41281f303de08ba3c7c46f125215843c781730ae22c7a412c46f04190c36186955708de2094655cc930ad232ca412c30d22222094aab8c978ac2445464b85af13fe15c41dc4c97aaae059c0b9918d1d0a39240908321038a0d843fe8c7b8fb208141614825861a059caab911114223f6c63d8173231a392409081c5222a48843ec87fd06c20d9419082931c9620948b286bf0d661ae415b843d19dd31ee1868fdb2aae444460ec5af222a2f5619186408b5f2ee42b48bca8a0b12e4a738038861b15841868deb137e02cc2208468861b02f41868c6708de18ac494430d817a16bc5c286490a0a456c0158b9d04022ab49c98eb906461f5c116830c8b5f02f423785710c563c9c6508cc70b5e3c4c5e388af0fda34525c1c0bd24892dee0b884bb29c12c7e2378561148a331c5db89ff15fd26feaa689bf17dd2ab65568b7b17592ab62b48df6943b099412e80ad21f926262b091548d5b260c7e7446f8b02455439e433382be4a6a129c9a525d105d658f86ad19860fd465b89891956161c1298bd52a72307450e802b049a32f4102947d17064ddc0ba867308de248c199417584a62f543568cc307ea32dc4c48cab0b0e54e460e802b197a0814a3e8b83055e46a40b78a1d049a2ab4887832102ea1c2c474907721de046463d82930cc6163a548d1271cb219724c4c6ad04a62f54a9c857502e6269454841758d5a0fd465b825317aa26242b1817519552ab65568c970afe1b4435688fb197a330c38583f504a62f5450e8b1f07d6389463d89891f093896126906f24a6315696a910721e623a2556c6ad18aa0fd465b851311f632f41f5825317aa0fd465b85690d5a330c3858b1f1a76198c63d81751bb232aa356c74704a62f543568f651c7e23da356cb1f07ea32dc3a38fbb192e54e460e86ad1559288e35e87430626288a129d539183a38946618b1f1d562e0c1918641060a094a6d8c201100636c275fc71d014e57b46814eb78d961c3c503c7190fea3444100858f27164382320ca07024240dc3eb87d920421ff432090e0940f160405991b9032a07145034eab9c4a330c3768e2519862c7ca9c8c1d07ea1d1c2178cb7192e2ab637d8aac9c4b2c7c71290330fb23aaa712d539183a0c9471290e10fda3aae3fe8eb707ea32da712c201271654e460e832506be200c3659539183a0c94391870f06be20643fe82010fb21fb481b90e1024208f4712871920de31ec3318eaa9c4b08f4100906f18f626242b68e249d6f54e460e83251f9a2ab2755d533197927fe19280b31d56)) (q (ReplayFast.packedGroup 6 0x436c0178d79028e3914088897e826f0f84017851109ce35e409b8157029e055474e82e1216e3912273c511005e1ae435f84091dc2030407e80fb00ae3b4c74e85bb09ce142c1c4842112ee260ca978ff70c221c8c39c866d1dd1139e01786b90d7e0b8408b84ff297d04de1f0802f1dc203146bc84811d3a04dc73682e109fe3b7475287bb21aa066c74683152516268209bcee109023a7405087a3106e3f7a050c4811d3a067401784091dc2037c7578137215e0b140028e8d238e0d6c0504481805e102406480c5018e247c7028e870ede1e642408e6d215e3a3418a89a103ae168c9ac4481805e0b8408b910887c3032406380c107c23a7407d85e487c33b640e283e11af203f402b8375090212a686d8ee289030f846bc80fd1da60d74136819f00063814045802f08123b8406280c10b7612040a9814d1c8a39b427f8fff1dba260c036837f1d15120604588cb1b710f860cf80031c0a1024770803d03c23b8c2dd830d9e7e011e3ba87bb212d000e2048ee101be03d407c80f71af23b4c74e835d033e078477180a10006011a0f0c4ed03c23b72050c5bb02ae422479f402f805e381407c80a0808f019c6af830c805f00bc06080c9018e011c74e893d01433b4c05087ea823f343c18283091db23cf435b4047814235e401e80471dc600bc2048ee10b763cfc0ab87710eea1dec3dd8ddd1d1a120476d811f089611441f04481814235e40238ee3007a102479f877108671dec178d0dd1dc1028607a8e051dc20bc476d845901423b740238ee301f63a742dd802f0812037c86e877f0f061eec41b8499017643540a6836f89fe39b2178c0a11dba03f40178d0f07121084a9784f90c521a42050c0f51c0a03ec74e80471dc600bc77080c11a1e028476d805705e2112c2288edf07163494ad288050a7e3a340cd836f02c6040c08586390a0239b21b7c7b3106e29c2178cee108e603ec74e80471dc610246898831105e20543bd90cf042303d4702811f81be027a050c0fb1d3a03d47028ee108b20dbc6894047805e028476e82111c0a17440238edb01fa1a440368ee108e611641788ed90812037c08f91270b5a1bfc24c42f181f63a7407e8ed30116102477080df04da067c3c2411f9dc21164239806d081214fc08f8e8d0aaa10cc76f411f80923b8422c80fb1d3a03f476984a904da229c76c40478ba203ec74e80fd1da60844702808b1dc2028476e847300da00bc06f80c900ae1094023844b08a23b7c1c595a5100a0f2c29f8e8d09b2066c7228fa50902404c77490a10caa3752023c5d101fa3b4c1088e051dc2028476e84730812037c08f8ec313a2011a08fc5d1005e102406480c50182343c212805709de13c427394e520e20bc472d86c10c0e454487383cd1ada15f4294811f290216ac0bb813289373b8406f849b0dff20c440a8e928ba30304064802f018e028476e85d10d173a742f2c93d104917466bc81e11dc1140e74683e1ab523b7a108cee1005e028476e80f51af203dc74e81e189e227dc73640bf90223a4a050c4ed005f3b84772802f0b6e3a7407d80ff1049005e06280c701923b8477285b71d3a247c70280ff017e3b7c05080170d21028606280c701923b842db8e9d123e381407d8d7908ea102406f89d1014102fe77085b71d3a031406380c9123e381423a83851dc2114420480df19d100be77283e11dba00bc70280bf1d3a03ec07281391dbd039607d8d7904223b8423a840901be005c24c882f0ef6028200bc0ff1da603ec045806d1dc211d420480df019203140608d0f0896116432a86511db63b441c5928d04d2005c80e87d10f0e4a144aa81a71cda018c746811510a9005e134806d048246140f080171d86280c37f80e5034e06ac74681151cd902fe045806d1dc2102471182111dc211d420482e91af203f476982691da202fc41888150bc90ba60d08ee108ea102406f80c905d220c442b84990896114422c8edf1db63dac94642e9807a01dc0e284091dc220543b98e871e7e052c0a88ee31c8a0434749897f1db5084677482e91da603fc74e806d08123b8428188ad106220b42e888530cd20842311c53f251917462048509902a3562281ce9d01163b842048e2285d3022c0368ee108ea102406f80c9018a343c149826f1b46388c417882d1d3a1dec40f80eb20be03ec4aa81ab1db23a346bc81391cda00f476f8115013e112c22c81431db60ba47638f81140500be1f08edd1dca00bc7728edf070a03dc74e81a101f23b4c0368ee108ea102406f85031da21bfc825450381f203d412c895489431954774402f9dc211d420480df093e03dc74e806d1dc211d42048831105a205428192a7005d0f8677283e10a123b7c2508e050a0703e428144a19dca0f842848edf094235e407e85038a063b4a250c5091dbe140c76980ff0941140e13782690d163ba2250c5091dbe02e477084750812037c281876f0eee214c41b84a08a073a7401e80770812140a284cee108ea10242e88831105e1dcc3bd85091da603e407f80fd1c0a3a746bc803d0a073a1c79f85028a133b84687826f04d23ba476888df1c0a11440238ec303de437476d80631d2e35e407d86230a123a72311c0c901820e24210803907de3e2c311811291bf0a4c07a92e68ba3102477080df0932114470280f91ac23b4a1f0cee11dca11d403e8e0501ea) (q (ReplayFast.packedGroup 6 0x3a7468790db1af2051c7228075225a358a03ac0a3002e3a741b9801f1cda343c0178edb21b635e40a38e4500ea0de2060c0171d3a343c03a82ea80fb19fc5088ee6803f005c74e81b1005e3b6c00180c102863ffc00f8e4500fa13d477181551af21084041407d9c0a005c74e81b101823ffc72280450146050c0168059003e039c0018edd00da01f476f8d3907e2020c30b407d802e3a740d88fff1c8a0114a8b8e8d0286040c00180cb1db20694806807d1da1032e0d88143005a0a041b5892722563acc37587491ea1030605180171d3a343c03a8ee7142238140178edb01823914022911b002e3a740d88d7b0562032c1c484f50d5a3b8c02b81551af1032e7738edd07fa34e476f89951406015c4c940c1805e3b6c030911b0146381400b8e9d1a1e3b9c50880bd018200dc1c583891dbe3b7404e94f708a20ff444d81d9075e30b2060c06100ea1ab205fcd6507123b7c69c8edc817702640308d0f0c7102e69028f7e8147000c0178edb04f24b9a04ec10d12fd014e07389d1013d00be001802f07e2102c0438d78805f381422c8399002e3a74687802f013a01d4029409d802e3a7402c845901ce274486e40539db2025404b809928163a34768846706122522017c8251c0a027402a80531d86391477385f9005e116402480a301723b744058423074e131477140b98efa4372051c45900920e041d280bf100d02863d2815c80b311dc23a8ee913463b9200bc003002e35e402c8e6d028a405c722409d80063dd203bc459101d016677380171af201dc02c8ee080ef005c6bc80031dc6054c03f8e4480b313d486d84f11dba3b6c77283f70eb63a4a023d0ad1c0900be0018086802f071403b815702963b8c27a802f00ee07140ab8ee30b5e0544722814b013a011c0de80cb1dca068408680e912fe01dc9268edb077e3b740868d0f09d613dc00b8e0500b218e2023c077038a055c77185af005e0544722814b021a000c68784390de613aca8780471c0a024c02c89db28de14ac7bf9130808f0efc023409d80ee07140ab8ee30b5e0efc0a88e450296060470280479dba04344bf80471db643b42198812805f01dc0e281571dc60544722814b021a00bc702897f1db613d476e87011dc101f604586551dd2027413d9018808f04344bf807709ea493200bce8d1db200f40458ee500ce1e7c87680171dbd00be03b81c502ae3b8c2d78ee503420544722814b021a03a4033802f037a06dc74684f5077e3b740468ed900b2024c687818d008e07ec01c837f0c2e0f6440a878904da09ec76991071dd1011e0468ed104e6403481c80130fa208fa017c05901261af42d7814b021a10e417082b10d5a13d476c8181025e0dfc76e83bf1d1a1364269808d249a0f6400bc8151b3e1e24768827b0941000e00b8e0501f23b4c0018ee5008e3a7477085b708ea10240178ffd0f7900be00b8e05014203e476980f500063b940238e9d03423b842db802f01be03140e781cd06ba3b641708438802f000c77280471d3a3b842db84750812037c00b8499105e1dec05140179dc2116476d80171dc203242258451251a3b7a023c0fb01fe4b9a00bc53f1dc2000c77280df018238140238e9d01f635e403e85b3002e3b8c76e80b909ea39b407295ad01763a32072c03d20261dfc04e40bb81f635e4204817b1146051c72240b98006005c76e8ee51dc216cc77181ab09ea39b203ec0471d3a03ec0608e0500063b9405d80b900fa04e476e80e51dbd02ee06f8ee10812000c77284750b1a2164419849e808f03047028ee100063b9423a802f0812037c06281c50b6e068407b8ed9017639b40888edb0b1a215c42e879d0f7a3c040e68e45029605340238ee282231164a4990dc81ef000c77281a11dc216dc0e280c11c0a037c07b81cd039e0d7476980fd1af2052c7a18ee309ea0ba476e40f780063b9477084091fd1030677080031dca11d401780c501f203dc7698e9d0b6e068405080bb1db20d740e787b510a6163205dc11705c2050a050cee100063b9407b8e9d0b6e03d406f8e6d0296275c3dc877303a1011e212860280073b840238edb000602ec6bc95eb0ede1dd440887990f763a4c76e84ed09fe3b8c73680a1215e3b6474695f103523914060817b1d3903062dd90968177000c0238edb1dc2037c07a80fb0176381474e8edd09da13fc7718e6d0b760bc43bf87bb13ad000e00180fb1d3a02ec76e84ed09fe3b8c0a68e6c8177011c76d80f51c0a012477084591d26204c3bd82108007011c76d802f1dc235e405d8edd08e6030408b84f122123b8c17088b71db2000c70240c1808e3b6c7708d7901763b7406480c5018e052c48f8e0508b2126a05dc4ed09fe053a023cee1022202ec2398edd09da13fc771813705d603046bc814f008d030676c8389005e102406080fd01f6015c210837512ee54bc7f28400808f032406380c10d1635e477085bb008e07466bc84091d0e381407c92e6826f3b8408884731dba13fc73684ed1dc611dc7748ee70812037c2738d79029e12040508e9d0f461e742dd88450f72149c0e880bd05e504460178ee1018a0f8409b8ee309da13c476e8e6d022209a46bc81e11d4a3a747c385c9215e3a3418a89a103ae168ca89426982223b74017840901be031407e80fb1da63a740ce801104de09a47748ed10e720c4ca9c91868223) (ReplayFast.packedGroup 6 0x39404e407187e2000c77280711aaa02fa038c38b090a042c7b4853f0a9e3b840028e45002e11d40388e6d0c6e125c2db849501ee3a740be8e0480e30fc400284f500e222e402b83ca82170fc424280030896118c7708e0501ce11d407b8e6d1aaa01c207bc08b000a391400b8003020a06ac8008eed04ce1e6c6a0877b1a623a7205fcd7901ca0fc40028e45007e005c74680f70896118c77080711c0a039c73680bf013d03de71585e71ed22864aa440e589da106477140dfa086517c86540cba4e239b2060c44b08a20f2c02e8e04817757ac83a8f5a8087010c79f409d9aaa35e2002cd0f1b12001203fcd531af100f607080171d0e00f43ba87d51dc901d666c877080e33b846bc841509d2185a027c19d13ae02ec3da40499d0e038482e40058092013c76d806101be39b40388ee300fe01d477080050b763e3c74e407f80ea3b840278edb000a01c477185bb1d3a032c1f8801708e6124476e84211af233e40604005800a3b940278edb1dc20124001807f01ca39b404e847708e23ba476f86750725039603080df821a04ba04ec07f01963b7404e81a301ed032e0028ee5036a013c76d8ee100ea005c001842109163b9c6bc8a1101da03741338116813b01c47718ee100ea0fc400b800101761dbc04e8e111af1027680d807f809e3b6c0388ee31dc201d41f8801700063a7404e842100fe3b747368473033a02ec4168a70817720443cc83d9002a409204ecd791dc23a740028ee5009e3b6c0388ee300ea0fc400b803d1c0a0604746819b21aa1ee43ce809d01bd00f60788017007a3a1c3b887750ef61eec04f91d51bba112c281409d9af2001477280711dc63b8400b81811d1a066c86a87bb09fe3a9476e400580920014736810d009e53dc76d40059dc201c4771807507e2005c0d5809d1af202ec3cc80cb204a3a7400287c0813b01c40988583009e3b6c04e807481770fc405d40cb802e032a05dc0ed08ea16cc847409d88421432027c0711dc63b8403a83f10006013c772809d1d3a02ec736807f0f8635e205dc0f108ea16cc05d8e8d0216376a05dc1810222381204ec0f7009e3b940388ee31dc2027473685b3073201d41f88049002e42bc3d188450a4e3b9ca4b83da813b000c03f80bb1af1013e04e8e9d2036013a05fd137215d013e001807500e20e6404e8e9d017e39b477080171af2013caf540cb8f3204da04ec39900e201d4001809d1cda02fe03f83e2813b067477080711dc6005c86a87b70ef6437470281811e1a3a3200fcd79002e1dcc7438e05003e4b9a038cee1000602fc0388017013a3b6caf587750f763a7407891131c0a0604746819b039a16dc0f08ee4813b3a74065809d1cd9032e03a841f1dba10944fb8d78817f3b8403a83f1017e3b6c212841f1dc235e40768edd002e061c0bd8e051d1a00f4743876f0ee21eac3bd809f23aa112c76f897f013a040c73681a308fe058cad38ee4817f02ec80d8d788177005c0c380ba80eb390403a40bba226381203ac075009214f203ec2a7166a488203acee30092226c67e404f82f61dbc86c8e8c8093005c770804f1dc601f403a8a731dc202ec6bc804f1dc601f40248e6d00ea005c2dd8e9d02f63a348578f870eea032a05dc07d000645ba03ac003080e105476d8d7900c2020a024c04f1dc63b84209804f1dc63b840248edd00fa005c27f8ee50b6629ca024c07d009e3b8c77084bd002e0fec2558135021a03942dd85b31d3a3b940408187216e14046bc8e0511a6012401e8075025a3b6c05f8edf130602ea09ac4ab009e3b8c77083fb07aa01f4736850d0a16160c37986eb027235e40408e9d0b7604d45718c4d16960cc415388828273005c75289f71f0e3a7409bd0af01ed045eac580f782f63a32072c04f1dc63b841fd807d002e29ca06fd0af1cd90126749804908b243fa03ec04f113643c46e383bb00c23b9c5088ee31dc2005c09581d900fa10b4a2280df01ca3b7c2288e05030e3a742dd8a9f154218ec55140e59dce28440018f6907da3314306824f1cf501f603e8dc681bf2a0c543863b1509013e295804e80e3405c6bc404f9dc2013c29680de809f3b8426c8edb009e12f400b800314e645bc6bc80432bd61dbc3b88799101201c41d18edd002a45442768a7b09ea3b942c590251cd9013e00183f308163b740278d7881bf136476d85110242005c22a845908ae38143fc8d79081628b42d88a7881973a1c060c1871c09028eac58e6c80eb100c1c284791b1a3a1a00bc0171dc1007e12d8992802f007c00b8e9d0006061c0c58e4500ea35e40a38e6d0362028c0ef8d0f223a4b9a051c01f002e3a740c38e4500ea35e40aa8ee30316343c8634075a15a007a017cedd1f7e0f7476f867d0c25007e687802f1db6007c736807501b203046bc814f028e391426c80a30712107c6e08f8b07de177c089897e8147381400b8e9d00ea06d477280c1003e39b46bc81471c8a06cc76c80a300d2039c0458d0f1dce032c0c49106818300bc76d807d800609e203ac01f1cda028c0178edb1c0a005c74e80c100ea3b8c0a781491af239140408ee707e2108406f8ed905020dac1ab807d1ac5037e76e8a1100b201a4073808b0352037c77289a31dd2184c2848f7c81bf3b74073808b0b66032c09e8edf08a23db2065cee90c261e3203ac02f1db6028c00f8e6d002e)))) (q (q (ReplayFast.packedGroup 6 0x3c76f8091103e1ed400b90d51dc1002e00580488087019c021400b808e3b8c005841900a235e2005c0571db209ec0cf80471dc6003c76f8091000a39140058d7900ce00fc07480439ff23cfa005c00b1db6015c76c827b008e3b8c0098edd00da3b840cf800f1dbe024400b90c8802710843fc400b80ae3b6413d819f008e3b8c0078edf012200147228017098a010c6bc8013001601c4702805100ee11347704077801e3b7c1c180051c8a013400b83a3101a1e5c094407188a638c2009c00f1dbe02440238ee300ae3b640cf827b008635e40028e450026014470280e308a657d43c34013808e3b8c02b8ed9002601660788ee08027003c76f8091033e09ec1c180051c8a131402680170f121e1c23e8795101640743da83a308a638140e590cb1da6004c12b8f331da1010e033840f01d23fe40214057808e3b8c0028e45002e3b842dd8057137635e202bc0471dc63b840018ee5002a3814049890f1dd2014407885bb00ae3b740078edf070a3b9c7178815106229c202bc0030126243c77481c1001e3b7c24580dd04ce0a047698da3106a33ac42d8edb0cd60e2421090e880a30fc43fc4047808e3b942768edd00a23b6c1fb8ee680a33b9402384ed1dba436c7378d78808f3b942768edd001e3b7c0028e4509e23efc0238e6c8093005470240479f123c02007c00f1dc100f606b8ee11af203b40338003007a3b640d4952700b225046cf8ed0807b0a3c4938690801f01c476d8017001e1dbcaf580451af1003e0388edb001e20443cc8e93007a3b72022c015008d003e00280151c0a01fc028800f008a3b6c23184210091011603f80451d1a015c77281a7000a391408380151c0a3b8c00b90cb0f221e647338e6d1dc21e8403b400f80ae3b947718edd000a39140228e8d020e0054702801701be003c76d407f80ae014c7724057802a3814059805680ef3f9c74e4057800a39140388edb090e011474680151c0a3b8c00b800300ae008c028805b089235e4761853f081e224474e839304ce091c76881e304821f343b98075abd63b8202bc0711db6015c0028e45008a3a3408380151c0a3b8c00b90cb0f2201dc74e818b00e901de0028e451dc60114746810703361e8477040759d1a026400280031a1e06443908393048e3b4487d8ed9121e1cdc1b6865b1cba3dbc1a84071802a003c7024057808a00547028ee3000a391400180570aa2153403b8071098a3b6c02e807480ef015c2a68551008a001472280030076013476d8075935e2692038c0051c8a01147468107002e1ebc02b853f060a001472280451d1a041c0b24057860a121c0228e8d002a381477180051c8a005c001928f1db6013426280711d3a015c1c94071820e1ebc84e4057800a391477180151c0a121c9478edb098a013418280451d1a041c00b826704a23b4409487910f92090a022cee11dc6005470280451dca121c2aa928f1db6001472284c5009a015c736817d1d3a16ec48b4057808a3b942aa84870132000c08a817922120abc1768fce808b3b8400a8e051dc6005c2d9817d1d3a068407881cd0f7a20dc02b8edb008a22b202bc0f10b66005c0d081cd0f7a20dc20388ac80a735e47718ee1000a391400b8ce680930e2c6d98f68808b0fec0388edc807b13b40178ee4802b3b8407380051c8a011400b803d1dc6012476d8407098a437403b877d002a4722024c03d1dc63b840028e45008a012476f845108e2104c0294049809201c400180eb00fd012601e8ee31dc2039c0028e45008a026c00b8edd07f611cc029844b08a23b7c1c580491d3a015c23088051a4a569474684df013a35e403a8394813b0e2c330806f20d5015e7708edd08e63b8c00b80031dca16cc69082791af1012623980051c8a01141fd805308a23b7c22580e7002e16ec53888330f7607346ee81a11d1a2014772403d9dc200147228045007a015c76e804921b63b6a024c4730091015e07380051c8a011400b842309da13d47728e6d005e04143cd877b0f26437404f81291db6112c25e805721a5012622c83f300a500f677080051c8a011400b8d7922263b6c04e804908a200f476f409d9dc2005c6bc91131db6039c30b807109da3b7c77291d50efa1e74017c0051c8a005c27a80ca801f0264001846300ba00bc007841f1c5613b47b490bf0bd63312017c005257e118c1c5805d07a200bc2ba80f6805f0014072805d08c60e2c1e887091dc60264017809d016e03de80a8e73017f09648ad40b7a7ea33dc4ed860a813b000c231805d07160f4404c8005002e201469295a51d1a06447c88cc50056091c92c8ed1023e359c52c402f9a1e3622007c463001e380c848852d09aa2d1a007cedd00ba118c1c580051c8a005c1f884250a5635e47708ee707a200fc0768473286201ec00f800f0ede20c4081881101ee00bc73684f127e900f61c58099002e000c045809d07e2107c2128edd1af2364c7708ee701da3a1c239801f0ede20c440883d907ba005430980f7091239b42788ee5007a3a7405b878a813b00147228017013a01c427684f51dca39b40d58eed1f0e1dd474390db1af10276770809d017e35e204ec09d01d7005c451403d8b6e00f205bc0b704ce03ac76c40f7802e3a947c38473215e172c7468ee5210a2012072d2bf1c0502fe0018d54813b3b741fd84a90c2d01c61f8800300e2) (ReplayFast.packedGroup 6 0x323c5119152807b0124100803d002e1d3437194ae8097322ca9f87c48093005c3a68b631e8254fcaea82f90001011e00b874d0d290116aeb801680874ce41548fbd25fe206419286670fb6066c14a81e4807b2fec645801716c61b7ca9f8afd054e4e4c3ee87d710ee1f8cada82cb29aa2ed41908c8f1f6219946d6802b1911007e17b8017802e3224646802f0c5631743318ccf15f9005e00b802f191a11bc00f8643191656f4037848d07be0d4200fcc8d22b608040178b6306e22bf200bc01719122bf40178b63191a456c10083710c86007a00bc017191a00bc315866318b9005e57e803d049a174c64580170b2e322201ecc8d005e2d8c57e86c502ce2ed4387953917f634fc1918d110466571a017cc8d2a722fec0178bb5007a199401f8671191d00fe1928248807b3234a9c8bfb005e2ed401e8c8f15fa00fc6448043047a574464586d70bd1010e646953917f600bc5da803d191e2bf4a47904706420a4c98a403f9ce608f48ad820120661f5ca4790211f4100f60178bb5017a00f46448e730d2e2bf201ec0bd005e2ed4820888d0fb2435c57e402f817a273c0b38635049a443c6478321208236d412488970cca200c814865d06be3224149866320da3174055910a803f524464540178c7e005c385870d191e1d2c640401782ce34ea00ac575046d003e19493f6801746b443987e1057a1a8c69340038006332488d8cdc8007456c00183f103da002c30883e718be0b146c9800f012a025c04980991422384c6cc8ef71e3a3c5c74780e12b4211e440b88151f0e3e3473e82e51e1606946cf400f8d9e002c2ef915b03da317ca8189028017456c95e91e9019a07b4138860922b64af48f480cd03da3fbc8f586bd2a0a178c02d805f01ae031ca8490b30d1e1d548a381df209d000e8ad8cc900aa000c1518f748007000c02a89db0c12189c0f78037214e002c36790c301fa1a54007898f078d003e3a381ef03e2003ca138f96801f0d44037899c8017000c02a8cc913b6189c0f7865a800b1b5c6e74003aa721b3c88084250842181c25b83b700aa3dd48548235018a0324859871d2a0652e403780031b5e1432001c5ab02e242aa000c00300023b92001c045002a014a000c00b1d3a00140008ee1001e3b7c2288e05002e01146bc80ed02fa3a347738a1108e2000c0da848b01ba13fc13380a2800b005c0228d7900260fc40028e45007e3b84076807b0eee20dc00794991dbd005600983f1008a35e4000800f1dbe005c20f8ee11db603b4af58777106e3572009c0451af2004c76d87b1002a3b940098edb008a35e40008017003e00bc7c3877500e9007e0098edb000a391400b8ee322ea1314537401580263b6c0228d7900020014722801709da13e477184e1098a103c53740139dc23b9c0028e45008a35e401f8001001e3b7c00b847101da105c03d8777106e004c73684ff09ea127c77285b31dc5004e00b80451af23b9c20b80051c8a00fc076807b0ede1e643b98a1100020e240058e9d00063bb485781ab1d1a3b94245952f007a3502000c92900163a7400a8e051dc2000400f80ed0025007e0078edf1dba3efc40d877700163a7400a8e050002001472280172552004e7f38d78800300040078edf1dba0e1423c801310421e6a009c00f1dbe3b747368001003e3efc1f8838508f2004c0028e45020a01b40058e9d0122005c0018d0f085242bcaf882c51d1a3b648518ec3009610d4411875d03c63b448df836b06da4ae200fc00f1dbe0e1423c8d44802739b476e800f1dbe001472280171af200fc30b80131f7d000673680011dc1004e40b881b1f0e1ddc05a8eec800300147228105001e3b7c76e838500da002c74e8091002e11442268e051db605f474681a3002603b40798d791da63dcc12b825b1dc63b44761800103c60062009c1a3000a39140828edd00163a740078edf00261e6c3ce87ad09fa058c13385431dca06d448f848f1dd209bc13a8ed304ae3b42009c1a3000a391400b8eec8017005c00581a11dc203c42db81cd0f72010c0058ee10b6e03c400a8e05003e3b6c023844b00ba004c0498583038a003c76f80051c8a0e2406083cd097a15fca8c915f032201247368507007e38d2024c179022a25dc2e68cf703fd011e0058ee10b6e03c40078edf08f6068400b849d293a0732021c013002a381476e80430ff2185a021c00f1dbe0e1440a85991dc1007e00980151c0a002c77085b7001e3b7c00b80bb1c69004e0058ee10b6e03c40078edf08f60014722801707e2007c76e80131db601341c1844d017612646bc88310846202c73c8ee28027007c76e83f100163b842db81a1000a391420f84211dc6004c6bc401f87e2002c77081a1001e3b7c00b838500863b6c00f8ee30b32205c3dd90d48087003c76f838500163b842db80f108f6113424c8831102a166200fc3f100163b842db80f10342005c212801f1e69004e01f830c8017003c76f800b08e23b82005c0471dc6002c20c8d79002a0144702400b80ae3b640cf80471dc6003c76f8091000a39140058d79007e03a4021826d04e63b4c00a82571c09002e0028e451dca002c774800300ae3b6402c8069009209cc14481bb1d1a041c0df8e6d033e011c77180171dc200542dd87a11c0a013c76d80131db901a6772806d1dba01a41b7404980ae3b640238ee3033e)) (q (ReplayFast.packedGroup 6 0x19941498129049a037c58b8ad5047a47b4a7c82a506061bcc79194d8825341dc7398118822f0c8488785a880271d3471b811128c6004c3a686e71f52144408b85a915c6014c03c86cd162e1b6c385861102ce005c36494571eca2bc4583839b01a620fc41c8b11103a3d54a1886d308361ca439f92c6822f004c3a694630d9a1c8415786e70e0a0b14366910f23520b6471b8ae31eca00ac0c1817f030a31c41e488988027518c3a686111572575410982f900250446aeb8b150dae10bc00b86f9111a21ac3f6811715e2355c58881110dda1b3c3a385e10ce2165c31a8e8923321cec11e80df06423494185811f854a1b02088c6110442044208bcb150dae1be4446886b0e8e24442378f650b0202cc58886c304ca177431582010dda18041cc8e89208e11941a6843b12450456a318ae282232ae4086c2fb00bd042e48c88fa820f059c6da41058956445a081c597047a3e843a140f780be05d2072cd03219a04840af8d0681c7335c47a40e18cf619da06fc0df01c203945e580f7178e038cac8801681c703840728bcb01ee2f1c92d85df01be4cdc07184bd18be07e492340f781c62cb4563864920610396a3180de81c3038c56380df1792518c07040e381be038ca318bca81c7038c10c80de81c7454405e8bc90dae1be444687d910d62b1c5e680e504020af435382a501c62f1c3678209041603b62f08e7481cb2b1c0728167017a36d400b80ed10761f640398d3702420e6497940ed975a456c10b40e5958e037c0758bcb01da03dc5e380e5017a4e048208bc929222f3207bc0df01d62f2c05e8ac72b22305c5e482010dae334a076c0df12a203b48a78bc681db037c0758bcb158e334406f80eb179602f4090852b01be0a7449d8bad177a198c386843e81d71b9c8a440e38c020f5c1cc8d371759037e06f8bcb01da038c5e486d701ee005c56388c314a5038e07580df81da038c0818bc901be3d02081cb9f0c8a03dc52980e301da2e7c03c86d301be35d207bc20122b6038a076c42f291223ec07140eb964a038a074c5111cc9038e0718a5281cb31ec44640e381c603942b88bcc81cb038c5cf8bc7158e03945e585250c8e1bf4446883b01d215f443582051a124cd409086a70c020e6469e40e9802e059c1cf84e481cb514c071c0e317962e7c5e38ac7175a198c1ce864b040a181443987e10586294c0929489002d038e5d68ac71a8e2f1a070c0e11796190c59682130c220bec1b88001040a087c5e340e197962cb410986d90c864804a14832105b9037e0b380170402518c7328b9f0a22294c563812525f20e6c2378bac81971f646eb40c18606398a02cc9a911d1014e02980c1146e0164aeb8a3a8183014c04fc74722b619c404e405380a6037c2378a3680a7032c51e8a2f00a60384060809f147103863a686cd22b6440443e81610dca1784ab483cb2a9248f488f838921ca348c12682d50571014e51e805301c1032e51e80e3145e014c06540e381c60b4c06f8a3681c7230451d80e100b20ed41458a3681c328ec47d8059146d032e22580cb146a533c3a98577146e01646a68a3a8197112c5168a3d019628dca4488fa81bf160402c91551475014ea318a3b00b228dca67805312321de2029d4631476016451b8053123228c2029d4631476016451b94cf146a15a436788c123122234445883b0fc654e451580530bc244040388a39016e0e641d68a33098e263c35494d5144d032e517856b0be21c2c07180c1946e016451d80c127c628c2060ca3700b228ec85c8a2f0a6228dc06080cb1459030602c80c0819728d40658e431465032e02c94571475027e51b80591476518c5168a310ada419202cc05922a228f202cc6f52a7228ac06f8059145203849228f950196160c0e28a330b0e28d42ea809f0cc628ba065d5390dea037c5148a2b00b21c2c45f88bb019641049228f950cca223444b858309060684401896520ae28bc13780ef03aa401a071cda51471038631d80531471037e51d8a2b00b2037c517848d147218ec9bf92450742160c51892d31caa198c51d863b1b69037e460862b014a09245c18a330cca161c8b08a350d5e171a065ca3b145601641a940c1a8c628ea05dc4ad071902de71d860a816b3c2478284031b1d028e36d93f6813f4d0c19286d50cca3eaca358a950ac214440e2917c813b55e4739409baa8a48c203fc1730aea3cbc9f887470d661b0c6f08e4b21161a4a03dc68512b501de0e48d432a9d01d62f082310412082c6658447007101c6252909e80db12b45bd909926ce1832034c7470d25017e109800080b30c841948325144e443c51440538cde56fc17e805280af01bc25d8f2c80a71bd41819491147a1b54adf823d0cde28ac45f8f41146e192437c8f29111a222c44b87ed1eaa200c246824714520c948d1923f20ae54aca7c82ad1e9a3c2c0cd8483052a09bc1aa8763037a39f2028d12f1e4d013e2528712808f160405983b920dd01160568260807b24d46cd401795fa005c00f80451912456caeb953304aa011a00fc01f007901160229463002d011610280170d9a059c619864b0e9a0114647870b1a4e198c7b28c5c807b54e401e404d8c624572025cf4b25ae0972024d25b1e820a3403190d2807b38b401e8c8916c601243f287d91bae2bf2024cbfb16c62bf464595b5176a0a9c02594d50642) (q (ReplayFast.packedGroup 6 0xacc15886bd018212ac2bf81e7032a265412c865e8183017415882b3012a00e42bf955b041901762bf805d045614ac110821124d217bc25584e300c6053c25584e322ce02cc49c91b9045205a46b18da708d10176115852d044236ec37984ab0da2483402e80c10c7108d669687ce80bb08ac10892690956079c90686d109aa0174390861b22d2098c32b8ebf096a3f1a115c211257d0886934829f0bc217bc08c86532481085ea04803884231bcc934812b0bc212ac36880b9241a04b431c413f8d860912060c13f056600cc37980c11a9507fe36783b1108507ee05e93e927b641220fcc0bd19be412402985230221074e0e9837a83e30ce418d41ed831a312428b8c3680ab099402a9068816b04cc20680b483cb40dc06f41e1854e51f419492c5044a220a0e7c39f058107363f082968397049435041b9a066037a04ec09d022a01b204ec06d013a514c526409d94ae078428881cf01be01b42b581b90cca073401e8495013a29544159011086221c40e581e4813b1d3404e41cda8c601b20dcc1cf01be01b40e68495037107360e780df039a296c52b86db03c214440368533007a07b42c18727232e33820f6c1e100da14b40e780df0a6600f42b5844b14ae0794218882b2ade29520f2c1e100da14b452781cf01be073452d8533007a390c6c38a5083c3399403641cf9c9a01b20e6d5d700d9072e432858319c101b68a88a5900da29540e581cd017a073c337864314ad07360e6806d14aa075e8a888fa839b07344498877111a20ec0368a5514b2072c52686cf22a2296c46494cf01be15ac2f089190432440405b8a4f1ace295c1cc83ad00e2131c52886a5131e28fc0e7866528e1073e04e91990eaa0d4403741cda2a2296c8208a58839701b452a8a590bc2072c853864d0079072e0368a550bc2072c527915114b6296482081cd01be01c484a8a50839b01b4a678a54839701b447f8a5480db29640e5915114b6014c820888d10761f6443581cd039e1c5c0368a4f278e0746979812100e6080415d406d94b2072c0e6915114b617c4059858120822254432888b1eaa2324878859100da00f406f8a510a3e4b2c4ab8665038a41dc74f846d237235b406141cf94b2333c02941cd94b2014c6a38a4c839718ec3238a57043200f20e4c0bd0df1070636787471c7d06f62ee8dd7040a18fc91241b9a8c600f20dbc587042906c610282c307ca38e43ef403d836204a40db803d03721c745a3403d836e06c409481bd0c1e560401e41bd836e06c40948631007b23ec0de81b7060629e405e8a5d036204a433885972922523c8cc91ed14ee0c847158001007a1b5c1158766837b1d540dc81b7036204a41a088fa837306dc17f8a4114f206c409485e122b60bd471692db249629da0dbd53914ba06c409495d714f6456c100874d036e00ac52541b1836254e452e41b1836606c453c874d0d9a454453d81f7036e292c246872114ee15842ee945314da198c31f8e76836f014c192881920663ef414987d7047a3d54adf8a771f9647820d8c649036206ce10280528363454453d9041111a21ac3ec8053097e0af453686a7278e18020d5c6cb140d068e2b185872899066e331856b1a750646435820509850636290851b002d062e192864083130804719417d8a3237320b8d2bd04bd05960d99118818715fc0614163a0c21ac2066c0cd1ba5055eaf38f3082ab1484a34415383722682004c683001105463878e8081a71b1c069414f8bc23d120a6c46f0be5052e2ae88ce82930c9468b4147859e4f120a1c2cf206504f605e9040825304a409e4139849a1accab190b482532b9409c8ba102522d346298329054e123462794d50fce050c3ff8fd482870934699811904023c6c83b4129828604a45f1414382720cdc5d04129828604e45d082af18a2132c0944143828e313c366814302722e848aa82af049a454c8d48321029222d4401835f05260614836414998a647848048665187e153c32e4147827212345d041439b12311a09ccae502721d341549457187e39347dd8c47186a484453a4139827204f6a9c8be28273314c62886d5060a04cc05e86f9112e200ca6b8201267a4e2c82b4137a9ae4cf43b38201271504d615389c3025f08947cd4129817a314c1a98b830cca04a46238d890d5e4582094c58322e60f12093c7ed1c79027604e915a822f2ddc65c832918210446a9c801281cf0bb4887406990762124027401380262c4c4888111022a2c5403480bd01cd01a633795bf048e49b403482a10b4d039e0098b1301ce045458a848d01be2b543c78b16822b19bc9c84111802638b458940e780262c4c33790771222039c0888b1124b60bbc716411180262c4c11180e795e2004c589891102ce005c02b8b1129220e8433186c900262c4c24680df0e1e56f421895bf047a2b5458b85a90f7e1c6444f88290fea210422d845f061e53e407386a91e1e1334093907280af56fc123866f20ee56f42f3848d2922496c04d8a21129e1c7402b876c8027004c3218b150c8a0452009c61115aa24340888b170db6004c58a933b111a222c44b87ed1eaa1f8c401811715724d2c97686650cce160c09480df2a56415c7a688e1034203bc0f24129849a40a4ac9916116223acc35d862b1d223cea08bc6110026044458a933b112e200c44687ed162e2b5408b824906be) (ReplayFast.packedGroup 6 0x5ecae78187034a04ac0d041a5825e52c20d0cc7d091a2ec20bdcb57020205ec5b041878ed2191c28a86fd111a222c3f184a50c5654e4ada80cb026b2b0400a8aee820f045c315810718462d5428f8f53111a2d540658aec820f041c3238134820f04b408b85f122a2009c083848d186d04d60b38dc4825b059c08b862b2a721bd4a10812d026a2fac59c8bdd0cc614bc36c849509ae3ee45ff888d104e3fd422d41358c5654e409a8969166e2f6c36c86470ed243dc7dc86a5094a22345f6812b10d61fb42ba83ed0bae00545fb860112462e2c1008ddf04b904d6a9c85f10cc614bc06a84d70c8e009c2468be4825b045ca9c86f52842059c3158bef1ca6005c5f086630c8e373208bc12b025a061c04081070432045a083c6632a721b149c0937f205e223444b888f074208043f68803020e2dacae78bbb002a0b1c64341078c76041a08bc081030e04b4095862b0be2045c27988a8822f059c331953903422ddc08b81110e161b142c787190ed604d20d0c1a103262d9a0d0c6630652229458081938c9203520c3c081025a04aca9c8187182a300c06a863b0432307a0c3d539030e1b54096866304322ffc2ee9539214a2b420c3c167025a198ca9c83a109ae266c10c8c10825b1bd4a9c812b0c5604b45fb8bef166e04145f585152312222c7aa818117163aec75a95830b062fb42158ed717e5060600a8bed0b0e01c435e8214825b0204096812b07e218ac0b3821903022d8463e9381111a1f646eb8af8830354e4315801118c22d5431d93810652223492287ed0b06161c62d8575002a45c44e68ba8802318aca9c851523122234445889510923d54432801116ba24ac496863b02f62d5c9658e151712255c8048669034a23120bdd189112e200c00a8ebb164e0d4c455952b20ae05a63328583038a0a4c83b814e8023505c28a8f570cca41dc8c4888b1eaa4bb42c58583112a21942de83292b06225c40187e3112621dc315930d00ee52c40e281c7052609bc0a78c6b0426188400882c8829f15d450e8973217d04b6095862b18ee041400b82190c562d6419489b9137a31cc31d9381248a0d4c44b84830cd2200c1af8f9501de06848038abf022104aea9c862b02031d1c3388e210e961d0c5e78f3b11ee0c7a07acd1114b204945dc40c18eaa074c47240b58da214f467e8d18812b07940884083806e0832040c105013212ac2bf80950102459c0f381950166020c37792371ad653a428781af07120302041c0950afe02040ca80b3020a12aca518fb503ce070c89494890132053c7609237060206bcacd80f5080a04ca040c4ab0106466c082857f012a3ed4040812b291210bc04c86d1168e48dc2c88301244e03d40998351020216e410b8e49016a08d49488f8b030d04061c48d9681eb18340bd8100810704aca4484ab012a3ed42bf81050132020c5a39237244e04042f68231049a46a44d28391063a42ec6914083885e0264041923706a1020e91b84d90a2204142bf809509563ed40408121291210bc04c8301168e04cc0418b43167e10341118647166252d42ee888d10d64b046ca8ebb20fa2ec2041cf031b1e104478540818102020c07a8192812b05a4095812d012a15fc08280990da248dc0c082f90eca2d1c883860d1cba092c32c8995012a00e41c8824d088e04cc7ac80c522de267a0c0c16903020994096812b012a050401c8fbb0e9a04142bf8b471dd5070e7b9808301ea065a0b4d23702d106be2bf9481020a2d1a0b4c57f2902026418084ab03ce459c21781050da21c8408581af0386008c1c58389071e08c4099840502d2428c07a9156838712ac0f3857f020a0f3406082212796186a0d7c42f0afe52048b386d10e42042c04c8301020a08d405991b92286455c98c81af20da0d5c8e29235081a04cc6dd8e2b1e0d061e7c085ef0e0d05ee1c582308283419c13241059b8e0eec91390f10da215fc082824b20ee19d401b91070676331201bc0370bde05020b2c20d03e605061258228820300e44bb95cc8183173c0f3409980ba1af4060810104560ac41598099007226543048eea818312ac115805d056603041588101132a026401c8391252a14449f08fbb0afe04142238211088609ac35e823f0da20ecc0b4817b0cb6091c858823d02420abc152816504ca061c05380dd1d32050419f8d77133e557401e812903f62bcc6c185fb065e07e49eb93f927b5059612b81931b7a05946b1417b8caa441c12e410180ba1af415882b3018208ac15786f309561b4432c865f012e091c01c81c309b2136c1c483ab0e42495c285848f02820a24053817b1c661af432c865f05120954080417b8b2625ea080c48f0e6642ac0bd86030201070e02e86bd05620acc060822b0cb2197c04b803928ca3eec1cb84ab252a13b427a93e10afe0fa412386f30da2003488380b9038507eeaae8129048602f49f481fb0cc62b72121d3df140a2e945748be7065e09063318eb6838705a4719958f0302061c0e182df05a24b9a11fc2370cbe025c01c83af259908de04c90d0845704b4060c05d055e088406042298cb63f4c32f4221803a3eec0568fc7279a3afc8b48cc48183459c02e82b305621af425586d10182483401c8d1f132a0e2432f82470afe3eec75f84b50422460ca7494f12805084615982af06ee53c47ac41698ff2176404140c180ba))))) (q (q (q (ReplayFast.packedGroup 6 0x36c5128587005609348878a131522198c70680b31389036e00380410c6a24fa05fc08d012245048c889dd085e289203fc01f000e01fc00a895c80ff007c003898112362824046808f25ca04b498b87ed024208043fe8d7f00fe2712020c0071236001c5048007017e257400f8981002a27c40208a250ae223da05fc007003e2604046808f17aa4c5c4e2820100ff15ac8ac866322b6284a003c01f1c9a001a020c329011a02448c8903f2b05001ea2b804100fe036c05f8091011636140bc8de71c3a45540c1817f000e38040a28e1b0b6e238a06dc0bf0082515c07180db01b250542448355022e10ec0b140e381c601fc05f8e610082515ca29816281c71b9405f804128ae19549cd86cd01c6461c08b91c50aae09da08bc0bf27360104a2b807f011a02440458dfb1bfa37c4392948902f9038e32a9453017e0104a2b86cd2a6a3da4946916302c602fc9cd804100fe02340458cfb1be6023404594891aee53c49998df11d7a100205fd45700fe023404586e5017e031406c81bb036a06fc6c28e49031e37a46f28f691bea3cac299916f1a5e27dc6fc40bfa8ae1b94020807f0d9a0234045808f017e045c243943f0b5600d494080e306ee37b46f7865505a23ec208bc6e50d9a36147ac91c50aa600cc36081310b5610bc3a281170bc228044bc891313a61bec47341318116024406d848f0916179c09887e8817f23542d5848724690106a29945700fe1b340c980410dc250548b1824d034a0c547304041832602fca2b807f0d9a022c04781a1035e01041268e611c1a054c0cb916320da1b9ca59419780fe022c003808f2522382c0cb8dff0b6e15fc00b88e3024a04420d7c07f28ae064c0d2c61b0056564c328856e83430234045808f1d4209346f6419380fe022c048808f049a3822098ce19043a381a05fd45700fe186c01b802b227501fea2b807f02621d1405980bf1f76045e0b3808d011e061408b89b7129a41ec4854117811a0244386811722810616046808f1366252c83d8908822f1b1c427811727d6241a08bc8510fea213c36392e527d6251a05fc07f02621d140468091017e254c4f4891325ca1fcc7dd884f2282274a05fc07f02621d1408b80a701661b348de80bf0bc21b84366808921ca08a432d9281282a1a2474c8cd680ff01fc098417ba352093415b831d0696016203fc0b300fe23da098c11701660234048874d1f76515c0bd8185005604c44de8967136e46442c3884f11664bb449682af235104c60c98663140225e48d482af0261064e0c98167011a024404581a113ce005c8a083a112f906863638091011606844e583a108be20a497141a1811a024404591910b0e213442788291166117c1d0896b25da46a415789308327023450089e913a6161c08e4185a5c2059c046809113f2271c4f186c92282211c44e86630056285a0bdd4570e9a3eec046809102f605f64b189f913c6450442887f525ca24820bdd45725c21d347dd8167016605f40bd885f030a26dc4e586c9113a198ca8689e8830b0234048919110a21fd40c2818792864b944804185811a02448c888510fea161c04791a31296370c463417d811a0244047897513ce037c00b8faf2345045e3a6811682f70234047902102f625bc4fc91a3129905ee8108847011a024404791910a96464c4b1416382f23da436686e51a46143c8b180d90aad04c6046893713a6532c4f44117830a0d62072c53b0e9e45f44ea8d9c80933bc447c401f803e01242988ed4819b42347234049803e531c357891b00920c842bd81db0eae022414f93871c8e257409680e5024203346a880dc81f3533c50940499bc6007e07c801f0092045c478412ba5ca246a08bc01f01f201244f8891b022e48dc4ee4117824a145c8c740498256058c08b8ed50a66158c048808d009215242a586a90d361a9425191910b061b2c76a87510d9a14b437289e327fa414490592f7129624c419085410fca0b34098850f28921a0407183ee80933b543a886cd0122022c425884d10da20a402487e91b4214b44c88f651366125420e9011073244044e940499daa01242998ed50a5a2642024ced50ea21b34048808b07e214b47b289b3092a10741ce82f70092274a0b1c16302f61374483417b9daa1444048808d1f5a0e6c299890482c702440469141109620f476a85111f5a1d44366944b1eca235c1cd853311a104ae76a85110ea21b3448588dd0a5a14cc0b389cb132e04940958f65136d04ae048808b025504b63f792e4803f03e450489e71daa14442968111003e238c092918e81f3236c07c412b892a0e6c267943b08b9045e76a852d121103e608b81730aea022404680910116023c3aa91831bc21acc67f8d0119ca121c0f8865501f2490208bcfa31426246c048808b12ba4b943f8882902c63a544e289dd02ce2762083c1c712ad00e60408010804f1aec25884ad095e00dc80f90f90071004608b862b2a72059c0968011002e522c0138b59184e4e743238519111a222c44b886b10761f8c4018101098e31dc35286a9296204bc30040278c56004400b81172916059c2f8866326fe009c323817c804f312424680268023041c0c98107025a059c08b862b0be204ac8a89087004e1234008412b820e0e7c3b486a50c8e145437e888d10d61804100812d112e200c44587e30fda1294354862b2a72) (ReplayFast.packedGroup 6 0x18fc9c14043804e019ca5d8a8700a6010c55486632059010e167806b004e019c029835b11e623b481987d72042015c01b810302ea1cfc1818ab10db6010c000406b91e60032033c0670ae22ac2033c067013a0c94320805280cf0934479805d8b0211bc929906f0d863152013c027156201740e08aa880bb009c55885951546014c02e8a870ad6198c0408a9307421a84024820501e901760138d2d1561011e0908046804f009c036804986b60052013c053064a009c3208a86804f014c1ad8723004e198c55485e10c1639a4a994027809215b401386d1152501261928eb700a5009e2b5801b1545003e03580670475001e0248007001e223401381c90dae52443f44049800e003c446802703921b5c3f480bd0dfa04f404c89e30a2a2f7c5064027801e22340bc40118a3a01b2007c011000e01d41008163004e003c31a813d055e01744f1400f80ea0804013861b1a66058c008800701c60d6c0248015015a02947dc851111ee038c1ad8015006e0a4c12680bf0cca0a0c77986bd04622584498800f13c50126071835b06922792013c7ed01c602340478027009223f2013c08f00ea08040b180110fda1f64003808925ca252c4928f5324421444090915b025618ac01394a2811f01d4100816300221fb4003813d011e4b944b1842f1295023e04c890880eb0044003808f0fb201d4048808112124e4c49840a5800e1b640408930812300443ec80070c6a04f40e493b71241023e04787ed0fb2038c046812d1de24b9447c407582c6054c0488075023e19c489e409182a602440468849228212f43ec811701f218d49c9893280eb054c0b180750d9e178410582091cae15d485f87330e6239cc8cc819904b21554089819480eb01d40a9859500221f6400380a5011f023c0e4407582a616540b187d9011218d403a80a482a7038c1ad817f002a058c0c288270fda05f40958153031d05f60b18185097a004400380e306b6022402b817c830b047c2b981838d9e468411a417f812202344249141097a00443ec800701f227e49c9813d1265058e048808d1092450425e801101c60d6c003915b030605fc0b1811713f204f44f24183812202344249141104e1fb4071835b0306054c0c94163a2b612f41a4817f022d04b647e93931249023e3f687d9011a023c34e8311057a23f2052c007007204b2045c16f0c19007e0e291b8802302043f680890022007c4d9816312960294045846f13a5022e003801f002226cc31580bd112e200c4e5890910921f64003808d0122061410082bd1ce21aa438b854a803f004444b88031092001c04680910116023c8a0801f030e065c08f89e9022e093431580bd0166383a08fc2010112029408f8089014a11043f687d910d6001c15e812b0c561a9c96680bd0a71065e048808d109245043f680e306b6064a0c3c091011a21248a087ed01c60d6c0c38193936e00540c7c94725ca241a0c3c091011a21248a0817f13d2061600380e3022e167c315417f8fda001c044809101161104052812b0c5602cc05e8e1e823f1fb4071808d011e23f48d18ef1061e248447c83210c65007e3f6846f0be2241c972801e80230044048808d109205fc8a087ed0306080408f418381c60d6c8ad8184823f112c3f687d9023e060c9c992e5126e00ac492418390921fb40718089011e244c47c80f91e9a01d447e411f830621243f680e301120234047891301f21b3c2f0820b041200ac25c88fd2346248418886ed023d060e003817f0122023442491410fda038c1ad92e516a2060c0c2c9e9002a04aa0c1c0070dea00ac036417f8fda274c48492e50056252a008c44b11163d5444788270fda038c003808f0cc6054c0bf80111262060c7a6934b0e46252c33280bf81c60d6c1269593002a02fa0bfc82702a6198c225888f02fe278c0c181670c6a06120bfc82702a61fb4071835b011a023c8d1894b002a001c331888f0d8a05fa0c1c0070d8a278c2ca817f858e272a0becfe10fd105e60038fe11c5a1fa2071d53901c5058e972890882a702440458663235d04c68c880de825b24dc9c989128257244c9728952822f21243f6808d012203e409592e5022d04ae42487ed12964b9407c4117a282253207cc08d012224248a0890a81c7038c07c859d130903e6003872301c6533c4bc80f90c56259c33189010ea615ec046808f0e423eec09c896b143e250a07cc0e30ea615ec003808901f2261409e888d0e421fb41e786af0d86061c9c3906d22a6029c17640f9862e038e07182cf12f2081448040e392ea001c046808f01c625e401c8901262e250c1578635002a454c4c2896f0642161c5c140e39202023404793170056250a06dcfd120ad02fe7598f3a80ff1b1c59e4041849a46a48a9854f064248cc32e401f928e00ac4e04007817e007c00a800701c6271405f80410112024404589f100fe159c42688290056093401b8a1301b6198c056845f073a0e844d589dd0a6a076206dc0410116023c06d40e3817e0104045808f0166093406dcced1b1102fe003895d02561fcc427807f13e202fc12989c4817f001c020812b20421c3c04089dd0d9215b444e866301f101fe003808d0122450404089dc8083001c504891b00fe27c405f88510fea0104972895c8083001c48d8a0900fe27c42b1870d0d9602fc427889f008224fc045808f055e)) (q (ReplayFast.packedGroup 6 0x75c094915107ea03942c08099006202d40608163009e094c0b04163817a5084a16878f1a9d0306126805c809f059c0248019111a212441d804f018230ea0b0c1670032223441d87d910d602f45708c31187a23340a984c103a103060b3844b0092006444a886511163d544468849107602f40278041005e26342c392cb12ae2e2492285c304f616f40cf80f4816b16043aa87590e4202cc0a6829f1cd64e1cabd80b506d203020a6c29921d5039604c804903ae0fd400c888b1eaa223c44681290d8a07dc0b387610cc6421c6138add029a0394a9c910f091a00541908c2b201230920a6c0491d362b72091c3251b6d01260b094cf02522ba40248c4303ee164461c84a50aca3624361814d185a1d043318f0f02461a820b0cc4b15d205844d681f7091a093401583eb00ba04a40cd8c2c82c305840eb8ae90092310c09481791896158c0bd8163185905ee024915118b205e46258ba515d20aa462189ad0b0202cc4ff8be7053e050401e80a52422030c61c4179a2a22e94574817917ce0cbc0bd8641185905ee8a8832f17ce04a45d28ae90092310c2b3824082f32ba45d28049188626b414f8615187250e41be8eff0e8214442bc81dc82c3075c099404995d2094c61680490aea2d1c0b0812902c7198c8168ba482c330b489f856b0b22312a024c24d00922f9c3aa916a82bb44bc3e74155825200e66c4803880b3024c05380ad02f605bc0b5805882a702f4532414b8a322a3209ecd691e8e219a097c57b0e4104b61498201143904ae46c87110379047e7cf85be822f1784a44846f0c121d34a9c80b728621b3c43e90d3247a0be473a816105aa348a089d3850295040e00c8daa81fb06e408840e98bc2332c12690e5199a2882055c329054e200c3f0876b06be04bc9c9404181562ff4081804081572b44055802b01d1017e17c805e808303f45ff863f15a203f45ff85dd0156010459c80391802575c9c987dd0fae21dc3f186df1f6651c41908fed07f1010607e8bff0226300431f874d0d9a1774055801715a2045c5f586630bfe21a44398f550fc240cc5c682af0c6a443c3908c0306421b6c804804117f1045e08994531801044e07e8bff0bba1b5c31d801907ae22344458beb0fb23d540898b8d20662b42089c0ab002e03f45ff8635221e0144601832120122fe2055d4cf17fa02ac081c20515a102ae7268c0102062ce400c888d10d6533c5fe80fd17fe18ec2ee896d0bfe1804331839917d60c5c7b891210156300c21d8ad11d36039c5c641039c9a3004a678bfd01fa2ffc4408ad081fb524408a848d171a19bc6018ad118023a6c5fe95450d2103a607e8c03020630043a686cd171a059c08b8bfd01d2044a08bc2051a22198c7b28bea8227005ca2b8bf90b0e2e34154846f17d6456c10082bd0fbe2194670946317b9040e5c68a611d3633cc1678bfc81fb2e34aeb8c0114c252445ff86d70c861bdc100820522b62ff207dc1f71ab5007e00c888d017a1b144338db50e1a007a076c3350fee03b2008c6f50021006607d8019039202f437e904101fa164436b8ba281fb2f7c00c40fb8b3a00668a88099017a1bf48208aa4802300445dd4007800e006207cc0071fe103d6003878481db001c81c40eb800e129a072c1f7173240145cd40e38ea6033609f87208197048403940a5813214f2046c11121be037a025d2bd009501563fc805481131c8caeb8086810b21bc0354023a2a2021a00fc023195e007c62280851b423032042c023195e007c6228089010a32a2044c007161e008c65786e7003e31144fa827d153a4e6464381671946049428b81c7011e1e943fe886102b250dc1b080772a9e3a0c0d4826d08ea1a1a043c023195e007ca318c44810b02140758c8680472c3c011832d08de190c3b68cac8047008c654915b0416082410086cf003e31144fd837116e6221c0764023840a02141b88c8701322dca00fc089004632bc32686fd111a1f640438ca9011a2dcc58782051d5240cc0908bc52a72443c6068321097e3d3c00f8c6e811b021c6548023195e193404486fd011a2232043c02307e223ea011c3f1019a029458780cb00460bdc5b982a71daa496c1cc852d0a62321c0b38086819b23ac01140a59c9a03340b38c8701960be416280a4819b303401180cb153a01e43718089078214dc6378ca302aa071c43187a7290e0572065cca9004602149f18c86817f084c32280cb040a08e2011cb0f017e32a43a686cd0e4215840118fbb190d02fe54e8079195a191404483f10e9a533c3698dbf0a5a321c0b380a5058a3602052d4cf19462a740448b7305ee30345878091838e049404787a51fe5023e09284c8811b032c5874089953a14942908caf1c9a328a043ca9d298651b2042cb0f040a12f44fd808500461c5c2b0816701ca2a74a6194ab188902165878caf19a2510c54e4023a8c631141cf864b0362049454e40218112021c07d8eb101fa3bf406480c70ff2384c68d80850c62180c01080231d9a39441f7929f0efa08943ce80011e02086c73e82e309f618ba044cf210ff2384c78b95810e023c4203dc6ef254901d612685e700f60334a644027804e54e45354067a0660272021c04d133d009e021806d091a010c0368067150e05d4013866300562aa2013c04300da009c0338a871536014c36582c710da014c0158aa900d7) (q (ReplayFast.packedGroup 6 0x3aa011c081003e008c38580c328c600c4325852101d6066ca298c5a81ab013c30d40c99c9a007a061c01f0186514c53f40c38102112c00f8e4d152e50140118a8b01220e84102807e816b0c940d54091803e393405a80c3019202040b38c831532144c04840c981f2007a061c117003d02d606c801e813f518c00fc023027e030c04f9539003e362405a80d50246301c5b68c9d177e032424682131949048e05a9539003e1c8c2378cc9021600ac2f0953303fa0bec02b8b2b05ce2f0400040d5816a030c584802b158902d609f809f003e362406180d5016a048c5b68c9d010227bc6418ca50a2a3d82091c0d5013e54e400f872308de33240858057156e27bc58540d58186027ca9c801f0e4625c46038b3b08de042c02b8ed7181102d6192809f0daa04dca9c801f0e460c141a880b501aa190c04f40d5827e030c04f9539003e32945b78d89028e327c17d80c9045a335205ac3250552030c04f801f2b7e08f4a7c8fbd0fda08043fe915b20ae2db411280b4818704fc04f8039003f020400f404d827e02cc78a857f009a4684052404d81663c549138031018641dc02681e8803f04fc091809f017a0064a9c801f1b1204a44b88c07171e010460280c101aa0602094c13f003e362409181290256489c0608167013e0064446883b0fb221ac05e86d50e162b1406f8bb303a2338c28a81530d5217d2095c9eb01822efa094c01f0246027c00c888d0e1604a40958ac5175640145d9412b806e027c05e86d5049a0ffc8874129827e362404f80bd190632745df80370a2a09348878fc90231007e0918129060a027c00c888d0fda1f6405e87232a721b14819903704020484039812b003e04f42b08048825754e404f812b180e198c5f6412b803222343f687d9017a1b5419280490e3a40ea094c123013e00644458f55111a1fb443580bd2a722c245698afb064a1e3c68b843715dd048e09f872311f633243af40efa082225c401888b1eaa22343f6955f267a3ab491f9057007e069c13a80ef090635c204fcb0d013e329c102812280ff198c3858f5d039a01fa091c1290046048c636809f194e198c586812b13862dc2095cb0d024631b404f8ca70cc604a40118d1117861c2c094812318da027c65386630d8e093401b8337221e04649d08c0a8253048c0408c84813f00ac5868bc32a72027c605953322b639a40434127827e4ee2091c13f0b02460c0938bc30246302c19286411619049e4f980c0824704fc9e88086821f04fc7b24109873e00c207dc117180d03e6a31803081d708140e740e5822e2c2206cc1171939032615383290db2352444194290b6a1dac9f340b5a852372c3f28665024d02ae36a93f7103240d4962848303c61f4a045c1f52bb5021606c80c9224901f6237857b244e16443a991a1029a1abc361810f270e245203bc32520e500ee2ba80b3087a0ea423540318062393401d9489006100ee03e803a80ab0c942c380d1034600f62189104807700f48a8803b18ae01dc6208c3700aa2b9c624803103da04947e181c705ee2f9203ec115006101dea2b803080ab38b402a405f8d92161c0724055810200ec5a780b50252454462b816700aa2b9a02dc0ab0e31015601d80310d9a08144e186630e9a3d94615403b80b601dc88783210076454402a8be9016a04a436389b1011600c436681f7009e41b4149805f1ecd01de01d915115d62e9c05a812900621b34813805f8cc61d347b28c2e80b7454401d8aeb007645445a986df00aa2fa405a81291bae1f743eb88770fc636b4ada8fb30cca3bbc5d34055816a04a401d915100aa421c3318aeb011607dc04283d280ab1374018403b811600c40fb81170252177402a82010c7e39dc018805b022e04a43a686cd0cc600ec02f8f651849017e46d8030807714fc01881170252198c3a686cd00763d9456e403b8062045c094866300aa016c7759061141e0ad414f82010bba1b1c36d81f700be2e644c3803702ca0aa4819811900761f743eb823d10de1aac80581eb01d5016e01881170252015402d874d0d9a01dc3318f6517b501de018874d0d9a1c8408b81290c7e015410086c7235a21b407d405580621d343668f6500ee184403e8055159901f60188117025218fc03b808b0c2207dc02a8f8517b501560188117053e39fc02a8ece80ef00c43a686cd025e01f4018874d0d9a3d9401881170252022c0fb863f1a76198c4c38c272912308c01e8ec5038e023c09287a50ffa21840ac8fcd00ee3a0c2e281a90656162407a407d8062045c094874d03ee18fc02f8add1f760f0c56f405fa8a600c202dc05b06b60b1430892bd00bd016e0188117025218fc3a6808b00fa00c408b8eeb040204a431f85dd068a1d3436d808b0d9a07dc73b86631f763d94726945718462b746138c2502ca12942c3805b01f22e64887906d06420a4c961900881f30c94154887a81cb129443d407d80621b340fb8ab31a76198c7b28b44800f081436d812b04260a9c194800720464f1403e80e51a91001e19482a70db6177436391e128f622bc45888b5040e080c2fb87d9110a1f9c43a88030c3a4884084914d06c20e1c0a2819d000d039608486690cce051407c40b5822e00c2045c9890061013e05380ad221e0abc17691a901164232024cead038a048a018c1d722a201240189539026604e40aa40318092) (ReplayFast.packedGroup 6 0x6444a8865111a20ec3ec888f0d8a003c00f803b0e1a019402683271cbe01dc092903301aa01b2007c0110aea1bd4a9c830302ce0fc490680bd015e414c19380a7052603847908f291d9a08145678477017a006444987c7001e225c40192d106ca067c078827b01e9029e132825d014e42b44aa8285198902be37a95390606059c0088019111e223405e86c5005e3b3468e876103aa17ec0c88aec8077454400f8ea3007501de57c811100a6041c567404d82ce223441d888f0d8a1d8403285fb064e04ea01dc6f522a2006444a8865111a0044020802f03aa319453e8327020d004602680110c5602f400c888d04024f1c2a34011802217c401d80698b0202cc43c8072807702643154011809a18ac00c888d00220abc01d81211d52080479c403ba1e216040598019112e200c4468849237206548c6815f02d6007c01d80ff017e01a40ef8f79228100ee0b780b302821e02008d0f1009a18ac00c888d0fda1f6402385810166225c40188490dea01b4008803b1d52048409291b9032a057c03481410f0253fc5bd843100fa04c400f4069838a0a4c05f8076807708140264011809a18ac00c888d0fda1f6402386f500da43c48a88581247220ec5dd8011024a397c00f80af00761104034850480ef0d940204069849619e2026c3f5024e18ac00c888d017a004c076872300ee0c84887804d01e601a40ae801e81e701043c78ac2809b17c437a804c81db049c009862b003222342f886f504a6007c0348571160a0136111804c80d3158c28a806880ef00644458f55017a09247ec931f0cca01da075c559003d0236291917f24ee50dc0e3810701e609b408f815b035a161407640878cc63faa03dc53f0006395a03bcfb7003d01d61cd803080b302341028110806701d402c803280eb01d403d8bd080eb016460c808700b230642c0807480b301dc075805917a103ae03d8723022501ee0138b1b055201ec00f8cb32422046a03dc07b183203ac3a3807799820fd403b4075942a0cdc5bf902b024609340418037298a02b4022904d00ea0a6c1b380f6806700cc60c411b8102324a089c59d198101de659812f00ed036e12e82471c6501de0898c790102059c6be8c9301b62f4408d8cb30e1654ac03b87fd100221244328129003e385c2528545089e1702094c7ed142a15d41f685d712462c6c15487db0c3e4382089c0db17a2046c08940db81b6046c6598a15025204b615781232352013c00f815f20da04cc7ea40db99662dfc06d8bd1025204bc92740db823632cc58d80db0b0e560ca3e88af116a08043f68b4081b72c6c08d801f1a1615d425985830ab6057c06d812d1111046e1ad872302362f5a099c7fd0ff621247aa936b10fd04be0e38aa882571b2c44e41298b5a160c8b98e16824705cc2ba824d002a0c74a628cdb0671046e1908329221e2dfa089c6411635036e06d955e80b328542e980590c6a0cf40ba8171021a2dfa07dc0810791011e81990370402011a07cc13f226502e609f80b8803704fc00d40eb827e38fa072c13f1a09038609f910681b304fca8140d3827e499a064c13f131d02fe09f911c817704fc7c040b7827e1b0204fcb2305522f62048c13f0d76262a045c4d10119022601c86f503ad01be2b9801e807304fc01c802880a304fc01c402981024544a9c8031141600a458e95390062282c01480532a7200c45058029157654e40188a0b00522b5c09f95390062282c014915100de225c401888b1eaa223441d94b126964d7497682930cca07140e3858320ee053c00f8aff0aca04ec0348d8918e100a68a8806f11161f8c44687d901121b54028802916ca286c020405180de225c401888b0fc622343ec8a471852299c9c99429044a52c2014d15100de22343ec8029011e4d4c597856d13da01445ad4089a2a22e045558abf1929021e09f918280f704fca4f406fa3122e42019c13f298d008e32680308007007c0118003006612cc0444033827e000c375871d0bc202dc66480331a6a046c7c8400380f61784001865900de3324043910122b61784001865b03de253c1d682871992178405b84b90e3a44043aa8f2d022605dc4bb8ecb0f96469a001c08b010e1c742f080b72202456c25980030eaa1adc39a908b1f2e044a045d101010e0eb403d871d0bc202dc8ad8cc900de43940f78504810f01ec05d80870112045c47d40898e3a178405b80891e6e193a044c13f22b607f47c0872f1ce5021e3a385e1016e01ec8808f99010e00cc39f871d027e00ac2f08e9500de1ad47278350810f00d4019871d1992141203dc71d0305008e09f871d0bc202dc664801f011250c425c807b0cf644f411780e120b6021c011407b8bc202dca189101011602047cc4023804601ea045c9952b79022600180231289021e09f86550c52046c2af4023869e022a00fc01f022e02240118c0700460224531809f006201e40438b3b003e2b4c17c80bf11d63022044c01f0ea254da043c01f05ee008c04f8ad30062007c5318089180a148404080870081022600f8091003e008c04f803114c62b4c020851b010f03ac07d40238046007c072813f0046007c3a68089010e1c2c08a8b0b0c7e1c847b28fbb0ac22bbc0698afa8187093418c8ef31d660a3c79d405b8e161b2c02d40918dce14da011c0c3003e032404080910046005ca318031031a)))) (q (q (ReplayFast.packedGroup 6 0x4d2c038910f00d9029e2c18d2b014d02b61ce8030802b0204a9c80c1017200549068123049a005412e829904c648340609539018e0354056899d1de652cc7b48d76802b0304a9c801501730d1c08040b7892a00c200ac0c1049a0fd41908015199203a200ad539002a56fc0628001244e177405c8663010601dc026808b0db6048c00f805f0b0e0a9409680c2802b005405b40b9ab7e031400085dd0402059c05c80bf1eb902e6adf80c50002080405c85dd02ce02f47ae40b9ab7e03142ee820102ce54e40958f5d1eaa02e48048015003d032e921800e818f0adc87140c18056489c06040478fb21fb4023403baa7200ea019c6db201205444574001800200ca04fc001013d009e0008026818b00040ba40bf8002443205ec0010b3502e60008b48816f000478f40b180024202057c001168502ae0009484814f0004a7740a58002247204ac00113bd02460008b96811b0004609408b8002318a044c00116bd021e0008af6810700045fa4077800231d2039c00115b501c60008aca80db000455e406580022c0a030c00116d101760008b7880a30004610404d800231fa024c00117b101160008cba807300045c340378002326a017c001175d00a60008b32804b00045dc40238002257a010c00112b1003e0008b22801318f40184001804a45440078037000200bc582802900410006017802322a200240008103111a1f64007915b0402535c01b8025272600a45944001817a190ca9c8000804700dc007915b0402454401286f5007240cc3f08897006e003c8ad820922a200240818fe100461ba464c403982162eea01bc00f006e456c10485e11992454437a88fb110e03e201bd5390112000432191510012003c2f0915b22721bd417d953304aa08f4100802507ea182404585150099000600785e10012456c89c86f505f600048a8953304aa00941a88b312aee3be2007d53900121bd4007814d002641dc10e801320ee34dc8bb807300c20c0c7c940138166043c2c0958f01c243d2007c3f50012003c009801f007201142c38037017a190c3128b7d03c22c6201bc013003e00e41fa8045001e31a401b802522a2002437a8103263e0c8459f82c500922e4c56b94d7040209fc040954100821af40384049a2a2002408188971006225443287a9004a003c98f8325011a2952022c0250012003c65889fd01be303c08886431dae4cf4a6b8b7503c603ba01cc013003e003c8a88009197e2c7436b8081192a4d3c5554013801e00948a88009244e004c65f8bd3163a3f8444687d9008640ca009d22707ea009400786d500262b2406f808100722edc100851527822952021c201007315d401c40138aea489c1fa800f0012004c56b862529ae080401cc5d707da006649180da802715d400c80131ba2014a00cc325055200e43f287fd111a006481e804280730c94004800f0fb21fb48198049046602f432180ab16f900968a8802b007209340228299053e0a847798025002a030435e823102ae3da40b58d7706390116126921924a634cc0228123010500e61fa8019111a212401c800f1ade0abc19b8015049a013c8d4801f26ee41b40af816f124619cc846907711d2197435d8781077a10c463491410a9232542c380168073002437a862d00720cdc1578d6f002a093406a910f1dd63e0c1fa805d1522407c04086bb2a3d010e004800f1fc22df201fc587002100a68ad91012862533cab48cc9017a1bd43e58099012207fc66e8a0321a6547c84982da8043002455a8ac31dae2c02004c009007e003c10c802880130fd4a48803f003222343ec87ed00120abc01095bf0cde403c00f8051054a222c7aa800f00860a7c12a80cb057e2c7456b8ac90b0e48fa028c111008e037a021c02100120acc15895bd046e02c4337900f055e1afc378803f0d261c7413280b9044d00861ef82d7007e02f410c8031004203ec6c84009808600242f395e701a6007c753915101b21bc405b84a30032223441d87d9007e003c0288065018a039c2c080b3044e048404a8fe3213e3252032c04300ca00242f395e701a6036406e95bf049a092c7ac80e50b0243047ee40658bce579c06380d7048e440a028d0bd0087179c75386f1016e54e401f95bd0432269c1e480310dea0c0c021404d8bfa3c9201fcf412b7e19bc17e403ba8120032017c10501320222008cd2b003d003e040805107ea02f400c888d10d6003c10095390fb24544008802f010e00fc5fb8acf17de40cc01d403f8022003c10080bd00322234435802f010e45443ec803f13922be481982bd17621a74027910f20fe41b201fd539001e00bc0b380bd003222344358201010e1f6400886f5009a03f428a803f288640cc036403f8032225c4018ac11fae33d482b803f2a5605a400f404d817a0064446886b010e004418282af009a04440db8134809b0abc05e8019111a21ac043889710061f640089443057a3aa4354812106c6007c8a28587150100be37a80bd003222340078201084e004401781d5003222343ec80bd22a226d45768c6520662ea48878321263e048c00f400faa720064446883b22a2004437a920d001e00c4026801f1f3a01041fa814b005e01946328fd701aa2ea2032c0190d3e2232026c00f006254e405e86f50036052c05283031e49003e1fa800e807706045c5400f8dea54e48a88011241a) (ReplayFast.packedGroup 6 0xfd40b34007a2a2005400d9151002a000c1fa8167278e001c006c3990742440400040078162013405a802e800b01f40b34003800a0054003800d000600ba006d539000e0014008800d0006020a008c097003a00b490c8e5d00e20382006c0070026004400380050019000e03880cd2a72198c00083030005003603880cd2a72003433180010bc2075c0018ccd01b20bea006c063040254e48a8804d01121bcc05d800d1f7a206411e82932a660462009c0630026024c0438018802701c4075801f014a026400c4011864600148a88007001a004400092270cc6013403880631a16160c075801f014a057c04c88891246080406d4011858a0014a9c8cc900ae087c08680c4800f54e400291510e2e0054003802f0122012401280230cc6000400694cf0bc2440406f83990b0e078401487cb199a02dc05e8fc4800f00148a88007009a00dc3318001001a44048ad83990402003ca99837d047a09640909347262d001e0038005002a022c04a80ab0cc6000400694cf00ae456c00b80c5040254a48044007800a001c8a880110cc60004a67809e80230fd403b4007801a0aa4035400580fa00448a880050e7a000438b800d0552001c01b942d0212016c9d6400780220034154807d060a1cf40008717000e004c06295bf2b7a08f421880b900b20c2c2c387f30fea213c45a936b0a89001e00880052a7201f418280ab064a001c04640138db60034a9c807d0022004c7e08047115d004e0c580a6802301f48a88005002a012401280df000f00ac05980b9006500160099151043203140029539002a02bc0038039002a0124155805104263fec6a4815f038a3922003c07d00264544a9c801506a202bc10c80c5000a012c003806f0022021c1a180450126248c33a82470521001e062873d00021c4401e8021012200a4003800c807b031401e82a9001900f639e80010bba00f402e805f00c1011605c80110152034a01ec2ab0e2a084c6e488830fca160c2a0801080271cf401e80d9002653fc8778d3720ee265201ec5ef29fe45dc32b906e806b02040b3403380de11a2007d151001e00cc33180010bc21604038871d0c16182402a86232a024392019c581001e020c026800d006a00542c0802f064a01c42bf808b094a15ec03b87150e3a00cc04d80c4801f15ec038870d0ac215fc983889d002a454406484a5001e01440398091011a0aa468880c10d56080406786db00f5003e038857b0ac215fc983804522a2032408e8015001e00f402480df006a178403c403d8e1a0c9418380cb0402456c067400f8ac21c3401e80490356003a064c57f260e011400a8071004a010401b8325007901ee7a080c4807b1584395807b0e1a158444e8f550e561a6c01e40458af601c43869151008a161c2b0858100ee005406f809f011a0c940d58110813f0234331800122b654cc7348110808b15ec022857f006e01c40078015013e01ae9088026807b1584068803d0e5900d62bd858100e200540009151006a198c0068077005e020c02680cf21ae3ef419287d7047a3d54adf9009018900d600a80710ac2454405880010d8e1efc064886f086256f4062806b006903262bd9151002a02c400086c70ac22274423857f01aa0324032800f2652044206ac04901be4ca401240c98ac240b400040c18e1a227c42785db0d321c6a02dc125004d00568a883f501ba005406b402b817a376200ac15f01aa030401580770b0e005424688bd2b26443c06284310cca00149a29190805700ac000866301820324a9c801501aa1c2cac9910f0076199402d947f0255035606a80dd810a035e00a824d06390356022802b00021c342b1824d01820134331801522a6564c18e82a50ce619d40b581890195034e04380930925016e022808d00b6017201fc03f19e1033e0008205006903262b1856700ed01e6385889d108e1c6c99486db086256f4062403180f200c2063c6450061030e3258030817f146c01840bd8a2600c200fc55b003d02e6220801e814b111400f409982da007a049c5a1003d021e2d2801e810b05cc00f40718aea007a031c4b3003d01560678084809f024c0274043a2a2325201fc5f111dd00ee8a880358076199400d80152b25006ea9c8073006a4d94007807107ea044402a801f003615ac031401b801e00d49b2953900e601c41fa811100aa007c00d832500021c2c00680a510ce227439588af204200fc0a48081017a010c7ae4055864a1c2c00685631c4e1a6c02a403b807601b61fa8110807700ec00f85632a7201cc01a9365001e1c2c00681a3113a0c84194832528fe01b4199807080770fd4088803b00c7094c043403b8ad6006ca9c8073006a4d94000800f0e1600340ea803a8037003c006869b0dba1b6c03680c5043256f40ae8099006210c400d808700ca38a4088403b8172186201ac02b007614fc05285751cae54e45a3915b19ba1784001910100c600d406482fa807702fca67803a817f11bc043801f0ace01c4007870b001a4c1c03284a52a72533c0398111064a389c02ac05500f71b6c062400daa724544007800d0002198c04383f504a6044400f80bf25d63762006d151001e01cc05288fb001a533c6b981112a6600ac02b8cdd047a01c406283250186007c181807a8187402445787ed2b821f2c036403f8b0600fa05fc08100c902e64578321064a)) (q (ReplayFast.packedGroup 5 0x59c0478861115e47841908325002a041c00e4015a21e037a005c01122a2001455583f5001a020454f8167151e02f400e802b0b0e2a0c01f801480130034018400581020024020801f00b2000c36d8205267218fc00280130016198c0118ba9221e013c83683210526028a005c003040a18fc005401f8026000c00480810c7e08148a88c650cc6002e1fa808102ce002a009c047021d0026023800300124544092801f0026043c54440138006081431f856d0025007e023810f00b21b6c0018009024a081431f801f013a015c99c87dd006e21bc6ab401f8036000c00481250c7e0fd415780590e160f0c540910f23520c8402e40138cc6002a004c003001a18fc2ee810907c9000e00480030022000458c400980120444009800d018e18440088059003d00260088008800b016410980048013000c8a88b1d0db60164004400586520012004c00322a22c74004804b004b1c7c00e401f8012000c00f8f49009253740128ef48013144402a4005a696372c45886a71a51000e04085f122a2000400680c300062c1459081090bba014c05f8005107e21bc004860115f2080403440058102454402f8b048007020400680c30002000c01380051485009e04080531602042405f870b008e083c331805a8007003400d80270e16030c0238033008a0c841928003221e043c560404580b2009c8f088b51006014c1b081c700d900ce0238561019900be2c38fc4804f0044017804d010200bc00080330c7e011c020802700c220fc4378d57021e0112030c0810082144402fc13b003901760af80851c2a161c42788b30e59003e061800e80b7043c57a40598cca011c346404d8102003408480408033013400c405780ce014a02ac047004d0146020810900ea00ea000c11500010136a9c8a48809754e489a40498dce0002023c74d00010106a9c8040808b54e4567403daa722fca01dd53917e100e6a9c8c0e806f54e452f4033aa722b62017d53915ad00b6a9c8a68805354e460d402791420002012d0831575007600e8000804700043a6811716ca198c0878b548043144400fc703000100760389154803754e417c80199c82000200ac0b71f89004e29880008023045c000400f821206c2004c0091aad0036a318000800f049404780a08007198c001400181020002001c0ad1e310006a9c803b0006001c00681670002072c0134001802a00040088024801b003c071400187ea0054048915100a21c2c03993070006059c38c87e1001a435c000400da60e0054001915100a21c2c0b387190fc202440a18072800f001c02093c7001a020a003c015000e00940328011a2a200dc19280031d6e) (q (ReplayFast.packedGroup 3 0x2c38580150006081406180331a4e198c0098016800f45440018005000e04240048aaf03660fd401a8aa1003a01fc05e8dd91509002600e8003024a001c2b2800e800f000c0048005154e00c405f801d0aca001c0e383f51961005e0408c60802b0204648400b81023262004c047021e00341fa8081001601040848167000202040208005000600f433181cb0059001600280090022002e0068047010201048a8801d005215941fa810f007200ec02880bd016e00ba004c0810006001400c801b22a2004400583f502ce00540218cb5038e145c0048006802b020436d8059002a005c0e3802100490056010808100b2) (ReplayFast.packedGroup 0 0xd00220004002800722a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34826 : (runProg 6 (evenMask 217) (s34826,get4 s34826 0) p34826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h86 h90 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u86 (R u78 Z1546 78) 86) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z4651,Z864,Z864⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨Z2584,Z6940,Z2584,Z2584⟩⟩,⟨⟨(R Z189 u76 76),Z3830,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),(R Z4852 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2862 117),(R Z7270 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4263 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5377 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2234 107),Z6270,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3116,(R Z7716 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u78 Z683 78),Z4463,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),Z5498,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6816 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z4707,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨Z2637,Z7026,Z2637,Z2637⟩⟩,⟨⟨(R Z270 u22 22),Z3875,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u120 (R u86 Z1224 86) 120),(R Z4884 u76 76),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R Z2056 u56 56),Z5821,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2943 57),(R Z7418 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),Z440,Z440⟩,⟨Z1553,(R Z5411 u90 90),Z1553,Z1553⟩,⟨Z2260,(R Z6610 u104 104),Z2260,Z2260⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4492,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u107 Z2438 107),Z6853,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4801 u76 76),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u117 Z1905 117),Z5682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2674,(R Z7093 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3988 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R Z5329 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2145,Z5862,Z2145,Z2145⟩,⟨(R (R u121 Z2964 121) u125 125),Z7490,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),Z4366,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1586,Z5438,Z1586,Z1586⟩,⟨Z2308,Z6744,Z2308,Z2308⟩,⟨(R Z3261 u125 125),Z7827,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4531,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5561,Z1755,Z1755⟩,⟨(R Z2478 u64 64),(R Z6881 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z4828 u76 76),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨Z1955,Z5712,Z1955,Z1955⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7158 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4022 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5355 u90 90),Z1379,Z1379⟩,⟨Z2186,(R Z6022 u116 116),Z2186,Z2186⟩,⟨(R u121 Z3045 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4418,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5463,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2348,(R Z6783 u28 28),Z2348,Z2348⟩,Z3323⟩,⟨⟨Z811,Z4586,Z811,Z811⟩,⟨(R u107 Z1793 107),Z5591,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6899 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z897 86),Z4667,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1830,Z5627,Z1830,Z1830⟩,⟨(R (R Z2607 u116 116) u118 118),Z6976,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z4858 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2866 117),(R (R Z7285 u104 104) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4275 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1461,(R Z5391 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2238 107),(R Z6342 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3121 u116 116),(R Z7737 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z691 78),Z4470,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1689 65),Z5509,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2409,Z6832,Z2409,Z2409⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R (R Z4785 u76 76) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1866 u104 104),Z5657,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2656,(R Z7043 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u78 Z288 78),Z3879,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u57 Z1242 57),(R Z4892 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z5827,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),(R Z7445 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4322,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1560,Z5421,Z1560,Z1560⟩,⟨(R u107 Z2269 107),(R Z6646 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3233 u64 64),(R (R Z7768 u28 28) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5532,Z1739,Z1739⟩,⟨(R u107 Z2446 107),Z6859,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1054 86),(R Z4811 u76 76),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1919,Z5688,Z1919,Z1919⟩,⟨(R u20 Z2681 20),Z7100,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3996 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R Z5334 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2159,Z5962,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,Z4380,Z550,Z550⟩,⟨Z1594,Z5446,Z1594,Z1594⟩,⟨Z2319,(R Z6754 u28 28),Z2319,Z2319⟩,⟨(R u126 Z3293 126),(R Z7851 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z778,Z4552,Z778,Z778⟩,⟨Z1759,Z5567,Z1759,Z1759⟩,⟨Z2487,Z6887,Z2487,Z2487⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4833 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5726,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2843,Z7195,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z339 7),(R Z4030 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,(R Z5361 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2217 107),Z6046,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3055 121),(R Z7596 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4428,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1638,Z5471,Z1638,Z1638⟩,⟨(R u62 Z2360 62),Z6790,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨(R u1 Z827 1),Z4627,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1802 107),Z5597,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2547 121),Z6917,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),Z4676,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨Z2613,(R Z6997 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R Z4863 u76 76),Z1177,Z1177⟩,⟨Z2032,Z5774,Z2032,Z2032⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z7373,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4288 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R Z5397 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2242,(R Z6430 u104 104),Z2242,Z2242⟩,⟨(R u62 Z3181 62),(R (R Z7746 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4475,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5514,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u43 43),(R Z6840 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R (R Z4789 u76 76) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z5664,Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z7069,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u86 Z292 86),Z3883,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u121 Z1276 121),(R Z4903 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,Z4331,Z493,Z493⟩,⟨Z1571,Z5426,Z1571,Z1571⟩,⟨(R u107 Z2274 107),Z6724,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3243,Z7799,Z3243,Z3243⟩⟩,⟨⟨(R u71 Z736 71),Z4512,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5541,Z1744,Z1744⟩,⟨Z2458,Z6865,Z2458,Z2458⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1064 117),(R Z4818 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5696,Z1928,Z1928⟩,⟨(R u117 Z2757 117),(R (R Z7135 u28 28) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4003 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R Z5342 u90 90),Z1368,Z1368⟩,⟨Z2164,Z5982,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,Z4396,Z557,Z557⟩,⟨Z1601,Z5452,Z1601,Z1601⟩,⟨Z2332,Z6761,Z2332,Z2332⟩,(R u126 Z3303 126)⟩,⟨⟨Z783,Z4566,Z783,Z783⟩,⟨Z1763,Z5575,Z1763,Z1763⟩,⟨(R Z2502 u104 104),(R Z6891 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4841 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7224,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4043 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,(R Z5366 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2222 107),Z6070,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3059 121),(R Z7616 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4440,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1651,Z5486,Z1651,Z1651⟩,⟨(R u126 Z2380 126),(R Z6796 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3352⟩,⟨⟨(R u65 Z845 65),Z4643,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨Z2560,Z6923,Z2560,Z2560⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,Z4702,Z961,Z961⟩,⟨Z1838,Z5641,Z1838,Z1838⟩,⟨Z2629,Z7016,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 (R u86 Z1212 86) 120),(R Z4877 u76 76),(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z2052,Z5782,Z2052,Z2052⟩,⟨(R u57 Z2939 57),(R Z7409 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4306 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5403 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2256,(R Z6554 u28 28),Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7753 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z705,Z4485,Z705,Z705⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u107 Z2433 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4794 u76 76) u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1899,Z5670,Z1899,Z1899⟩,⟨Z2665,Z7075,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),Z3955,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u90 90),(R Z5320 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),Z5846,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z7469 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4350,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1581,Z5433,Z1581,Z1581⟩,⟨Z2282,Z6735,Z2282,Z2282⟩,⟨Z3257,(R (R Z7810 u104 104) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),Z4525,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,Z5549,Z1751,Z1751⟩,⟨Z2467,(R Z6872 u116 116),Z2467,Z2467⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1108 86),(R Z4824 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7153 u104 104),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4010 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5347 u90 90),Z1373,Z1373⟩,⟨Z2177,Z5998,Z2177,Z2177⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4413,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1605,Z5457,Z1605,Z1605⟩,⟨(R Z2342 u125 125),(R Z6777 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3317⟩,⟨⟨(R u78 Z799 78),Z4571,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1787 u43 43),Z5586,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2506 u104 104),Z6895,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3799,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1148 7),(R Z4847 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2857 120),(R Z7250 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4255 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5372 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2226 107),(R Z6094 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7688 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z651,Z4447,Z651,Z651⟩,⟨(R Z1655 u94 94),Z5492,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6808 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3372⟩,⟨⟨(R u65 Z853 65),Z4647,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5609,Z1822,Z1822⟩,⟨Z2576,(R Z6927 u104 104),Z2576,Z2576⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,Z4654,Z873,Z873⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨Z2585,Z6942,Z2585,Z2585⟩⟩,⟨⟨(R Z190 u84 84),Z3833,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),(R Z4853 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2863 117),(R Z7273 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z387,(R Z4266 u90 90),Z387,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5380 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2235 107),Z6294,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3118 u116 116),(R Z7733 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z685 78),Z4466,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6822,Z2401,Z2401⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4730,Z969,Z969⟩,⟨Z1853,Z5653,Z1853,Z1853⟩,⟨Z2651,(R (R Z7029 u104 104) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3876,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u120 Z1228 120),(R Z4887 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u57 Z2944 57),(R Z7421 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z454,Z4314,Z454,Z454⟩,⟨Z1554,(R Z5417 u90 90),Z1554,Z1554⟩,⟨Z2261,Z6614,Z2261,Z2261⟩,⟨Z3211,(R Z7763 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5527,Z1734,Z1734⟩,⟨(R u107 Z2439 107),(R Z6854 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4803 u76 76),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u117 Z1909 117),Z5685,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u20 Z2675 20),Z7096,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3990 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5330 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2149,Z5868,Z2149,Z2149⟩,⟨Z2965,(R Z7491 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R Z540 u76 76),Z4371,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1590,Z5441,Z1590,Z1590⟩,⟨Z2310,Z6745,Z2310,Z2310⟩,⟨(R Z3263 u125 125),(R Z7828 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z754,Z4535,Z754,Z754⟩,⟨Z1756,Z5564,Z1756,Z1756⟩,⟨(R Z2479 u64 64),Z6884,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z4830 u76 76),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u62 Z2789 62),(R (R Z7165 u104 104) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4023 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,(R Z5356 u90 90),Z1381,Z1381⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨(R u121 Z3046 121),(R Z7593 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4419,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5466,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z6786,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3326⟩,⟨⟨(R u1 Z817 1),Z4587,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1796 107),Z5592,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z909 86),Z4670,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6977 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4860 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2913 120),(R Z7290 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z5392 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2239 107),(R Z6362 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7739 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z693 78),Z4472,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1692 65),Z5510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2411,(R Z6834 u104 104),Z2411,Z2411⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R (R Z4786 u76 76) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5658,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2657,Z7046,Z2657,Z2657⟩⟩,⟨⟨(R u86 Z289 86),Z3880,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u57 Z1248 57),(R Z4893 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5830,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2948 57),(R Z7446 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4325,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1562,Z5423,Z1562,Z1562⟩,⟨(R u107 Z2270 107),(R (R Z6682 u104 104) u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),(R Z7780 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4507,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5534,Z1740,Z1740⟩,⟨Z2451,(R Z6861 u116 116),Z2451,Z2451⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4814 u76 76),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨(R u20 Z2682 20),Z7104,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3997 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5338 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2160,Z5966,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7520 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z551,Z4383,Z551,Z551⟩,⟨Z1595,Z5447,Z1595,Z1595⟩,⟨Z2320,Z6757,Z2320,Z2320⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z779 u14 14),Z4559,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1760,Z5570,Z1760,Z1760⟩,⟨Z2493,Z6888,Z2493,Z2493⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4836 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u118 118),Z5727,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7198,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4031 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R Z5362 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2219 107),Z6050,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7605,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4431,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1640,Z5472,Z1640,Z1640⟩,⟨(R u62 Z2362 62),(R Z6791 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3339⟩,⟨⟨Z833,Z4628,Z833,Z833⟩,⟨(R u107 Z1805 107),Z5598,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),Z4687,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1835,Z5636,Z1835,Z1835⟩,⟨Z2619,(R (R Z6999 u28 28) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z4866 u76 76),Z1182,Z1182⟩,⟨Z2035,Z5777,Z2035,Z2035⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7381 u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,(R Z5398 u90 90),Z1484,Z1484⟩,⟨Z2253,(R Z6534 u28 28),Z2253,Z2253⟩,⟨(R u62 Z3182 62),(R (R Z7749 u28 28) u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4476,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1703 65),Z5515,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),(R Z6841 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z983 20),(R (R Z4791 u76 76) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1893,Z5665,Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z7071,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z3885,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨(R u121 Z1277 121),(R Z5315 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5841,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2953 121),Z7461,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z496,Z4339,Z496,Z496⟩,⟨Z1578,Z5429,Z1578,Z1578⟩,⟨(R u107 Z2276 107),(R Z6729 u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3245,Z7800,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z739 71),Z4515,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5543,Z1746,Z1746⟩,⟨Z2459,Z6866,Z2459,Z2459⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1067 117),(R Z4819 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨(R u117 Z2758 117),Z7138,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4004 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R Z5344 u90 90),Z1369,Z1369⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z559,Z4399,Z559,Z559⟩,⟨Z1602,Z5453,Z1602,Z1602⟩,⟨Z2334,(R Z6762 u116 116),Z2334,Z2334⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u78 Z787 78),Z4567,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1764,Z5576,Z1764,Z1764⟩,⟨Z2503,Z6892,Z2503,Z2503⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4842 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7225 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4044 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,(R Z5367 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2223 107),Z6078,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7625 u104 104) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4442,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1652,Z5487,Z1652,Z1652⟩,⟨(R u126 Z2382 126),(R Z6801 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3353⟩,⟨⟨(R u65 Z847 65),Z4644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2566,Z6924,Z2566,Z2566⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4703,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1842,Z5642,Z1842,Z1842⟩,⟨Z2632,(R Z7022 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u120 Z1217 120),(R Z4881 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2053 u56 56),Z5788,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2940 57),Z7412,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4307 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5406 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2257,(R (R Z6562 u28 28) u116 116),Z2257,Z2257⟩,⟨(R u126 Z3200 126),(R Z7755 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4486,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5522,Z1723,Z1723⟩,⟨(R u107 Z2434 107),(R Z6847 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3424⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4797 u76 76) u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u117 Z1900 117),Z5671,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,Z7078,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3985 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1296,(R Z5321 u90 90),Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z5852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z7470,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4351,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1582,Z5435,Z1582,Z1582⟩,⟨Z2285,(R Z6738 u28 28),Z2285,Z2285⟩,⟨(R Z3258 u125 125),(R Z7813 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),Z4526,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5550,Z1752,Z1752⟩,⟨Z2472,(R Z6874 u104 104),Z2472,Z2472⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1114 86),(R Z4825 u76 76),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1945,Z5709,Z1945,Z1945⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7154,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4018 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z5350 u90 90),Z1375,Z1375⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨(R u57 Z3029 57),(R Z7589 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4414,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R Z2344 u125 125),Z6779,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3319⟩,⟨⟨(R u78 Z800 78),Z4582,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨Z2507,(R Z6896 u104 104),Z2507,Z2507⟩,Z3566⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,⟨(R u7 Z1149 7),(R Z4848 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5745,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2858 120),(R Z7253 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4258 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5374 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2230 107),(R Z6130 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7693 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4450,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1656 u94 94),Z5493,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6811,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3373⟩,⟨⟨(R u65 Z854 65),Z4648,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨Z2579,Z6929,Z2579,Z2579⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z879 20),Z4655,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1828,Z5625,Z1828,Z1828⟩,⟨Z2586,(R Z6961 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3835,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z4854 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5766,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2864 117),Z7274,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4267 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5381 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2236 107),(R Z6310 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3119 u116 116),(R Z7734 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z687 78),Z4467,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2403,(R Z6824 u104 104),Z2403,Z2403⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),Z4731,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1859,Z5655,Z1859,Z1859⟩,⟨Z2652,Z7038,Z2652,Z2652⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨Z1235,(R Z4888 u76 76),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z7442 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,Z4315,Z456,Z456⟩,⟨Z1557,Z5419,Z1557,Z1557⟩,⟨Z2262,(R Z6622 u116 116),Z2262,Z2262⟩,⟨Z3231,(R (R Z7764 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4495,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u107 Z2440 107),Z6856,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R Z4806 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),Z5686,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u20 Z2676 20),(R Z7097 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3994 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5332 u90 90),Z1341,Z1341⟩,⟨Z2151,Z5923,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7496 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,Z4374,Z547,Z547⟩,⟨Z1591,Z5443,Z1591,Z1591⟩,⟨Z2316,(R Z6746 u116 116),Z2316,Z2316⟩,⟨(R u126 Z3291 126),(R Z7830 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z758,Z4547,Z758,Z758⟩,⟨Z1757,Z5565,Z1757,Z1757⟩,⟨(R Z2480 u64 64),Z6885,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3509⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z4831 u76 76),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5716,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2825,(R Z7170 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4026 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5357 u90 90),Z1384,Z1384⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4422,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5467,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),(R Z6788 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3328⟩,⟨⟨(R u1 Z823 1),Z4622,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5593,Z1797,Z1797⟩,⟨(R u121 Z2542 121),Z6901,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4671,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1832,Z5631,Z1832,Z1832⟩,⟨(R Z2611 u118 118),Z6979,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4861 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7322 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4285 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R Z5395 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6394 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z696 78),Z4473,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),Z5511,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),(R Z6837 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R (R Z4787 u76 76) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5661,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2658,Z7049,Z2658,Z2658⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z3881,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u57 Z1254 57),(R Z4896 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z5831,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),(R Z7449 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4327,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1563,Z5424,Z1563,Z1563⟩,⟨(R u107 Z2271 107),Z6713,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3235 u64 64),(R (R Z7789 u104 104) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5535,Z1741,Z1741⟩,⟨Z2454,Z6863,Z2454,Z2454⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4815 u76 76),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1925,Z5692,Z1925,Z1925⟩,⟨(R u20 Z2686 20),(R Z7105 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3998 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5340 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2161,Z5970,Z2161,Z2161⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,Z4391,Z553,Z553⟩,⟨Z1598,Z5448,Z1598,Z1598⟩,⟨Z2323,(R Z6759 u104 104),Z2323,Z2323⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z780 u14 14),Z4562,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1761,Z5571,Z1761,Z1761⟩,⟨Z2499,Z6889,Z2499,Z2499⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4838 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5730,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2850 u56 56),(R Z7217 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4041 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R Z5363 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2220 107),Z6054,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3057 121),(R Z7613 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4432,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1642,Z5482,Z1642,Z1642⟩,⟨(R u62 Z2365 62),Z6793,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3341⟩,⟨⟨(R u65 Z840 65),Z4631,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),Z5600,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z4688,Z943,Z943⟩,⟨Z1836,Z5637,Z1836,Z1836⟩,⟨Z2620,Z7012,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1199 20),(R Z4867 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2041,Z5778,Z2041,Z2041⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z7390 u104 104) u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4294 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R Z5401 u90 90),Z1485,Z1485⟩,⟨Z2254,(R Z6538 u28 28),Z2254,Z2254⟩,⟨(R u62 Z3188 62),(R Z7750 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4482,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1704 65),Z5516,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2430,(R (R Z6843 u28 28) u104 104),Z2430,Z2430⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R (R Z4792 u76 76) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1894 u53 53),Z5666,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2663 u116 116),(R Z7072 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z5317 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5842,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2955 121),(R Z7463 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,Z4342,Z514,Z514⟩,⟨Z1579,Z5431,Z1579,Z1579⟩,⟨Z2279,Z6733,Z2279,Z2279⟩,⟨Z3246,(R Z7801 u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z740 71),Z4516,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,Z5544,Z1749,Z1749⟩,⟨Z2461,(R Z6867 u116 116),Z2461,Z2461⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1103 86),(R Z4820 u76 76),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1935,Z5700,Z1935,Z1935⟩,⟨(R u117 Z2761 117),Z7142,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4006 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,(R Z5345 u90 90),Z1370,Z1370⟩,⟨Z2173,(R Z5990 u28 28),Z2173,Z2173⟩,⟨(R u57 Z3019 57),(R Z7583 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z561,Z4402,Z561,Z561⟩,⟨Z1603,Z5454,Z1603,Z1603⟩,⟨Z2336,Z6772,Z2336,Z2336⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u78 Z788 78),Z4568,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R Z2504 u104 104),Z6893,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4843 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7248 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4046 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5368 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2224 107),(R Z6082 u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3071,(R Z7628 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z641,Z4443,Z641,Z641⟩,⟨(R Z1653 u94 94),Z5488,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6804 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3355⟩,⟨⟨(R u65 Z849 65),Z4645,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨Z2572,Z6925,Z2572,Z2572⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4704,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,Z5645,Z1844,Z1844⟩,⟨Z2634,Z7024,Z2634,Z2634⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3873,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u86 Z1222 86),(R Z4882 u76 76),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z2054 u56 56),Z5817,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2941 57),(R Z7413 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4308 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5407 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2258,(R (R Z6563 u28 28) u116 116),Z2258,Z2258⟩,⟨(R u126 Z3202 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4487,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5524,Z1724,Z1724⟩,⟨Z2435,Z6849,Z2435,Z2435⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4798 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1902,Z5680,Z1902,Z1902⟩,⟨Z2669,Z7079,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3986 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5325 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R Z7472 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4362,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1583,Z5436,Z1583,Z1583⟩,⟨(R Z2294 u76 76),Z6741,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3259 u125 125),(R Z7823 u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4527,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5559,Z1753,Z1753⟩,⟨(R Z2475 u64 64),(R (R Z6876 u104 104) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z4826 u76 76),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨Z1946,Z5710,Z1946,Z1946⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7155,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4019 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,(R Z5352 u90 90),Z1376,Z1376⟩,⟨Z2183,(R Z6010 u104 104),Z2183,Z2183⟩,⟨(R u57 Z3031 57),(R Z7590 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4415,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,Z5459,Z1614,Z1614⟩,⟨(R Z2345 u125 125),Z6780,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3321⟩,⟨⟨Z804,Z4583,Z804,Z804⟩,⟨(R Z1790 u43 43),Z5588,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2509 57),Z6897,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩⟩,⟨⟨⟨Z180,Z3824,Z180,Z180⟩,⟨(R u71 Z1158 71),(R Z4849 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5746,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2859 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4259 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5375 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2232 107),(R Z6194 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7695 u28 28) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4451,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1658 u94 94),Z5494,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6813 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3375⟩,⟨⟨(R u65 Z856 65),Z4649,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨Z2581,Z6931,Z2581,Z2581⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z4666,Z884,Z884⟩,⟨Z1829,Z5626,Z1829,Z1829⟩,⟨Z2596,Z6965,Z2596,Z2596⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3837,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z4857 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5767,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2865 117),(R Z7276 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4271 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,(R Z5390 u90 90),Z1459,Z1459⟩,⟨(R u107 Z2237 107),Z6318,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3120,(R (R Z7736 u28 28) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u78 Z689 78),Z4469,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1674 1),Z5508,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2404,(R Z6829 u28 28),Z2404,Z2404⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R (R Z4784 u76 76) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5656,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2655,Z7040,Z2655,Z2655⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z3878,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u57 Z1239 57),(R Z4889 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5826,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),(R Z7444 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4318,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1558,Z5420,Z1558,Z1558⟩,⟨(R Z2267 u43 43),(R Z6634 u104 104),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3232 u64 64),(R Z7765 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4496,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,Z5531,Z1738,Z1738⟩,⟨(R u107 Z2444 107),(R Z6858 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4807 u76 76),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1914 117),Z5687,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z7098,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R Z3995 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5333 u90 90),Z1358,Z1358⟩,⟨Z2157,Z5954,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7499 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,Z4379,Z548,Z548⟩,⟨Z1592,Z5444,Z1592,Z1592⟩,⟨Z2318,Z6749,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7844 u104 104) u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z777,Z4551,Z777,Z777⟩,⟨Z1758,Z5566,Z1758,Z1758⟩,⟨Z2481,Z6886,Z2481,Z2481⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z4832 u76 76),Z1129,Z1129⟩,⟨(R (R Z1973 u104 104) u118 118),Z5725,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2842,(R Z7192 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z338 7),(R Z4027 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,(R Z5358 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2216 107),Z6042,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3048 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,Z4427,Z625,Z625⟩,⟨Z1637,Z5468,Z1637,Z1637⟩,⟨(R u62 Z2356 62),Z6789,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3333⟩,⟨⟨(R u1 Z825 1),Z4623,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1799 107),Z5596,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6911,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z921 20),Z4675,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1833,Z5632,Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6980 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z4862 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5773,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7360 u28 28) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4286 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R Z5396 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6410 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7743 u28 28) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4474,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u43 43),(R Z6839 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R (R Z4788 u76 76) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5662,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2659,Z7050,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z291 78),Z3882,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1274 121),(R Z4897 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),(R Z7450 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4330,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,Z5425,Z1566,Z1566⟩,⟨(R u107 Z2273 107),Z6715,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3242,(R Z7798 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u71 Z733 71),Z4510,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨Z2455,(R Z6864 u104 104),Z2455,Z2455⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1062 117),(R Z4816 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1927,Z5693,Z1927,Z1927⟩,⟨(R Z2687 u56 56),(R Z7133 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4002 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R Z5341 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2162,Z5974,Z2162,Z2162⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7559 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,Z4394,Z555,Z555⟩,⟨Z1600,Z5449,Z1600,Z1600⟩,⟨Z2330,Z6760,Z2330,Z2330⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z782 u14 14),Z4564,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1762,Z5572,Z1762,Z1762⟩,⟨(R Z2501 u104 104),Z6890,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4839 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7222 u104 104),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4042 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,(R Z5365 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2221 107),(R Z6062 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7614,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4439,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1649,Z5483,Z1649,Z1649⟩,⟨(R u126 Z2377 126),Z6795,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3351⟩,⟨⟨(R u65 Z843 65),Z4642,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5601,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z4691,Z958,Z958⟩,⟨Z1837,Z5638,Z1837,Z1837⟩,⟨Z2623,(R Z7014 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z4876 u76 76),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2048,Z5781,Z2048,Z2048⟩,⟨(R u57 Z2938 57),Z7398,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4295 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z5402 u90 90),Z1487,Z1487⟩,⟨Z2255,(R (R Z6550 u28 28) u104 104),Z2255,Z2255⟩,⟨(R u62 Z3191 62),(R (R Z7752 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4483,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1706,Z5519,Z1706,Z1706⟩,⟨(R u107 Z2432 107),(R Z6844 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z989 20),(R (R Z4793 u76 76) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1897 u53 53),Z5667,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2664 u116 116),Z7073,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3895 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z5319 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5845,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7466 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4347,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1580,Z5432,Z1580,Z1580⟩,⟨Z2280,Z6734,Z2280,Z2280⟩,⟨Z3247,(R Z7808 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z742 71),Z4523,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z5545,Z1750,Z1750⟩,⟨Z2463,(R Z6869 u104 104),Z2463,Z2463⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1105 86),(R Z4821 u76 76),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1936,Z5701,Z1936,Z1936⟩,⟨(R u117 Z2764 117),(R Z7150 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4007 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5346 u90 90),Z1372,Z1372⟩,⟨Z2175,Z5994,Z2175,Z2175⟩,⟨(R u57 Z3020 57),(R Z7586 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,Z4403,Z564,Z564⟩,⟨Z1604,Z5456,Z1604,Z1604⟩,⟨Z2339,(R Z6774 u104 104),Z2339,Z2339⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z798 78),Z4570,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1768,Z5580,Z1768,Z1768⟩,⟨(R Z2505 u104 104),Z6894,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z4844 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5737,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2856 120),(R Z7249 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4254 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,(R Z5371 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2225 107),Z6090,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3092 u64 64),(R (R Z7650 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z644,Z4446,Z644,Z644⟩,⟨(R Z1654 u94 94),Z5489,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2386 126),Z6807,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3359⟩,⟨⟨(R u65 Z851 65),Z4646,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z5607,Z1821,Z1821⟩,⟨Z2573,Z6926,Z2573,Z2573⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4706,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,Z5646,Z1846,Z1846⟩,⟨Z2635,(R Z7025 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R Z269 u14 14),Z3874,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u120 (R u86 Z1223 86) 120),(R Z4883 u76 76),(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,⟨(R Z2055 u56 56),Z5818,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2942 57),Z7416,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z436,(R Z4310 u90 90),Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5410 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2259,Z6602,Z2259,Z2259⟩,⟨(R u126 Z3205 126),(R (R Z7759 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5525,Z1726,Z1726⟩,⟨Z2437,(R Z6851 u104 104),Z2437,Z2437⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u22 22),(R Z4799 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u117 Z1903 117),Z5681,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u20 Z2670 20),(R Z7080 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3987 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5328 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2140,Z5856,Z2140,Z2140⟩,⟨(R u121 Z2963 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4363,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1585,Z5437,Z1585,Z1585⟩,⟨Z2295,(R Z6743 u104 104),Z2295,Z2295⟩,⟨(R Z3260 u125 125),(R (R Z7825 u104 104) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z749 71),Z4530,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5560,Z1754,Z1754⟩,⟨(R Z2477 u64 64),(R Z6879 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z4827 u76 76),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7156 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4021 u76 76),Z334,Z334⟩,⟨Z1378,(R Z5353 u90 90),Z1378,Z1378⟩,⟨Z2185,Z6014,Z2185,Z2185⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4416,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),Z6782,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3322⟩,⟨⟨(R Z809 u76 76),Z4584,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1791 u43 43),Z5590,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3825,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z4851 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2860 120),Z7265,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4262 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5376 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2233 107),Z6246,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3107,(R Z7713 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z682 78),Z4462,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6815,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3376⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨Z2582,Z6934,Z2582,Z2582⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34826 ok34826)
