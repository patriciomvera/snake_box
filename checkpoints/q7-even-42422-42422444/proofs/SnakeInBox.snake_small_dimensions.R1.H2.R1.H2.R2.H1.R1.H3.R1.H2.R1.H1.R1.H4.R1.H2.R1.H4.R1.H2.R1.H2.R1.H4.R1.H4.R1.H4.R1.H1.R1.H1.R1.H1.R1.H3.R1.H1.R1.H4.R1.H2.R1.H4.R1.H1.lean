import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s33564 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 1044936279626416164) (lf 90117)) (node (lf 30239724199971) (lf 1053962166686400536) (lf 30239724199971) (lf 30239724199971)) (node (lf 1531272257522401300) (lf 1144039661221429348) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203907735783) (lf 1103475377529241626) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1206973497100812292) (lf 123154362794024) (lf 1071984267011932264) (lf 1206973497100812292)) (node (lf 16040452263) (lf 136352328024184) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 128655746220104) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 1035944471588290644) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288670369) (lf 131952938975272) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 1035953265466703944) (lf 15772459235) (lf 15772459235)) (node (lf 3211543) (lf 828759098391920660) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 136349911810072) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 105565331488822) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738633) (lf 8855446081551400173658) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 1044936278686892054) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 116557292929048) (lf 8560081975002093977638) (lf 1204359)) (node (lf 3288670247) (lf 11544002600) (lf 3288670247) (lf 3288670247)) (node (lf 52232641372183) (lf 1053947878135644214) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372022478413690945710) (lf 1103509463061299236) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187979) (lf 126455380754443) (lf 8560262138778398425162) (lf 1187979)) (node (lf 1080961229026328720) (lf 1035944472997576788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332690034767) (lf 1008926176184107098) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819742003734659206) (lf 139646433148939) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 128655746220072) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 1053958868151484500) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211559) (lf 8191237155624174780436) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910173) (lf 11543429144) (lf 106113677910173) (lf 106113677910173)) (node (lf 1810573) (lf 125357211877476) (lf 1810573) (lf 1810573)) (node (lf 136355549880548) (lf 9371972933313251541088) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277151) (lf 7305793443383040573466) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 11544002571) (lf 8560262118987189125158) (lf 4630618117)) (node (lf 15772016811) (lf 11544002632) (lf 15772016811) (lf 15772016811)) (node (lf 53332287332425) (lf 9150539923744552026166) (lf 53332287332425) (lf 53332287332425)) (node (lf 974931) (lf 134703463465030) (lf 974931) (lf 974931))) (node (node (lf 139277) (lf 1035927978913873974) (lf 139277) (lf 139277)) (node (lf 11437512784544503578662) (lf 1080983767806247002) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144037465621479630) (lf 1080992566315188330) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162371) (lf 6124994653782087483412) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 1035953265466703883) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14295801989) (lf 1008922871206674472) (lf 14295801989) (lf 14295801989)) (node (lf 108203214755541699262988326) (lf 9150611997831264501844) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391797) (lf 6051252714582900473878) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 1144014369366392856) (lf 6644097059) (lf 6644097059)) (node (lf 13893198023) (lf 981901278542774356) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690218) (lf 9150666050922397696102) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3457383) (lf 7231916398394055458848) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899282961) (lf 128653330300939) (lf 127555697705022) (lf 4899282961)) (node (lf 1433647) (lf 1008906382558887990) (lf 1433647) (lf 1433647)) (node (lf 16644833497) (lf 9150593966940080570422) (lf 16644833497) (lf 16644833497)) (node (lf 1108019663920054450) (lf 1103509465611436106) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 123154362794056) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1080992563899269226) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 126450683002952) (lf 15101321433) (lf 15101321433)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 1117024657037197323) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 1035951066443415592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 1144034160575987798) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 8560027923010472411158) (lf 3227973) (lf 3227973))) (node (node (lf 6778298373) (lf 136347495497752) (lf 6778298373) (lf 6778298373)) (node (lf 6107603027) (lf 1008926174841929818) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574827) (lf 1103490769752735756) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359091) (lf 8560181050895361425440) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 8560172045895129923620) (lf 155659)) (node (lf 10847144912193109418018) (lf 1053965465221333016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510599237781) (lf 1080992564973011050) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485287) (lf 134702523744288) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537279629) (lf 131950724382760) (lf 972886377069330494) (lf 10537279629)) (node (lf 1369155862660497424) (lf 119857237147720) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101305051) (lf 981901279884951636) (lf 15101305051) (lf 15101305051)) (node (lf 16577781943) (lf 8191020978444014092300) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 1144030862041055243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953452704) (lf 100060390408232) (lf 12953452704) (lf 12953452704)) (node (lf 15504007363) (lf 1144039658134208584) (lf 15504007363) (lf 15504007363)) (node (lf 3326231) (lf 8560081965106489327636) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 4832165912) (lf 14966595743) (lf 14966595743)) (node (lf 15772377291) (lf 981884785868357686) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642281) (lf 9150621008329054142554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359063) (lf 8191237156723686408214) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 123154362794008) (lf 909828290939273254) (lf 1335435)) (node (lf 7046832169) (lf 116558702215208) (lf 7046832169) (lf 7046832169)) (node (lf 103367511405016791359471638) (lf 100061330079798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792662138928) (lf 1103490771497566246) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695889) (lf 136350985551883) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1144030864054665300) (lf 1466419) (lf 1466419)) (node (lf 53332690001951) (lf 1117012567241195610) (lf 53332690001951) (lf 53332690001951)) (node (lf 1941725) (lf 1044936278015803404) (lf 1941725) (lf 1941725))) (node (node (lf 819742003734659206) (lf 1035947767908483083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 116553870278696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 8486484175180238897236) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326247) (lf 7969885233938512265236) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 131952938975256) (lf 123708011454609) (lf 123708011454609)) (node (lf 1062970471896088716) (lf 139650863038590) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 58830516477995) (lf 9150639026026098540640) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 738678303980027936) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 10470088776) (lf 882806693846089776) (lf 11074117765)) (node (lf 97318390292621) (lf 123156846313568) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972287513) (lf 1026920777310191670) (lf 48933972287513) (lf 48933972287513)) (node (lf 679987) (lf 134705744511038) (lf 679987) (lf 679987))) (node (node (lf 401425) (lf 12886007894) (lf 401425) (lf 401425)) (node (lf 101717107957911) (lf 1035951070067343456) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144037465621381278) (lf 1144050657679884408) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3252619) (lf 7969669061156398088212) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 1144039658134208523) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1144030862041055272) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 9371981933915436531796) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 7305631311597431685142) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 125357211287576) (lf 12013838499) (lf 12013838499)) (node (lf 16040714439) (lf 1053958872580833364) (lf 16040714439) (lf 16040714439)) (node (lf 16175177963) (lf 9372063010803357253738) (lf 16175177963) (lf 16175177963)) (node (lf 3457387) (lf 972878685319921696) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188989886728896516) (lf 139648446816382) (lf 1044942878038360132) (lf 1188989886728896516)) (node (lf 7449485359) (lf 1080963976596946998) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 9150620988537844842550) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023543) (lf 1103509466953613406) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 126450682888203) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1144046257217454192) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961569) (lf 139646433149000) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 7969732111551181389844) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084556) (lf 11544002584) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964805) (lf 1053967664244621352) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 1117015860944044118) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 7231871356900223533078) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 1026937269984591896) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698586323) (lf 1080983768879988826) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574767) (lf 1103509461450686476) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506547) (lf 7305658340891777351716) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 8560262117887677497380) (lf 548883)) (node (lf 819750800901554310) (lf 1053967664244621336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002018649834406036) (lf 1144046258291196016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773485231) (lf 1103475378200330276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11611119757) (lf 100067101958198) (lf 7969903274725300846660) (lf 11611119757)) (node (lf 132503030849709) (lf 128653330301000) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101305045) (lf 1080980471687282772) (lf 15101305045) (lf 15101305045)) (node (lf 206716307161176) (lf 7231799293808627335180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558702747780) (lf 125351037157387) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 1053942375476805672) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 1144040757645852744) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 999900282278887444) (lf 3277083) (lf 3277083))) (node (node (lf 999887088878043286) (lf 128649974317080) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1810635) (lf 1080963977670688822) (lf 1810635) (lf 1810635)) (node (lf 136904835916005) (lf 9371999951612480929882) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539287) (lf 8191246163922941165590) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597603) (lf 126450682494987) (lf 1071957877524906022) (lf 1597603)) (node (lf 10994736874783047434250) (lf 125354795368488) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426882133) (lf 1053942375476953142) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192074417) (lf 1103489672254357546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302663) (lf 100064618414134) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 128653330301014) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424664121374) (lf 1117015865776078944) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1720444884563640414) (lf 7969885229540465754124) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233367) (lf 1144034160575987723) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042054213) (lf 125351037042728) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 9371927890719907987540) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244331) (lf 8191264177221939052564) (lf 3244331) (lf 3244331))) (node (node (lf 8265006124671624773776) (lf 100060390408216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449731147) (lf 123156845822024) (lf 7449731147) (lf 7449731147)) (node (lf 1630361895557480490) (lf 9372063005305799114848) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 8781388857392947822624) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 10470088790) (lf 7305793455477668479024) (lf 13221798021)) (node (lf 97318390243469) (lf 131952939335792) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 1144014369366655030) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007251) (lf 1103503967650562116) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 125357211287563) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 1144037461124431968) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818520) (lf 1035944469373550664) (lf 193520556818520) (lf 193520556818520)) (node (lf 3514795) (lf 8191048004439824875540) (lf 3514795) (lf 3514795))) (node (node (lf 14698111123) (lf 1117019159478976523) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 131948912230440) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 9150666041026793046100) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211583) (lf 6125057705276382412822) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 116553870278680) (lf 15235080355) (lf 15235080355)) (node (lf 16175079631) (lf 119858310889558) (lf 16175079631) (lf 16175079631)) (node (lf 16175177957) (lf 1103466580496564236) (lf 16175177957) (lf 16175177957)) (node (lf 3309935) (lf 1044923081460006944) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 100064618266664) (lf 999907981276201030) (lf 106507)) (node (lf 4228243495) (lf 116561118724180) (lf 4228243495) (lf 4228243495)) (node (lf 1558295504352788506) (lf 9150666024534118629430) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 136348770959432) (lf 14161240211) (lf 14161240211)) (node (lf 1392794) (lf 11543314472) (lf 1392794) (lf 1392794)) (node (lf 1859683) (lf 1053962166686400584) (lf 1859683) (lf 1859683)) (node (lf 3211535) (lf 6494001592850987663380) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 116558702215192) (lf 2214846491) (lf 2214846491)) (node (lf 5973286981) (lf 1080990361923141672) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 1117019159478976598) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457353) (lf 7231916392896497319958) (lf 3457353) (lf 3457353))) (node (node (lf 1026915284114751620) (lf 1144030862041055256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1035951071141085280) (lf 14698569875) (lf 14698569875)) (node (lf 110620845065368920025317422) (lf 134702523645972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424633) (lf 7969759141945038684196) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 9060024344) (lf 828755801064947750) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1117021358502264856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232775720983) (lf 105565330784310) (lf 52232775720983) (lf 52232775720983)) (node (lf 9372026984762366017710) (lf 1103489671851704356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 647185) (lf 116559775957003) (lf 7969903275824812474438) (lf 647185)) (node (lf 132503030833297) (lf 116558702231636) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832803997) (lf 125357211287638) (lf 14832803997) (lf 14832803997)) (node (lf 136905775325369) (lf 8781343810401557757964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777031044749778962) (lf 131948912230411) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 13624713411) (lf 116561118134312) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 1117024657037197384) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244321) (lf 972858889278570516) (lf 3244321) (lf 3244321))) (node (node (lf 1297054836638023696) (lf 100067101294616) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15906463885) (lf 116561118855252) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465828) (lf 8486529217773582450784) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391835) (lf 8560289131788860375062) (lf 3391835) (lf 3391835)))) (node (node (node (lf 172037) (lf 136347495104523) (lf 8560172046994641551398) (lf 172037)) (node (lf 11611234467) (lf 136349911810088) (lf 11611234467) (lf 11611234467)) (node (lf 53332287348761) (lf 8412670160794827784246) (lf 53332287348761) (lf 53332287348761)) (node (lf 16175177905) (lf 1103500667773452336) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695903) (lf 981884783385329718) (lf 1695903) (lf 1695903)) (node (lf 303125) (lf 1008926173768187994) (lf 303125) (lf 303125)) (node (lf 140202833862863) (lf 1117018064799334500) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204243271902) (lf 8560262104693537964044) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5972959257) (lf 1117015861950873696) (lf 5972959257) (lf 5972959257)) (node (lf 14295802051) (lf 136347495497768) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 9150593983432754987092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 8560289130689348747284) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 1035927976698888216) (lf 2617548835) (lf 2617548835)) (node (lf 1695947) (lf 131952938975304) (lf 1695947) (lf 1695947)) (node (lf 131407411962027) (lf 9150639028225121796196) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539301) (lf 7305658338692754096160) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 123155772080139) (lf 8560181059691454447664) (lf 1630343)) (node (lf 1062946280693907620) (lf 100066027700278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136354476007636) (lf 9150566945342316298294) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023603) (lf 1103503967784779846) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 139650862661643) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1117018062383415396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556769312) (lf 1144030862041055304) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682651) (lf 1117021359509012586) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027736550504451858498) (lf 1080983764853276712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9076870068535266394310) (lf 1026940568519524438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326271) (lf 7231862349700968775702) (lf 3326271) (lf 3326271))) (node (node (lf 1351717) (lf 125351037042712) (lf 1351717) (lf 1351717)) (node (lf 16175079569) (lf 128654404042838) (lf 16175079569) (lf 16175079569)) (node (lf 15906676909) (lf 1103475376589717516) (lf 15906676909) (lf 15906676909)) (node (lf 3441009) (lf 8560172043696106668064) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155211) (lf 9060286504) (lf 999917876880851032) (lf 1155211)) (node (lf 11879702695) (lf 125357211746404) (lf 11879702695) (lf 11879702695)) (node (lf 121510733373595) (lf 119859653066824) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 6272559594774731063308) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704425491) (lf 116554004594699) (lf 5704425491) (lf 5704425491)) (node (lf 1432213954964668462) (lf 123156845821992) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6778806307) (lf 1035951066443415624) (lf 6778806307) (lf 6778806307)) (node (lf 3326223) (lf 7969741118750436147220) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 125354795368472) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 1144042956669141032) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 1144050653250650198) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293515) (lf 882806692101259286) (lf 3293515) (lf 3293515))) (node (node (lf 56627600613411) (lf 126450683002904) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933972254741) (lf 1144037462198173792) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090855) (lf 1103503964429336596) (lf 132507192090855) (lf 132507192090855)) (node (lf 3539321) (lf 8560081973902582349860) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 972867685371592740) (lf 155653)) (node (lf 10846928735012546469922) (lf 1117012562409111576) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119311307530437) (lf 1080990365949755494) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058031) (lf 134702523695130) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1206973497100812292) (lf 123151745089547) (lf 891820483057057854) (lf 1206973497100812292)) (node (lf 1450033) (lf 139650862907518) (lf 1450033) (lf 1450033)) (node (lf 999920078253867162) (lf 131954281152584) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1035944469373550603) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115221553312) (lf 136350985551912) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 1053967664244621384) (lf 15369789635) (lf 15369789635)) (node (lf 3227927) (lf 7231916391796985692180) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 139648446742552) (lf 6375858207) (lf 6375858207)) (node (lf 15772278987) (lf 100067101442102) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738601) (lf 9150593986731289870426) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473749) (lf 7305793441184017317910) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 116553869885451) (lf 101166210334758) (lf 1335431)) (node (lf 7046766631) (lf 100066027552808) (lf 7046766631) (lf 7046766631)) (node (lf 65426780905495) (lf 1080969475899916342) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 1103512761596231716) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 128654404042763) (lf 8560289168072744091736) (lf 1187975)) (node (lf 8855301943827497320592) (lf 1053958871507091540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701915) (lf 1026940574693621850) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121530463204868280) (lf 7305658327697637818380) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86871553228934) (lf 1008926169741606923) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 131954281152552) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 1080980466318360660) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227943) (lf 8560172037099036901396) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 123156845821976) (lf 123708011454623) (lf 123708011454623)) (node (lf 1941645) (lf 128655746760810) (lf 1941645) (lf 1941645)) (node (lf 1925227) (lf 8855473106447699329120) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 6125057710773940551712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 100066028216374) (lf 8781695105466144456742) (lf 4630683653)) (node (lf 15771984035) (lf 116559776546900) (lf 15771984035) (lf 15771984035)) (node (lf 66526963769429) (lf 9371900852629469298742) (lf 66526963769429) (lf 66526963769429)) (node (lf 974899) (lf 134704671424600) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1116992772206690358) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 1117012564825276506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708908190) (lf 1117021363334217834) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 1053967664244621323) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369543813) (lf 1026937269984591912) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777123) (lf 9371972926716181774420) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424565) (lf 6125039690877872898070) (lf 3424565) (lf 3424565))) (node (node (lf 3422904355) (lf 12885491736) (lf 3422904355) (lf 3422904355)) (node (lf 14966972619) (lf 1008922876307046484) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458493610) (lf 9372063008604333998182) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359083) (lf 7305703374689027883040) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899282969) (lf 131951865233419) (lf 891820490707484740) (lf 4899282969)) (node (lf 3288719403) (lf 1026920781068402742) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007636) (lf 9371954895824997842998) (lf 136354476007636) (lf 136354476007636)) (node (lf 2040053) (lf 1103503968992739416) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 125353386082376) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1117021360918298730) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 128649974693960) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 1144050653854679160) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457193447558) (lf 1080987063388209192) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870067985174806694) (lf 1026943867054456918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 8781388851895389683734) (lf 3342661) (lf 3342661))) (node (node (lf 10773348921001831055364) (lf 139646433034264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5704933443) (lf 1026940573351444570) (lf 5704933443) (lf 5704933443)) (node (lf 69826572574823) (lf 1103492968776024076) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391859) (lf 8191327234213792120864) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 7969885242734605287460) (lf 286731)) (node (lf 100617059360931) (lf 1117015860944044056) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311307415701) (lf 1117021361992040554) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994831) (lf 1103490771094913056) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11611021453) (lf 136348502523944) (lf 7969885260326791331908) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 123155772080200) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832853205) (lf 1008922877649223764) (lf 14832853205) (lf 14832853205)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747794) (lf 119855827861590) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115221553312) (lf 954863182198259752) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007331) (lf 1053968763756265544) (lf 15504007331) (lf 15504007331)) (node (lf 3408153) (lf 882806691967041556) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 116553870016536) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 1008906383632629814) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129453998121) (lf 9371981937213971415130) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408215) (lf 8560172038198548529174) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 123151744958475) (lf 972878685722574886) (lf 1597579)) (node (lf 10920940892388331929636) (lf 10469687336) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1777753) (lf 1008906378532159542) (lf 1777753) (lf 1777753)) (node (lf 202317723664432) (lf 1103500667102363686) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1302667) (lf 136350985707640) (lf 1302667) (lf 1302667)) (node (lf 450611) (lf 119857237147734) (lf 450611) (lf 450611)) (node (lf 69825498701903) (lf 1144034165005467738) (lf 69825498701903) (lf 69825498701903)) (node (lf 16376496348) (lf 7305793435686459179020) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 5771952168) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 8634058127770183745620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424553) (lf 8191246162823429537812) (lf 3424553) (lf 3424553))) (node (node (lf 864779649745649808) (lf 136350985551896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1695823) (lf 116559775957064) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098570) (lf 9371999954911015813216) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3490145) (lf 7305649331493499338784) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 116558702633044) (lf 891813893100847152) (lf 13221601413)) (node (lf 130304007577771) (lf 125355869569124) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426865689) (lf 1035927976699150390) (lf 66526426865689) (lf 66526426865689)) (node (lf 1666396739890462770) (lf 1103490773510832196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 12885606411) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1053965468576858208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144036915530023070) (lf 116554004594760) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260675) (lf 8191029990041315360788) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 1053968763756265483) (lf 14698127515) (lf 14698127515)) (node (lf 47833655337027) (lf 119852807929896) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 8855491114249139077204) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359031) (lf 7969714098252183502870) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 128655746220056) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 1080980470345105492) (lf 16040845519) (lf 16040845519)) (node (lf 15906726117) (lf 9372063014101892137072) (lf 15906726117) (lf 15906726117)) (node (lf 3506539) (lf 999900283084193824) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1188989886728962052) (lf 139648446742539) (lf 1071964475802632260) (lf 1188989886728962052)) (node (lf 3154468903) (lf 1116992773615976502) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275530) (lf 9371981917422762115126) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8523817079) (lf 1103512765488545886) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 128651921014856) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 1144050655263965304) (lf 12013887643) (lf 12013887643)) (node (lf 15101304993) (lf 1008926169741606984) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 8191093040436098662420) (lf 3293453) (lf 3293453))) (node (node (lf 990878240020267148) (lf 100066027552792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528773) (lf 1080989262411497512) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 1035953265466703958) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260743) (lf 7305658333195195957270) (lf 3260743) (lf 3260743))) (node (node (lf 125355869642914) (lf 1053958868151468056) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916739) (lf 1117012565899018330) (lf 14295916739) (lf 14295916739)) (node (lf 69826438324327) (lf 1103512759985618956) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 10470088728) (lf 8781623046772594769956) (lf 548899)) (node (lf 1035923583015338118) (lf 1080989262411497496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002017000365523092) (lf 1144050656337707128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773452495) (lf 1103478676735262756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6346382602072256233604) (lf 12886310923) (lf 8191327254005001420868) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 131951865233480) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843421) (lf 1117009268706312276) (lf 1843421) (lf 1843421)) (node (lf 206716307046488) (lf 7305586270103599759372) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1237015) (lf 126452897726550) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 1080963973643681832) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1080992560946430024) (lf 1876069) (lf 1876069)) (node (lf 3293467) (lf 1044936278552674324) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 131948911853592) (lf 1318945) (lf 1318945)) (node (lf 1941707) (lf 1116992774689718326) (lf 1941707) (lf 1941707)) (node (lf 136905372803303) (lf 9150666044325327929434) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178841) (lf 8560181045397803286550) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 131950455947288) (lf 7305793449980110340134) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 126454307012648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106603545) (lf 1080963973643829302) (lf 48934106603545) (lf 48934106603545)) (node (lf 16175194289) (lf 1103509463463952426) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 954863185621057590) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 131951865233494) (lf 1466531) (lf 1466531)) (node (lf 123710025195727) (lf 1144037463540351072) (lf 123710025195727) (lf 123710025195727)) (node (lf 1720444884563640382) (lf 8191246158425383026700) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893719) (lf 1035951068658057312) (lf 5972893719) (lf 5972893719)) (node (lf 46734143692805) (lf 126450682888232) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892455) (lf 8412724220483030745172) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 8191327227616722354196) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453079184) (lf 100061329932312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6375989319) (lf 125355869110344) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245291) (lf 8855473108646722584676) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424613) (lf 6494001599448057430048) (lf 3424613) (lf 3424613)))) (node (node (node (lf 882795696851353733) (lf 10469687307) (lf 7969876242132420296752) (lf 882795696851353733)) (node (lf 130304007577765) (lf 136350985846904) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426767385) (lf 8265123229802647207990) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007219) (lf 1103509465208782916) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 128655746220043) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 1035953269090599012) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457315872) (lf 1053958868151468104) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 1117019160754192486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687883331) (lf 136347495612456) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 9372026969911710318676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244351) (lf 6493992586751244533782) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 5771952152) (lf 12013887651) (lf 12013887651)) (node (lf 1974497) (lf 123156845822038) (lf 1974497) (lf 1974497)) (node (lf 1974509) (lf 1103469879031496716) (lf 1974509) (lf 1974509)) (node (lf 3342703) (lf 7305793446681575456800) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 100059182333963) (lf 1044943977549987910) (lf 221195)) (node (lf 7449468967) (lf 12886179926) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287405265141786) (lf 9372026953419035902006) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8523800679) (lf 5903624713299868942348) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 139647037456456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11946770586) (lf 116559775957032) (lf 11946770586) (lf 11946770586)) (node (lf 6913040483) (lf 1117012562409111624) (lf 6913040483) (lf 6913040483)) (node (lf 3244303) (lf 828753600833699860) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 10469687320) (lf 2214846487) (lf 2214846487)) (node (lf 7047028805) (lf 1117019159478976552) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 1144040757645852758) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162443) (lf 7305703369191469744150) (lf 3162443) (lf 3162443))) (node (node (lf 125355869642884) (lf 119852807929880) (lf 125355869642884) (lf 125355869642884)) (node (lf 981901281160872082) (lf 1053965469650600032) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 110621361578709332567638062) (lf 134700107022356) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 100064618266648) (lf 828759099599880230) (lf 1204357)) (node (lf 26940786663461) (lf 1117024657037197336) (lf 26940786663461) (lf 26940786663461)) (node (lf 48934106488855) (lf 981890284097585206) (lf 48934106488855) (lf 48934106488855)) (node (lf 8855513644349823500462) (lf 1103490771363348516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647199) (lf 119858310889483) (lf 8191327255104513048646) (lf 647199)) (node (lf 132504104607889) (lf 981901277469032532) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810589) (lf 128655746220118) (lf 1810589) (lf 1810589)) (node (lf 136904835801273) (lf 7305631306099873546252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291973655) (lf 131950724382806) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 14161584323) (lf 119859653066792) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 1144046255204073544) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884619280) (lf 12886310936) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1810629) (lf 12886310998) (lf 1810629) (lf 1810629)) (node (lf 131957033582820) (lf 8634103170363527299168) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440987) (lf 8781650060673777647638) (lf 3440987) (lf 3440987)))) (node (node (node (lf 303109) (lf 136348770959384) (lf 7969885243834116915238) (lf 303109)) (node (lf 129204227498147) (lf 139648446742568) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882121) (lf 8486457137089800208438) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175145137) (lf 1103509463866605616) (lf 16175145137) (lf 16175145137))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 1695919) (lf 1695919)) (node (lf 169328146415636) (lf 1026940572277702746) (lf 169328146415636) (lf 169328146415636)) (node (lf 140202833862815) (lf 1144039662563606628) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114775790) (lf 8560289126291302236172) (lf 17114775790) (lf 17114775790))) (node (node (lf 10330573015638421454868) (lf 1117015860944044043) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15369543875) (lf 139646433034280) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 9371954912317672259668) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244337) (lf 8781650059574266019860) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 1053942375476805656) (lf 2885984291) (lf 2885984291)) (node (lf 1695943) (lf 136350985551944) (lf 1695943) (lf 1695943)) (node (lf 131407411765419) (lf 9371999957110039068772) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359079) (lf 7969741125347505913888) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2751668229) (lf 125354795655268) (lf 8191327243009885143088) (lf 2751668229)) (node (lf 1062946280693907596) (lf 954863187030343734) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15034163412) (lf 8412724203990356328502) (lf 15034163412) (lf 15034163412)) (node (lf 1859795) (lf 1103509465343000646) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 116557292929096) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 1144039660147687524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025212121) (lf 119852807929928) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 8191075026037589147668) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854519879) (lf 1117012562409111592) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9076870068535266394278) (lf 1035947767908483158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))) (node (node (lf 2751766563) (lf 126450682888216) (lf 2751766563) (lf 2751766563)) (node (lf 131956429406352) (lf 131952938975318) (lf 131956429406352) (lf 131956429406352)) (node (lf 1941677) (lf 134702523580428) (lf 1941677) (lf 1941677)) (node (lf 3457393) (lf 7453376406470775062560) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1269899) (lf 116557292929064) (lf 1044953873154637912) (lf 1269899)) (node (lf 16040468655) (lf 126456723374182) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 123158187999304) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986798647) (lf 6493920523659648335884) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893637) (lf 981901276328181844) (lf 1677893637) (lf 1677893637)) (node (lf 1432213954964602910) (lf 125355869110312) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 7181492323) (lf 1053965465221333064) (lf 7181492323) (lf 7181492323)) (node (lf 3195157) (lf 8191102047635353419796) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 126454307012632) (lf 4228112411) (lf 4228112411)) (node (lf 12175256455500754599946) (lf 1117024657037197352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642341) (lf 8412724223781565628506) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342667) (lf 891813891356016662) (lf 3342667) (lf 3342667))) (node (node (lf 30239724216359) (lf 136347495612440) (lf 30239724216359) (lf 30239724216359)) (node (lf 1531272257522516036) (lf 1053967668673855588) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203907735787) (lf 134702523662358) (lf 140203907735787) (lf 140203907735787)) (node (lf 3187075) (lf 882806693040783396) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 7305793448880598712356) (lf 286725)) (node (lf 10847144907794660253730) (lf 1144034160575987736) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119311307530389) (lf 1117019162968784998) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735759) (lf 1103492969715548186) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1206973497100812292) (lf 125351036780555) (lf 972885277557686334) (lf 1206973497100812292)) (node (lf 1369121227842846736) (lf 116558702215240) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 999920078253801626) (lf 136352327729224) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17114783975) (lf 7453151215494289850380) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 1053958868151468043) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953518256) (lf 139649520484392) (lf 12953518256) (lf 12953518256)) (node (lf 15369789603) (lf 1080989262411497544) (lf 15369789603) (lf 15369789603)) (node (lf 3277079) (lf 7305703368091958116372) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 11543052312) (lf 10805829787) (lf 10805829787)) (node (lf 14698504387) (lf 954863188104085558) (lf 14698504387) (lf 14698504387)) (node (lf 57731139051561) (lf 9371954915616207143002) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490133) (lf 7453367393773962166294) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 9060401176) (lf 882806693175001126) (lf 1597575)) (node (lf 3288670245) (lf 12886179880) (lf 3288670245) (lf 3288670245)) (node (lf 103367511432038939215151174) (lf 1144019870683217974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913457) (lf 1103478676869480486) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302673) (lf 128654404313194) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880016) (lf 1080980469271363668) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332690001999) (lf 1053962172457893978) (lf 53332690001999) (lf 53332690001999)) (node (lf 2007277) (lf 7305703363693911605260) (lf 2007277) (lf 2007277))) (node (node (lf 100065692762246) (lf 1026940568519524363) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 136352327729192) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1117009263874195540) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 8781532965983954173972) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 125355869110296) (lf 106113677893777) (lf 106113677893777)) (node (lf 14832672909) (lf 131954281644144) (lf 14832672909) (lf 14832672909)) (node (lf 61030076801099) (lf 9150621011627589025888) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375457) (lf 6493992592248802672672) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 100066027552779) (lf 891813892698193962) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 11544002646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287332377) (lf 981884780365398070) (lf 53332287332377) (lf 53332287332377)) (node (lf 811091) (lf 134705745166440) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 12886007880) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1144034162589548634) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144037465621479582) (lf 1144042961098489962) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195139) (lf 7231799298206673846292) (lf 3195139) (lf 3195139))) (node (node (lf 10671595675) (lf 1080989262411497483) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182341) (lf 1080980466318344232) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643239) (lf 8634112170965712289876) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473717) (lf 828750302432985110) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 116561118134296) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 1026937274816561236) (lf 16040714443) (lf 16040714443)) (node (lf 1062978719843958954) (lf 9150666053121420951658) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391851) (lf 882806692772347936) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1188972293469110276) (lf 136349911810059) (lf 972885284000301124) (lf 1188972293469110276)) (node (lf 3288719399) (lf 1035927980323160118) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 9150611981338590085174) (lf 1794139) (lf 1794139)) (node (lf 2007269) (lf 1103509466550960216) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 125353654517832) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1144042958682570858) (lf 16644513974) (lf 16644513974)) (node (lf 15101321377) (lf 131948912230472) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 738671706910261268) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 1144050653250650123) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126457663250566) (lf 1117015860944044072) (lf 126457663250566) (lf 126457663250566)) (node (lf 1908841) (lf 1035951066443415638) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 6494001593950499291158) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 116554004594712) (lf 125905692565667) (lf 125905692565667)) (node (lf 5704933395) (lf 1035947772606201946) (lf 5704933395) (lf 5704933395)) (node (lf 62129856897071) (lf 1103500665357533196) (lf 62129856897071) (lf 62129856897071)) (node (lf 3424627) (lf 6494001601647080685604) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 9059893259) (lf 8560181053094384680996) (lf 548875)) (node (lf 127005338427555) (lf 1144037459110920216) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510330671253) (lf 1144042959756312682) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994799) (lf 1103509462792863776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537246853) (lf 136347495235595) (lf 8191246189211708604484) (lf 10537246853)) (node (lf 1369155862660448272) (lf 125354795368520) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1810651) (lf 1026937276158738516) (lf 1810651) (lf 1810651)) (node (lf 1693419988264484952) (lf 8781316788803793485836) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 116558232961156) (lf 123154362794070) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 1008906378532012072) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1080990361923141704) (lf 15772442819) (lf 15772442819)) (node (lf 3162395) (lf 891813891221798932) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 123151745089560) (lf 14966579355) (lf 14966579355)) (node (lf 8634058124478159274122) (lf 1026920782142144566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 8855491117547673960538) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 7453376400973216923670) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 125353386082328) (lf 999900283486847014) (lf 1335443)) (node (lf 1400875) (lf 119857237147688) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 1026920777310076982) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107185) (lf 1103509463195516966) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433739) (lf 139649520484363) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 123155772080214) (lf 1499315) (lf 1499315)) (node (lf 69825498701855) (lf 1026943873228505184) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 7969876222341210996748) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 1117012562409111563) (lf 1677910037) (lf 1677910037)) (node (lf 46734143692867) (lf 119852807815208) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003056068993060733092) (lf 8855419056655101018196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162411) (lf 8560181044298291658772) (lf 3162411) (lf 3162411))) (node (node (lf 1008894837821505680) (lf 139649520484376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 11543429192) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098538) (lf 9150666047623862812768) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3514795) (lf 7969732118148251156512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 116558702215179) (lf 972878686393663536) (lf 11074183301)) (node (lf 95119232770189) (lf 126455381196902) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 1080963973643943990) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023669) (lf 1103492972534120516) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 119859653066763) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 1080987066341130336) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 1008922871206674504) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8559964871516177481748) (lf 3318163) (lf 3318163))) (node (node (lf 10671579283) (lf 1080990361923141643) (lf 10671579283) (lf 10671579283)) (node (lf 47834058006599) (lf 125351037157416) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 9150639019429028773972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 8191075027137100775446) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 131954281152536) (lf 11476983971) (lf 11476983971)) (node (lf 1843407) (lf 1117009267364134996) (lf 1843407) (lf 1843407)) (node (lf 1941739) (lf 1103463281961631756) (lf 1941739) (lf 1941739)) (node (lf 3162479) (lf 1044936279357980704) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1188989886728962064) (lf 11543052299) (lf 909835988728627270) (lf 1188989886728962064)) (node (lf 4228243499) (lf 1144014371380248630) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224275482) (lf 8855491097756464660534) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8121147495) (lf 1103512766159634536) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 131950455947336) (lf 14161207443) (lf 14161207443)) (node (lf 1458346) (lf 100067101294632) (lf 1458346) (lf 1458346)) (node (lf 15101272225) (lf 1026940568519524424) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 8560027921910960783380) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489035404) (lf 12886179864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5973286983) (lf 1117018059967332392) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 1144039658134208598) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293511) (lf 7969741119849947774998) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 1080980466318344216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 1144034163663290458) (lf 14295916691) (lf 14295916691)) (node (lf 61030076833839) (lf 1103472078591655956) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375481) (lf 8560036937906308562980) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 9518817198302440800260) (lf 10469179403) (lf 8560289139485441769508) (lf 9518817198302440800260)) (node (lf 1035927981061849222) (lf 1117018059967332376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9003002018649834291348) (lf 105565330669622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773452463) (lf 134702523777060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253969) (lf 11543830600) (lf 8560262135479863541828) (lf 253969)) (node (lf 106114751766673) (lf 136349911810120) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101304989) (lf 1144030866470584404) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456473) (lf 7969669056758351577100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47832447000599) (lf 126450683002891) (lf 47832447000599) (lf 47832447000599)) (node (lf 6644359235) (lf 1144014369366392872) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 1117021358502264904) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178785) (lf 1071957876316946452) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793625) (lf 136347495235608) (lf 53328528793625) (lf 53328528793625)) (node (lf 1663117) (lf 1144014372453990454) (lf 1663117) (lf 1663117)) (node (lf 136905372803301) (lf 9372026973210245202010) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277145) (lf 8191327228716233981974) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 131948911722507) (lf 7969876236634862157862) (lf 1089541)) (node (lf 11745468587) (lf 128653330300968) (lf 11745468587) (lf 11745468587)) (node (lf 53332287348809) (lf 1144014369366540342) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175177961) (lf 1103489672657010736) (lf 16175177961) (lf 16175177961))) (node (node (lf 1695879) (lf 100064618528822) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 136349911810134) (lf 1466515) (lf 1466515)) (node (lf 140202833862875) (lf 1053967670016032868) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884563509310) (lf 8560181039900245147660) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214797333) (lf 1035951066443415563) (lf 2214797333) (lf 2214797333)) (node (lf 11953868501719538221060) (lf 128649974579240) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616135) (lf 8634085149367948017748) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309867) (lf 8560262109091584475156) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453062800) (lf 1008906378532012056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449731143) (lf 126455380754504) (lf 7449731143) (lf 7449731143)) (node (lf 130307900137643) (lf 9150621013826612281444) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457381) (lf 828753601639006240) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 119857237516378) (lf 8560172052492199690288) (lf 1237127)) (node (lf 130304007577741) (lf 139649520730238) (lf 130304007577741) (lf 130304007577741)) (node (lf 103971162662587912732344344) (lf 8412697182392592056374) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023651) (lf 1103512763743715396) (lf 2023651) (lf 2023651))) (node (node (lf 1319057) (lf 131954281152523) (lf 1319057) (lf 1319057)) (node (lf 1107986675685277862) (lf 1053967667600113764) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 193520556818464) (lf 1080980466318344264) (lf 193520556818464) (lf 193520556818464)) (node (lf 3383707) (lf 7231844334202947633172) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1144040757645852683) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027664488512367419458) (lf 1008926169741606952) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407143297191) (lf 9372062998708729348180) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277119) (lf 828752501456273430) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 119852807815192) (lf 15235113123) (lf 15235113123)) (node (lf 1843345) (lf 125355869110358) (lf 1843345) (lf 1843345)) (node (lf 16175177901) (lf 1103472078054785036) (lf 16175177901) (lf 16175177901)) (node (lf 3375473) (lf 7969876233336327274528) (lf 3375473) (lf 3375473)))) (node (node (node (lf 352267) (lf 12886007848) (lf 1071965575314260038) (lf 352267)) (node (lf 7449600047) (lf 119859653607514) (lf 7449600047) (lf 7449600047)) (node (lf 122610379350219) (lf 116561118134344) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800663) (lf 6051198665889813790732) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 139646433034251) (lf 1220629) (lf 1220629)) (node (lf 11946770586) (lf 11543429160) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 1144034160575987784) (lf 7181475939) (lf 7181475939)) (node (lf 3260687) (lf 7231871355800711905300) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 119857237147672) (lf 4228128799) (lf 4228128799)) (node (lf 7047159881) (lf 1080992560946429992) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 1080992560946430038) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 7969786155846221561878) (lf 3195211) (lf 3195211))) (node (node (lf 1368103) (lf 123151745466392) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 1080987067414872160) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332299202606) (lf 1103489670777962516) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473785) (lf 7305703376888051138596) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 12886007832) (lf 7305703377987562766374) (lf 1335429)) (node (lf 2751782949) (lf 1144046255204073496) (lf 2751782949) (lf 2751782949)) (node (lf 52232641470535) (lf 1026926280371372086) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762365821102) (lf 1103492970386636836) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 647215) (lf 125355869397092) (lf 8560262136579375169606) (lf 647215)) (node (lf 864788446912544912) (lf 1008922875233304660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 131954281152598) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 7969732107153134878732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10256777044239291965458) (lf 136348502523990) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15235326147) (lf 123158187999272) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 1144050653250650184) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455674384) (lf 11543314456) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1941701) (lf 119859653738586) (lf 1941701) (lf 1941701)) (node (lf 136355080093924) (lf 8855464099248444571744) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 7969732114849716273178) (lf 3473755) (lf 3473755)))) (node (node (node (lf 565253) (lf 139647037456408) (lf 8560181054193896308774) (lf 565253)) (node (lf 15772000427) (lf 100067102130230) (lf 15772000427) (lf 15772000427)) (node (lf 48934106505241) (lf 8634031089679745056822) (lf 48934106505241) (lf 48934106505241)) (node (lf 1085498367919587504) (lf 16443179070) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600842271574581133446) (lf 1008906378532012043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 1035947771532460122) (lf 1499191) (lf 1499191)) (node (lf 140202699612367) (lf 1080990367291932774) (lf 140202699612367) (lf 140202699612367)) (node (lf 17114775774) (lf 5903633724897170210836) (lf 17114775774) (lf 17114775774))) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 116554004594728) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8634103163766457532500) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309873) (lf 7231817313704694988822) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 1080963973643681816) (lf 2886000675) (lf 2886000675)) (node (lf 1827023) (lf 139649520484424) (lf 1827023) (lf 1827023)) (node (lf 129207851638955) (lf 9150666049822886068324) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408231) (lf 8560036935707285307424) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2751668241) (lf 125354795368459) (lf 8560262124484747264048) (lf 2751668241)) (node (lf 1062944631225090188) (lf 100066027814966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354476007636) (lf 8486511180285328752694) (lf 136354476007636) (lf 136354476007636)) (node (lf 1859763) (lf 1103512763877933126) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 9060401224) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 1053968767111741542) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321437) (lf 123151745466440) (lf 15101321437) (lf 15101321437)) (node (lf 3260681) (lf 8560009907512451268628) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1144042957273284714) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 1144034160575987752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8781695141208057757862) (lf 1080983764853276758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567))) (node (node (lf 6778298403) (lf 128649974579224) (lf 6778298403) (lf 6778298403)) (node (lf 1728595) (lf 136350985551958) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 134699570151436) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7969885240535582031904) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 9060401192) (lf 1071975470918910040) (lf 1400971)) (node (lf 11745452199) (lf 128655746629738) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 125357211287624) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 828743704692031500) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704458261) (lf 1008922874092453972) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719070564040734) (lf 126455380754472) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181459491) (lf 1117015860944044104) (lf 7181459491) (lf 7181459491)) (node (lf 3227925) (lf 8560036929110215540756) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 128653330300952) (lf 6375596059) (lf 6375596059)) (node (lf 12175328513094792527882) (lf 1144046255204073512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454227529) (lf 8486511200076538052698) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375445) (lf 972878684648833046) (lf 3375445) (lf 3375445))) (node (node (lf 56628003282983) (lf 139646433148952) (lf 56628003282983) (lf 56628003282983)) (node (lf 1531272257522515988) (lf 1080989266438127716) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192090831) (lf 1103489670912180246) (lf 132507192090831) (lf 132507192090831)) (node (lf 3219847) (lf 891813892295540772) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 7969876235535350530084) (lf 548869)) (node (lf 10847144912193109426215) (lf 1026943867054456856) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 117112149942421) (lf 1144040760733057126) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735727) (lf 1103472079396962336) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293082253) (lf 126452897726504) (lf 999906875724562494) (lf 95118293082253)) (node (lf 11216124826914795094032) (lf 10469687368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990912328639266970) (lf 139650862661704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17114783927) (lf 7969660049559096819724) (lf 17114783927) (lf 17114783927))) (node (node (lf 85771907383428) (lf 1117009263874179083) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953518240) (lf 105565330522152) (lf 12953518240) (lf 12953518240)) (node (lf 15772475619) (lf 1117018059967332424) (lf 15772475619) (lf 15772475619)) (node (lf 3293463) (lf 7969786154746709934100) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 12885229592) (lf 10805829783) (lf 10805829783)) (node (lf 15772246211) (lf 100067101556790) (lf 15772246211) (lf 15772246211)) (node (lf 66528037642313) (lf 9371972930014716657754) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539285) (lf 7969876227838769135638) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 119855827861528) (lf 891813892429758502) (lf 1204363)) (node (lf 7046766629) (lf 10469572648) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215151126) (lf 954863182198407222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 202317723713640) (lf 134702523793446) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1433745) (lf 131952938975243) (lf 1433745) (lf 1433745)) (node (lf 1080969475564863632) (lf 1117009266290393172) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825498701911) (lf 1080983770222166106) (lf 69825498701911) (lf 69825498701911)) (node (lf 2007261) (lf 891813890684928012) (lf 2007261) (lf 2007261))) (node (node (lf 100066162565254) (lf 1035947770123173978) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235375299) (lf 139650862661672) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 8412697198885266473044) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 7453376399873705295892) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 128654404042776) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906414733) (lf 136352328155256) (lf 15906414733) (lf 15906414733)) (node (lf 61030076604459) (lf 9371981940512506298464) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 828752502127362080) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 12886179851) (lf 1044936280029069354) (lf 10000375941)) (node (lf 97318390292645) (lf 119858311430234) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865737) (lf 1008906378532274230) (lf 66526426865737) (lf 66526426865737)) (node (lf 811059) (lf 134703328297022) (lf 811059) (lf 811059))) (node (node (lf 270353) (lf 116561118134283) (lf 270353) (lf 270353)) (node (lf 101717107957927) (lf 1026943870812586080) (lf 101717107957927) (lf 101717107957927)) (node (lf 9371954918371161129118) (lf 1144046259633373296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227907) (lf 7305586274501646270484) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 1117018059967332363) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276495052932) (lf 1117009263874179112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 8855473099850629562452) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 7231844335302459260950) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 12885606424) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 1035944474071318612) (lf 14966972615) (lf 14966972615)) (node (lf 1071985919098699946) (lf 9372026982006338224234) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441003) (lf 891813892027105312) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188989885655154692) (lf 136349911965816) (lf 999906881764573252) (lf 1188989885655154692)) (node (lf 4228259887) (lf 1053942378832674870) (lf 4228259887) (lf 4228259887)) (node (lf 52232909905995) (lf 9371972910223507357750) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007253) (lf 1103512765085892696) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 126452897726536) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1117024659453182064) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 136347495612488) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 10469310488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035941177349128326) (lf 1035953265466703912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 1080987063388209238) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 828753600967917590) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 1008922871206674456) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 1053962171115716698) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574799) (lf 1103503963892465676) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473779) (lf 828753601907441700) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 10470088715) (lf 8191327236412815376420) (lf 286739)) (node (lf 127005875298467) (lf 1035953265466703896) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002018649834406084) (lf 1117024660526923888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485263) (lf 1103473179177041956) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11610988677) (lf 139646432772107) (lf 8560181070686570725444) (lf 11610988677)) (node (lf 106114751783085) (lf 126454307012680) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 1053958873923010644) (lf 14832853149) (lf 14832853149)) (node (lf 206716307161192) (lf 828744804203675660) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954848892909928580) (lf 123151745466379) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 1035927976698888232) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1117019159478976584) (lf 15772442787) (lf 15772442787)) (node (lf 3195163) (lf 972878684514615316) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 125351036780568) (lf 14966579351) (lf 14966579351)) (node (lf 1663173) (lf 1053942379906416694) (lf 1663173) (lf 1663173)) (node (lf 132506789404901) (lf 9150639022727563657306) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490135) (lf 7969885235038023893014) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 1044936279760633894) (lf 1597587)) (node (lf 1342097980609806346) (lf 123155772080168) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48934106603593) (lf 1035927976699035702) (lf 48934106603593) (lf 48934106603593)) (node (lf 16175194345) (lf 1103512761730449446) (lf 16175194345) (lf 16175194345))) (node (node (lf 1695883) (lf 105565330522123) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 125354795368534) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 1053965470992777312) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826438225983) (lf 7453376395475658784780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214797335) (lf 1144034161180262490) (lf 2214797335) (lf 2214797335)) (node (lf 55531042021443) (lf 123151745351720) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 9150566961834990714964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195179) (lf 8781541973183208931348) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079196) (lf 105565330522136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989323) (lf 119858310889544) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545428901930) (lf 9372026976508780085344) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375461) (lf 8560027928508030550048) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 116558702665812) (lf 1044936280431722544) (lf 13221666949)) (node (lf 130303739125925) (lf 128654404452458) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287234073) (lf 1116992771199778870) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007267) (lf 1103500669115629636) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 123158187999243) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 1117015863360159840) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690018337) (lf 1026937269984591944) (lf 53332690018337) (lf 53332690018337)) (node (lf 3482023) (lf 7231817312605183361044) (lf 3482023) (lf 3482023))) (node (node (lf 14698143899) (lf 1117019160485757030) (lf 14698143899) (lf 14698143899)) (node (lf 56630151028807) (lf 126450683002920) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 9371999948313946046548) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162431) (lf 8560009908611962896406) (lf 3162431) (lf 3162431))) (node (node (lf 12013854883) (lf 136352327729176) (lf 12013854883) (lf 12013854883)) (node (lf 1974479) (lf 1144030865128407124) (lf 1974479) (lf 1974479)) (node (lf 15906726061) (lf 1103464381473275916) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 891800691847708704) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 11543863336) (lf 972886383511928902) (lf 1138699)) (node (lf 7449468971) (lf 12886179912) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224209946) (lf 9371999931821271629878) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 136348502523976) (lf 12013756563) (lf 12013756563)) (node (lf 1458330) (lf 12886310952) (lf 1458330) (lf 1458330)) (node (lf 1013431976714764448) (lf 1035947767908483144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162383) (lf 8781388850795878055956) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 10469572632) (lf 1302559) (lf 1302559)) (node (lf 7047028807) (lf 1144039658134208552) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 1080990361923141718) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 8191102048734865047574) (lf 3342663) (lf 3342663))) (node (node (lf 125355399856260) (lf 1117009263874179096) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569923) (lf 1026943871886327904) (lf 14698569923) (lf 14698569923)) (node (lf 69826438291535) (lf 1103473178103300116) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 8781397866791225835556) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 10470121496) (lf 8781695104366632828964) (lf 1106053)) (node (lf 1035927981531652230) (lf 1144039658134208536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232775721031) (lf 954868686333313078) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372026984762366017742) (lf 134701180764196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 385041) (lf 116559776374868) (lf 8781623064364780814404) (lf 385041)) (node (lf 132504104607917) (lf 139648446742600) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810645) (lf 119859653066838) (lf 1810645) (lf 1810645)) (node (lf 136905775456441) (lf 6272586616372495335436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256632915856673923090) (lf 131950455947350) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 13356277955) (lf 12885491752) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1144042956669141064) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 891794094777942036) (lf 3211553) (lf 3211553))) (node (node (lf 53328528744465) (lf 139646432772120) (lf 53328528744465) (lf 53328528744465)) (node (lf 14832722061) (lf 12886310984) (lf 14832722061) (lf 14832722061)) (node (lf 1117024664621465828) (lf 9372063002007264231514) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 8560262110191096102934) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106501) (lf 136348502523928) (lf 8191237165519779430438) (lf 106501)) (node (lf 129204361732267) (lf 131951865233448) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769431) (lf 954863182332723254) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856689) (lf 1103490772168654896) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1433759) (lf 100061329932299) (lf 1433759) (lf 1433759)) (node (lf 417829) (lf 139648446742614) (lf 417829) (lf 417829)) (node (lf 123710025195679) (lf 1080989267780304996) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204310388959) (lf 8191327223218675843084) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972893717) (lf 1053965465221333003) (lf 5972893717) (lf 5972893717)) (node (lf 11953940559313576148996) (lf 131948912115752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029942616103) (lf 8855446078252865290324) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178801) (lf 8781623037976501747732) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 1026920777309929496) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 128654404042824) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962059) (lf 8855491123045232099428) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506533) (lf 7231871362397781671968) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 119857237147659) (lf 7969885249331675054128) (lf 1368199)) (node (lf 792728653582860428) (lf 105565331357750) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136904298930389) (lf 8634058111277509328950) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023635) (lf 1103500669249847366) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 136352327729163) (lf 1450129) (lf 1450129)) (node (lf 1107986675685277846) (lf 1080989265364385892) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1585320401457315872) (lf 1117009263874179144) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178761) (lf 7305631310497920057364) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 1080992560946429963) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106405347394) (lf 1053962166686400552) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135805189808295) (lf 1008926169741606998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309887) (lf 738672806421889046) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 123151745351704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1974417) (lf 126455380754518) (lf 1974417) (lf 1974417)) (node (lf 1941733) (lf 1103473177566429196) (lf 1941733) (lf 1941733)) (node (lf 3408241) (lf 8191237162221244547104) (lf 3408241) (lf 3408241)))) (node (node (node (lf 614411) (lf 12885229579) (lf 972888582535184458) (lf 614411)) (node (lf 11879702699) (lf 123158188490848) (lf 11879702699) (lf 11879702699)) (node (lf 122610379350171) (lf 12885606472) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800631) (lf 6124985642184786214924) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677893651) (lf 116557292945492) (lf 1677893651) (lf 1677893651)) (node (lf 1432179319744348190) (lf 119858310889512) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6778806339) (lf 1026943867054456904) (lf 6778806339) (lf 6778806339)) (node (lf 3293455) (lf 7305658332095684329492) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 123155772080152) (lf 6375612447) (lf 6375612447)) (node (lf 12101532535098123534404) (lf 1117021358502264872) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500754985) (lf 1144046255204073558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244363) (lf 8191147084731138834454) (lf 3244363) (lf 3244363))) (node (node (lf 30239321546787) (lf 125351037157400) (lf 30239321546787) (lf 30239321546787)) (node (lf 46734814781461) (lf 1117015864433901664) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361574202983892762670) (lf 1103490770289606676) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506553) (lf 7969786163542802956324) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 9060286488) (lf 7969786164642314584102) (lf 1597573)) (node (lf 57727112241189) (lf 1144050653250650136) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 1035933479626129462) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372026984762097385646) (lf 1103503965503078436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9961593105864873607178) (lf 125355869110283) (lf 8781623065464292442182) (lf 9961593105864873607178)) (node (lf 1080969475564880044) (lf 1026937273742819412) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332690034775) (lf 136352327729238) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521933496) (lf 8781388846397831544844) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 100615985488019) (lf 139647037456470) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624729795) (lf 125357211287592) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1008922871206690900) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162407) (lf 7969876226739257507860) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884619280) (lf 116559775957016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613965) (lf 123158188621920) (lf 1613965) (lf 1613965)) (node (lf 136355549880550) (lf 9150612004428334268512) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490139) (lf 828753601236353050) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 10470088744) (lf 8191327237512327004198) (lf 1409392645)) (node (lf 11745452195) (lf 12886311068) (lf 11745452195) (lf 11745452195)) (node (lf 66526426882073) (lf 8855392018564662329398) (lf 66526426882073) (lf 66526426882073)) (node (lf 974947) (lf 134703329247300) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1053962170041974874) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 1117019164310962278) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114710238) (lf 6051207677487115059220) (lf 17114710238) (lf 17114710238))) (node (node (lf 1270031589404983306) (lf 1144037459110920203) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369674949) (lf 981901273039798312) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798886) (lf 8855464092651374805076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 7305604289999667413014) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 1116992771199516696) (lf 3422871587) (lf 3422871587)) (node (lf 1958095) (lf 116559775973460) (lf 1958095) (lf 1958095)) (node (lf 1071986469458690250) (lf 9150639029324633423974) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3424615) (lf 7305676353091263610912) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899151889) (lf 126454307012619) (lf 118759604551742) (lf 4899151889)) (node (lf 1062946280693858444) (lf 981884784794615862) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16644776148) (lf 8855446061760190873654) (lf 16644776148) (lf 16644776148)) (node (lf 1728691) (lf 1103500669518282826) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 9328836680) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 1117019161895043174) (lf 12886417590) (lf 12886417590)) (node (lf 123710025212065) (lf 125351037157448) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293449) (lf 6125057704176870785044) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 1144042956669141003) (lf 88521223348365) (lf 88521223348365)) (node (lf 113263053914246) (lf 1026943867054456872) (lf 113263053914246) (lf 113263053914246)) (node (lf 9076843046387410583718) (lf 1117012562409111638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 8191093041535610290198) (lf 3195205) (lf 3195205))) (node (node (lf 6778331173) (lf 131948912115736) (lf 6778331173) (lf 6778331173)) (node (lf 5839167571) (lf 139649520484438) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929895) (lf 1103489670241091596) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506545) (lf 8191246169420499304480) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1663115) (lf 119855827861544) (lf 1044957171689521246) (lf 1663115)) (node (lf 16040452267) (lf 131954281513072) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 126456722931784) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114800375) (lf 666609714825691148) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704425477) (lf 1026937269984591883) (lf 5704425477) (lf 5704425477)) (node (lf 11732696719070564040734) (lf 128654404042792) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504023779) (lf 1144037459110920264) (lf 15504023779) (lf 15504023779)) (node (lf 3162391) (lf 8781397857995132813332) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 131951865233432) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 1144050653250650152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227497) (lf 8634085152666482901082) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391829) (lf 999900282413105174) (lf 3391829) (lf 3391829))) (node (node (lf 56628540153895) (lf 1008926169741606936) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531270608053633044) (lf 1117018063457157220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192090799) (lf 1103490770423824406) (lf 132507192090799) (lf 132507192090799)) (node (lf 3416479) (lf 999900283352629284) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p33564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486e317921989da0f6a90bc18909c606b21b3c05906cd48562e7825aa42717ec35f5211a3061d5e3d18756a41f129c5e8477b8eb61dea386c7fb0e19483606d812b022d482e03d818d23c948260ef90c0a40f015c0c382cb02411bd60c380bc8c4309fc310409f8dea027a902c0d7077602f28f2c0d70e070ef405e46f3813e1bcc3f5870323ca045a901c075233548063b286d6a3ff1c3c3b351fd80ae15341b251fb8fc61ef2378c09f0eea1bc28dcd1b9033d0dfe189837ea2eb45d404f515984d645628fcc0d723e947de3b387758ffa1dd28fac07d04ee02f28f9c06314091bbe04f86ef0ff61b5c03480050ffd45de04f917702311da604f86ef0de61fec3f586d70ed2019c0038354871b01fc1c651f180ae09e405e51ef82f601cc8f74727857e1c9a8f7c0df057e466a042c0370109478e06483ad23c547b606483b30a72478a8f5c09f0de61b6c03446f98df2027a8f4c40b08c5479e097811886ff169c1bf51e5857a08428f1c22906de1b228f0c6ef013d1ffe0f982048fc71ffc3f1864aa3bf18ec15251dd843a00ec03251db8db61cea8ecc12f018e08841328726a3af00f41b98066a2cb05bc8ea4727a3061e8c3938203001e00148b251838dbe1c1c8c15175a2ea081a8eac6af05f91d563e78754a3a718ec15047358f461cd28e8c055031e048a3b0c7eb0ec1473e0e3825aa39b0c24174476f8eb61dba87bc15f21ed472e024824d2393071c0f451c78de2027a8e2c68b05c90206060808100ce470e36d86e6a383037c08b51bf87ce127c23651bd893e36828a7c057229d46ee1f083fa845f01d411751b9a2f21c628dbc7350f461baa8dac0cf04a20a728cac079019e09448ca497d92fa03f455151b384f208428a2c3e108964512368c6d10f09453e13c914ea363441c26951af8cd61a3a8d6c5910ab546ae40287998ffe1e628d4c4d3220e1a423f8c7f30fe11bde37b809ea1eb1e3c3d6880a8eff1ffc3bf472d8e5a43d414251a7834e0c2235ac675094e1ad28a8c569218144fe06691509003200c400913ea34b0efc05e45ef8dea1c9404f85ef0411468e3fd872ca34306f429e82088e471fac391519f8bc22c028cec7190db71fac36d5199844246628cdc09f22ee04728c0c0d509da06ca397c72f23020a1a8ccc03900c91b963fe86e4a2ab45541435197a16a1eba8afc64b22be1eba8cac0490125464e03a81bd230e08c439091918ffa1cba8bad1750e45463e0d3830aa2e305c438fc09f01061bbc3fd86e28d9b178460146c38e3e1c9c36186cd0dae1db48b8518d8de6027a364c09f0dde1bcc36186c90dae1da48b8d17100d1462e3f58768a3131c9c3d1876ca30f06f41025185862610841ae518380ca000c08b51818ffa1ce28bfc07f22fb0ee405e517ba2ee027a8b9d173013d45e63f58702932f264c2f08996a2ef1c0c8bac7eb0de545ce37a90ef022d1cf6366873ca2e3001c1ab515180f2057c8a846ff8ff61bfa8b7c03b018e04bc8b6c06522a7027c8a986d68e231f3c3885161a2c21c7a8b5c179022d45a63fd871e8e1f1ff438747658ff61d928b3c71503351c1638287cf0e49459608b806522c71bfc8b0c7fb0dad1bee3fe86faa2bf200c3f0515d8d9a1c9a8adc8050f8b1ffc3e241f38e4e027c36686f683d707ac00e81f2a2b306f41015157850a455604f873722a71fec3775151808e024a8a7c1c504211f6e205810c8d9f1b3c3ed50b7a16e1a328a6c01f006207a28a5c4531359452630086ba8e9b11342c3910a8da71b4c3a65147839e0744330514587fa450e3c286910da31b443fb46d58daa20028a0c66d0aea1a3289fc66b0d6944f63f787418ffe1d0236ac6d50fda1a4289dc6830cc60b7435051258cc6449289cc66b0d2144de3c083fca26b01240f6474b90061d2a899c4d122631dfc3ff87a6a25f0f841fe512d891a1aaa3f2c7e50c951e063f98780a25719fc35d51298efa1e5e4018796a24f1e5c40187eca24b164c34e5123884a44863be878990061e2288fc2ef05e20acc122511d8a2219823a1c7f30e85446e184911985360a4c05e4511805a00bc288511783aa09fc12251158cfa10e4889c115084d444632790c2a21f09f4122510d8d62189c40088030fa9442e346910989a2441e3f887f30f5144162c48af0a20710bc880c3df07f543fe0e481c705e506be24881aea1fb124c0d7c305035d43ee0728106a1f301fc1e0831f071943de0708106a1eb1fec39b474f8ff61d3a879c0a9017206b21afc05906bd43c63b590ef8f9e1c120e5c1c903961982876c05907820d7a875c67f098143a634d8462a1cf039c1f950e5877a1352871cf331d96106c79544d58312130a0dac4a309a906be0da80a5035d43862ed86aa8d47198c35150df8cc619fc35050dd89ca436e1de83daa1b316842cd86810d41435e06983010549435633f86850b2d434e13d861ea1a313ac35550cf89ba1aaa26fc189035a137c35544c587760d8602c831706c1130626280b9098143360c484e5077a131a865c3bb06bd432633884510d21431e2ed90c58ca2430e24d86aaa1831a3c28d90bf8fde1ec63ff87b0a17b194485dc5db2173124c35550b78fda42d64018800a16719bc21f8690a16303c40a950af8862359a856c58d089a1a4a855c6710d2142a61f583ed0065429e0e6827d0431429624f83e708d5) (ReplayFast.packedGroup 6 0x24a4237c4a308dd4c1e039807707ba0fa4983531d8fee1a4298dc07300ee4b241f09137a26e1e6a98cc7ef0d21487e2468665243d4c5e24793158296120a989c7a70f521dfc3f883fd0c821a42988c10508254c3e282850300654bee22183fd01ea4bc60b6819309b14b961f48480a5ab4bec3ce87c925aa4c3c97886ab12961994972530fa5f61e743e492e6a5ab4b54986c935092a217a985c07700ea16ba984c64d0d554c1e2388928a607181c05e52fba5aa24d497c92fb260624a2982c5cb0d554c0e96a8935096a4c0c24086bd0c9a4bf2981d2d5126a12d4980c6570d794bfe24092fd87261aaa97dc07300ee11c41f38914a5f301cc03b848909224bde49492c912054bd614b8308a5db08f42e052d5a5be01cc03b92ed12964b5435586670ca61994481894125c2217c3e582ef0f3e052c9648928a5ab01cc03b92d50f961e7c246892925924bce481849910bd4b56976894b25aa01dc03a85af0bba1aea976d2ed25be4bc6355865311424bbe11e82eca5db126c42f52eb929a175445052e9838e0912973c5cd0bae252c972d2e112814b8e2e788a0a5c301dc03a92caa5bf176c45052dd8d1a4b6e3f887c6a5ab245433f8951086e19a432c807325aa24a496cd1bf25af4b443cd52d585de052c42f52d383260c1a968c7f10d214b3e1de83d901794b3603b80750ba217244a0894b259713d42d852c987c211c2963c76d231645748c6800b04094b1603b83b10f59033603c80cd01794b0e00d81e8a583123424352bf862e0d7a8fdd1fb0a7d4af69298198a57701340f752b986260dbc95bc357240201a295ac18901aa1c0a959c4210fd643c408e52b18fce1bfc37152af84ce0bda956c66503dd4aae01e80c904520dcc03452a98a0e16fa953c267254b1bdc3ab82f6a523031494852a3818a010438f52a1892a05b294fc03d06d60d5c94ed20100cd4146829905706e24142829c36b06da414a94dc27b0c660efc30d52998bb60ea294bc47d21614a560bf82bf022d4a4e18b9244a5230104041524b8b96492a397c1bb0e5d0b3e09282cf2195488e27386aa8a1f143c911528f8d5a132a89fd13f02be011c12a8111251b125c945c6670d554a2624c86aa859f0b24167832386460c843305161a2c20812943c2bf23821c141015285857e036c8ac8705022d4a0e30286b8a50306e48ee91610405477e06b91dea4ff0c5c865527d89ca06ca93dd1c3010549e62e685c4a4ef140429452758b9217ec2e1527384f618c415046f580aa1bd2938c6390d5549be2328140a4db174c355526b89da43a2934c17b027d499e15682f2a4cb1c3c38b8198a4c7174c86152618c3e187492fc5070b8949761878354a4b717f405e52598b9e097292bc02f06bd49560cd925381061b9438b5251a3da0d1a927c2bd040d49361e38364a49714042e246fd8dfa1b9a924c5c90b89491e8ce819aa48b0f1c1af52058db61bf48bc920500cd490e24b8410a4831c14104523f823200568778014a31348f40669188a47b18d4355523b874e1aaa91cc6630d5548de210811ca2cf1eb48b35235892e1aaa919c3c906c148c627990c0a45f0f2405e472f84c61cbc119522d8b9a1aaa915c527068d48a61d086aaa44f037c0b886e30e1a04fa906c317068d08c603a81bb04614816080842f023147f606a81aca3df058c35541b1892606c28f6c31d063619828f3c06522c645aa8f1c7ab09a14786086849902d14766097916aa3271a6c2cf5189a4420f6a8c2d1910ea145c68c483568e671ccc3aa82f68de7015c379423184c608c238fc0710e3d17be13985eea2df030c8b850fd80ee478a401c26523d91ff60b9916e8ff7099c145437f80ee0dfa3f9c27123dd1fae1d79184810301c404047e9893643f20d7c499035d1f9e0b9920c8fcb016490247dd82e6479a3e9c17323b1021603880848fa309ac8c947cf809a07a209fc073027d0506039814086fb01dc1be437b80ee0dea041c071010508ce03a82328f9b1fcc3f247bf8fe61efa3c6c7f30f191cae3f9872a8f671fcc3d946c78fd61b1a37ec7eb0df91eb63fd91e08d831fec36047738ff61f323aec7fb0ee51d263ae87488f571eb43d5479f8f5a1e7a3c7c7ad0f1d1e163d687848f931f743e447c18fba1f023b8c7dd0ee11ed63ee87b48d97200c36547c390061f0a3ddc8030f751d6e3ad87d28ec71d6c3b147a38f461f423d0c7cf0f411e563e787948e371f3c38d46c58ffa1b123afc7fd0ebd1c763fe871c8c971fa432547e18fce192a365c7e10c95005636580148d8f1b1c00a46c58d8a0052360c6c1002945ae06f916aa3670eec8fe512580ae46ca88bc07d222d443e03e910ea197016486550dd81aa4372295c6650a55084602b82108433015c10c421580ae0852109c0570425085e02b8216848b01f4122469d8cc61a72208c6670821049e02a812682530154094409380f2024a092c0550249048e02a81228a53199429445318cca14c2296c6650a5914be332852e882b199c20a440f8cce103a209c66708251a7e331869e8d43198c35050b180f642c20a9c07b02a50d8e02c836286cb01641b250ed8d024492853c31f21d91cb602b90a684631cb411852258272066a911c50d006546660649198a4430e8c868521f8bae1aaa090c055030e048290ec26701960a128e0c17b057e4702872c4e521c9)) (q (ReplayFast.packedGroup 6 0x62c09153f9861e0da41aa53f7837209cc10253f587920d9a9f9c54d26f54fc630585070ab14fbe38a8198a36f1a1c35d4711a28e08422f8c37d0be21e8c3bc413f8e2204fc001800f236d1c4638987110e6a1ba4117800501054fb68618092a7d711a40a053e9830609d48ea51b784c646da9f3c17901be04729f2c3270cc14f8e1358208923705fc08e49178cde19a43368d6f0d7a1aec25d84b90c2a246c48b83d501794f8609182daa7bf25e407e8a9ea7bb03f442553db80ae084c01480bca7b319b434653d7866210043c187870f6a1d2428f93d58c8e0aea9e9c33127a313d428c513d8d0e1af2321c57b0c861ed428d863f0c8e1a3c89e82ba8c871d143fa82bb0c861a3a978c4a325e2191432085ab22b61ac2978c4a325e24f129e7c1df05761d143a387b50f0a146c32283fca79b19ac34653cb888215f49e4c33112290fde32283f70a3d4f1e1c483a8a78b128c23553c389ea1ebc3e185aaa783177c27d85aaa77f176c048825aa4bf01fc03e925ea77b0c149ddc2830c5141ae835836b20e94ee62ef84fb23f54ede812836b204d4ed680c90290b4e40c28b0d16100d145263429148a76701fc03d848f09094ec6340869ea75f04547bf53ad8c5e0f6a9d5c63905411ace85a86b2a7531e141fd53a78b0643029c7c07900fa0a5c9c7539f80f201ec9cf53a5891206b29d1c4f50a354e862c4868ea73f12540d38168a73b15fc28d5399888a44ba427c07f00f6122c9cc4817902e03f4427539b87be10cc1fe51e180f2009c00c807b23c205929ccc3e9090d4e5e3548168a72b00dc032539380f2006403e80290d564e46956825ca71f175412d52b9875a4ae29c6c019005207ba3fcc7f90d1d4e263389388a717094c150538985861a443fcc6d30ff14e1e251846ca70b1f344035383815a0284150538184fa0734109451786e6089c28b8b30a6ff475c8b1d163022d075613c937a83a7074c0ea8660a6fb01d413186f6a6f70714109537989c613229bbc1b90d814dd6069830105394dce03b83af0f594dc6114902ea6df09c40c1918ca6db034c9b5c18901794da61e48364a6cf16042bd8d0c900320043f653658af614849b1d0bf0d1d4d8627a851ea6bf4b6c2d6535d8c524d6e36787f4a53b4a741aa53599d0e04cc73751aba35611b29abc12d026e3dd29aac2df0d414d4e234837aa6a3013408651b7810646dc117534f82f2037c09f534d818202129a5c5cd0b814d261c78e84a68f036c06f8e70a68b014429381eea65b014401945098a124ca63448660a63f0a542ed808b04b54c3613181bb04654c1e1da853506ad4be60c580e9025122861e088a0a2f705cc8bd811aa5ef16b4979c22d05d94bc63cf880b0f3a1f242f085ab054f18fc358429f854e029c14f52eb855a0bb2973c49b012205b296fd0b50d614b56279851aa59b0f7c21683fc9c0314fc3dd87ae92ab1eac40541118922103a085c1110036042a4a8c5e10d6525361f4840e9297115c41848e98b921aaa450c31f06cd11ce474847311424bca4a0c5d90d5524d633190e092531ecc3e349038b9e1aaa239c47312a2198c96f86aa91434c34039807711424b2448148a19142240e246892891431e643d3844125aa255425184d090bf128c269483189160fa4208447388e61fbc9754473a65a25043e2847325c2252a239c7c508e64b343cc807300ee20c449a92f90d56199c99492f690631f1423992cd10621e6496a895500e601dc237892911421aac039807510be08f40a58e0090631e6496a895500e601dc41844738f324b544aa807300ee11cc97c89351063123498f4473a65a25044a6857b0f8a1e643d8883125aa25543358473126a4bc4481930708261044195842b0a321a3427887f525ce1b3c31385dd071e16fa978d32d128215ec41892d512aa19ac221868d0fee22843d592f0922b1dfc3d885190c8a0fea239d32d128225342bd87c50f321ec441892d512aa01cc03b92e7268a240c98384130656146448a84f10c8a11cc49483890b8a16fc240827f0966187a239c4af08e54d169968941268a0cc44745345922a10c49a1c3df0efe0fea99dc3e908254cb697587ef0f8a4cec96a895500ee01d42e885cb265a253299dd2eb0fde1e6499d893525f24d0633286aaa67701dc97587ef0f3201cc418933b12064b2449484430fee1eac24688a125e3217c04892f0a67f1234048933d829605aa99dd2d512aa01cc03b930708de24a42459339867e104a99bc44d0d214bae96a89550cd623a4348843b12294b8e19f852e9063217c97192eb125220c449a80f5092a1aac33389032636111c47453358bc216bc2bd93338f8a4cc63eb8626a5d74cc4971d2e325d54cc6418893526534ca442f532f847a0bca971d2d512aa01dc03a92e3129617842d787c50fae189c2bd89410bb22282996c94b0b5f17842d7532b8a0216fa994c48902964c9617793158ca61aaa989c1a7060d20c64188903088603d498980f51062240c2219315263624a403b807509a2127499287ef0efe1f141fe86450b62252c993c48d07121202992d2d512aa20c44819323888644e298ad2d512aa0f741fe89150efe129c98a4831a5aa255441883e9260e24a448a8799094610dc98ac7a709a120c642f92d512aa19ac24c883108a21a443fb87ab09a21274251931512514c862828032a63f) (ReplayFast.packedGroup 6 0xd441a6866f083e1a343f681bf038209c48434ecb8bae16824a5c021002e1f6c02a84e109da3e240978fd692731384833488186a22432410c36f06d602d40518057212a40d41ed863b1102414a0fdc5611d95059602c81fb1e560154763893909c21394794813306e23c6c412843b085e20dc410894b1da20e7c0b28812927315840fd893900b2015c77b80b501460f6c31d88811e0924e602c8f2b016a02c40518f2d06ea3ca427088bb12720f6c2ba947f126507ee1b5836f06da3bd40fd8f351e463ce4270947683f70dac0fd9154910308844404ecb9052018c44041fb86d60db40fd805700aa137427084e51e3e3be47648ed9025e3b2c20886570cbe3c6416d94129da302c40108153073e4a82765c0572456511440c41fb9dea015c02a8f331df63b2c79084ed09ce3b6ca1180c7073a0e3c0fd8f311da20eb4189945308ca12041bd84030eee48ac36d91dd1dd507ee06f8173018e0e3c1cf8f311d120eb40fd41c182e6027c37b871b22ba05cc1048115033d06fe0e081bf0d9515862668560918b1dac8c590ef231a002408c482f906e1a448a086930cd220bc2b285811189520e27f852aa8fb008400b84970936043aa2cc409247947a62d0859f09fe14ba792c0b3014618dc2d085d905413c7605a80a328dd1586a2c91e90aca3c941b68f1d0ac150ae3ba8720929f09c43934561816a028c1ed8f2506da0dac8f485611176015c0119483129e50aca42947d290f149c95d5485a75a425aa41c0570046163c95d947d9116516ea2d821d044a18ec80f545b9fd6088431d8ff6a8570db41b580570a7a38aca3b90349e4b22eca2d91e9117602d4051805900ae40ec1ed863b1e4a415a91ac0b501460db4851948307b547a62b08059246a51f41ba837323d2395ca3b908aa3d322ec02c91e91c9650ac231547d9176516c02c94251cb622ec84e942908c548d645d836b06de0db4a3e90951ca6509491a8462a8fb0db445d856123d20dbc1cd94251cca1aaa2b0d47d0ac20dac1b78ef528ee3c8aa41c0b5016251fea0f84c88ac351f402c8df71e5a50941b988751e3515762b086550ab951f645d80b5014651f41ed945b28fd52061ca8e82a8ff015c02c8ef70c763c14792c2210aca3c92a3ec36b22ab3bd47674f2591163c7688486929deb009400b86670cca0d1c6fa4ecf816a028c1ed863b275a015ca3c8ef51e4a3c0c06482211d9e51ec78e4ecf80ae3bd413983b500aa3b1405a80a307b6188ca1280b1004201dc8aa86ab285e05e424d81531d9d51ee1c8923ca8f30e6c91e5477a84a21d2a3ad47506ea0db48395475a0de0dbc83d5473825e3f12a38cf7d025e3f22a37d23d07b551aea35837328db0dac839546ba0c60dbc834546980ca519e36f873d051548ae01280172455501e02c8057204e088ca03863b20e55016293940483f701c401b80830dce1b8c36d91790f5a01940fd8116a8cb1a4c3689102a8c7016402a8f49025a3b5aa30c48d28a54ce624b9338a8bf19ac358545d871216faa2dc44d089e20daa2cc8bb08c1507e342941ea8af100c22c545586260deaa29c0b1004251468618152a89f122c35546fd81061bf408042d9855a0b62a26c013000a4adaa25c67f0d3d146627985189e9b0a5c185487b9e9a21eaa24c68305ba1a7aa23c94103dd50d610e8221286a0c047fb54459df20874774544381fa10027a1c05700aa04cc09c8f42a2bf0aac8af4f5188363d4294fc30f253d510602c8057287f3fa4112901ca86b01547ae812f1f59509e11081371dc13eee02b80551eda04bc7dd541b80ae015409981371d81457e27992d50cf6457aa07d40f2836243422788dca83710e421e88e0a81f20a440f843510493dde220881e9e9b24040ff88b2917722ec33180b5016250bc26148bba86a509c02b805511763e5481f8f4d05ba21c411182212146416c31d940e9e9b509c45d80551f2a02c405181b31fc604bc02b903f0166206411182212146477c82d48bba87e22ec7a64f6f8ebe0cd27a6c05500ae3dbc05980b1014606cc7a681391032088c1108f9923be3dda45dc05700aa50fc7b79427287650d416e88bb21da503a45dd41b087222ec49981ff1101506e40c941b103550fea1d8133105210d440f543d8b9a186aa1dc82510fa018c46e543982662092a1ad427286a015402c805720f241c47bf902d08361a843408683286f244c45a81ff10f950d605a80b10d4219fc2644ed39da604bc09a8ec29da73b4c0968f44a8670824382811ca863008400b810ca85f5094896542da84a1aaaa15d42528531024355542788b6198c91a9425816a028c2e983da8fd3028c05a83db0c761fa491e5423825a04bc76d52df9efe04b478847a5a5be1e928f1d1e31015508600b80230bae176c0f84fd1857e3f42a0fc05900ae18042b0540ba8160d1aa0ec49b0359506e0ff882e90eb0e6c355481d903a21d2462d40b105920764628063103950669ee8812a82f123c3554f099e12088c778541580ae015415682daa8270afc40d5411905e207c1a88824a81f02d405183da90e3206443e811510e13fce110821d1fe5503643c88b103fe239aa05c05900ae502627f855ea80f0164110904aa80b005c01181eea75b02d405193aca8070f7c9ff9121222950062ed912ca7ff03f496652af82ea4aba361c6c304094ff615682eea7f7))) (q (q (ReplayFast.packedGroup 6 0x15c762837706e605948138ef71c5240f434d810912961aaa0b2cec5038218e40b284e700b23c846fb86aa82cb18e41bb83731d8a3d6c0e0805902ca3a9c76b8e5b1e5a0d3c7f04ed780b23bec77a8ed69df7028c05881ad21d23bd48628ec78936104a753cec51eb60164a358e410fd23f1a0b2c63906ee00f41b98ec5038205940bb80c7016a028c1ed805900aa3a9c7638f2d025e3c5c9d6863b1e5e3c141db822100ca1b5c9b987ad1e4e01c4a404ea79df63a9a3e9c2bf0fa53b6e097924700c9042601080170812042424a84629d4f008400b9429021918e631c8377007a3b140e081650166016402a80231ef60e4c767818120da3f1c2ed85cd07460ebc06382451d4e4114135871e8c730ddc1b98ec50382016402a8edb1f263b3c7f0812f0166028c02c88190442087482c900d0c724e2a76dcedb03813b3e276942486ef01647ad8ec520c6070478d8057206601547c18e4b06ee3bd4a12908f04462064097834f1fa50dde02c8f5b1d8a070402b903300aa3e0c2768fd3025e0ddc11188188ee313fc29443779eb63b1402c80551f0607042768fd3025e418c215908f06ee1a6c3b888371d971fd43494ec59eb6070402a836b1e3a3b3c762905d1ef13b167678f1d06d63d6c0e0805509da3b2c762812f1da93b2e0e08ecf07a6124c1b7836b1eb63bec84c86ab03820dac7ad836f1d9e13b478e812f1fb21a6c1e98ecaa13301547c5869b1d963c827acc26522dd3b3e78e836f06d63d6c0e080551eb23b3c84c812f1dea3e2a84ccefb284a3bd47ec834f869e1aaa77ac0b501463bd41ed4f5980b2015471f946b1ef21fa4a394f1d82ca07047ad836b06de3c74791c42110493bd677d869b28b2118a767cef51d9e3c8a78ec0b50146015c02a8f791bfa3b147b48f8b1e3a0f6c266849309da3d1c063817703361c6436d86ab23ba50847ac4f1d8d3601546fe83d308c6102478e505d825e13b47e24fdd89263cc27cbc3a524753e360dc82029e2f015c02c8ef704e23c5a7adc39b230d3a561b6837120c507060e084931d293ca633786909d2b07041cd8e95281e0164794836b1e3d3a56a3e81c0869f02c40518161035907060e0816500aa008c82e8f5b06d60dbc1b6908d1f1a3f747648f751f0e3e5c0648221073a521c8688f5d1e9600ec1cf8177069e3a527eec1651eb607041b5836d1f1a10848c3947120a53e3602b918720693d6e02c80571eb640ec1b8918720653d6e0b281c120ba016402a80231fba37fc7c78ec71ee60dc41ba80c9044209947c18f93073a521c8688f5b1e920e3c01d813902ee3e3403293730dad3f760e080591fba414471b8f309fbb05940c081c120ba02d402c8265288a04cc0978e571fba43441ce9095211646241c98eb121320ebc951544584ca0884064816503021c9ca2280592111417605a80a300b20f6ca07905d2916395c91e548ba0ba503c05a80a307b60dac846923c90230ecc0c08421102251de064822104ca1eb48bb86d70006019282ed40f00ae0154a45836f20ba4104a3b8f96a917503c02c805700aa415c7c7903b212a03240c08265071e0e7c84c8eb126e600dca44c6e3010551de2109471844221f2a22c41910f9461e79c8f30838307048c3836b06da3bd47988f1ea30f059402c80551d8e461c7945439883220928a0c30123bd07060b281c1016a028c02c805528ea18ec1ed914120de3dec8c3c4192871450602a836b06da42347be906508420e748689471104907060e08164a12b42548458375211d42561b883732139070677d81c09e57395c1b88e4a9d5b0dac1b7836d2129070624e86ab038213bca12490d8ba63caa0fdc4211219070635580b301460c0493885db054505960fd81c102ca124c756836b06da124c846836f1e62424684680b30146425431d947e9d5b05940fd81c106d60db4756908d9e72393a756c36d06d6015c02a86ab073a424c7c3903520a613941c980c904ca3f54848817307460eb4a228eac8ac309ac8c341658382015402c91411f1e07ec0b2908d09ca3f7409780c71cae015c81d84dd0ac2008ca3b91dd20161f3c4a092baa8ef015402c8f8f09ca3f740b9812f018e491a8a0c37506e207ec0e0908d09ba01648a0908f1cb63cc2940c21d250145061b881fb0382423426e914100b251dc725923ca8ef3ce491e514186e207ec0e0908d09ca13742b080b3014601648a08fd31c9651dc828947fa1c20a82a3bc05900aa3e0c0b9812f018e392c02b90330442067c355871907461b6c9ca8eaaa88b00dc38f514183f607048a0908c9fd3508c064805900ae3fa4751803b238702148e18064a8470a0c1109440a11b016484d8e5906e24234a09c39b1e614bfe40091aea2ab1754355434f84ca06e438f8083069e1b9c3918204a2830e7479c90cea0cf19fc34e4f39804a005c3338665068d3cc61ce86aa9e5702cc05182a49df7008400b8efa9e43008400b928b02193bee333810c9db71a6c4a5c5d712953b460a593fc9297174c2d047db8d0e50520e0c1fb02ca07041b9836b2862199c22b8491080a10ac02c805509c213b47c88fdf025e20dc412866f0d1a1fb43c4842507ce4bfc41341c182ca07ec2b084e103821f6c2768fd68fb7102ca1841c180b2008400b81c10fb642320e0c0c7129610ac02b805506de50c422b840b104a203441b8f89206e) (ReplayFast.packedGroup 6 0x4a54843434d87e619820fdc109025a20940fd8109025a04042758f230ee61374406836f06d60db402b834d0fd240d48488fd520a6031c0b9878e8fd304040fd8109025a3c8c3b9836d06d642341ce90ce8ee704041b6836b211a3f7484944eb8ee607ec27284eb021204b4080836f06d60db402b90352126424440890528ee707ec275810106da0dac8468f3083f7042409681011e4607ec084812d069722ec41b42018442222a0fdc10106da0dac84680b501460f6c1008821073648f4080820103f60dbc91a888112650806080836d021204b41b780570d261fdc3d5834b1d5a41041c7839f21423ae41d68313040213621a5c0b501460f6c3118109025a04041b7836b06da036c02b863b0696414c81a9485233209941da853d0dae1bfc3b9883f252a4bfc2fa434b82020db41b786930fee1eac05a80a307b6042409680f50162015c1cf88191062130c3f4834b08420d3481f8eb70402135a40cc0572456516c40c47e9821204b441241b1820201540d88dfb06d6504c7bc41b1821204b40d846fb857e22d2100c03f00e2036c0b9863901861b9c37191790d8e1eb41008116836306c40308818836304240d8810106d60db405a80b30146016402b8f5b28d6419471f902523ba46647fd904923a618ec143c25324460f6a0d8c10106de042401c80590db21b940d8946b073e020c75441b183620a1c36c86e5021200e402a88550df6020c74746fb9e7204041b680b501461bec276947907b51bee08087e909ca3c8c83c42878dae1bfc36c8109007204041b6805700aa203437d8fc91efa40ac1c787e702e6036c83b83ad06260a1c36246fb8212015479c86d90dca040401c836d073a488c414839f112e1bec24e88bb221220ba44bcf450c723a3a37dc109101a1b5c37f810101b61bec7e5883f8302108408c46fb8212036c36b86ff0db200e408080570fba1f9c0b9834b08420d34362902d050f08043d641b18dae1bfc080836b06da042402a90651ef2036c0d884ed12723f1421087dc836304041b58057204a1b7c39e80b5014601641ed93ad0c4618ec835904904d208841434101821202d4051805900ae015408081b1204e3dec09686fb107e51ac27683db275a188ca03863b20ea412c13480c928ce466241fc05903623904a0946fb8212015402c81b11ef604b4720810128ea41bc3f484e5287241c20d8c1010212016402a81b10df620fc44b935720ae0dd482c805910aa3a940608057203a227436c91dd280a3fd244ec0c100721b940414897907e1bec79c810102123e5c44b812d00b2015c44e88c91bc20dd44a5903c9bc304b402c80572076252e8cc86d9121b1b949a648c99d6a0dd4758489d912e06c444e94051de922761cd838f025a032479c803900ca1b5c36c86e5280a3fa41328083113a48f486e489d80b23acc757818126e5225e064803900b2015c02a8f6b1f1e088409b837500ca3e4c36c86e510aa020c74948559e7202d41d09188907f1bec79c885b02011bee0808059107e1bec42d9094907f0404084805901ea215442d883f09d6105448685d70bb6252c464889d112e0cc4217908a9297069ca0c490d907e13ac02c88550d5520fe02c8855284a20fa42dc0b101463b3c27690c303592156333926b1e5520fe05880a30d564344a0e41b181660c0441f81b123be1bea41fc301121906c618086ab0162028c24d81b08df7016479c8e5b03ef0dcc7254101821201640fb81011f8620fc37d825500b2382c91446fb80b2382c05980a3002e024c24d86fb1fc2212e3558637054120fe02c80391d36030441f86e7010520fe02c80551e92036c02b8fb901ea518c8bc92951f9d040608481f702011bee1b9839f1fa5040602c80551e92036c07a946300ae3ee48cc86d70db21bec37280c90072040441f8fd3065a020c4a58e9b1f7e472c7d5937700ee0e547ed483f80b20e7c0418e9a8f1f466413291528dfb19bc212878f263907de0fb817300aa01640bb8f9102e23cfc6ff8109026a03d437e90cf09ba0e8c0b688128dfb015402c80571ed637fc09a80c7007202d4051942507b61bf47c9837304463e0c032839f0db23a4c407c6e50c711bf6a30923c83ef042409a80c7007202d405880a300b20084762942507b6215475186fd0d56125c24d848d0736054c407884b10b60dcc19681f70dce18e475a863b1d4a088441f41f7826a031c01c805900aa1b6c032919903ee3e4c31d8f7283ef45e406d87e703ee1b1a42dc05900aa3aac7c18fa1244e18e237ec0f500b2015433286a71e7237fc7258de102da036c37e833110b53a8ea128059073e0e8435586670cc6392c1b884591cad215605a80a307b6016408480571c522154751839f074240cc91e83732079215602a805900ae3dac06d8e29284a04d406380390c721bf437386e907ea45e4902871b0fba40ec0cd84591176127c355942f0936215277ad42300b2510476bc21d1fe93b160848ec50e323b5c36d8135018e00e402c805700aa3bd47b58e2901b648140e0903a9deb04d406380f52332477477a81c1102602cc051805925ce0f4c1cf82a120a1070627381c09deb016400b8023255a386a76bc109026a03d495088129d8b133408481351d4f031c0cd494b80ea06f436246398186020a1bbc49324d90d3e32d841283830e8c3554165a6b6189a084c1c100b2)) (q (ReplayFast.packedGroup 6 0x1dc62c88770a2df19cc2f186b0a16f42dc56b515389ea3c1285bc4f50b621f2c85b8ac084373d24314821b0a7d35166a28d4aa287035c152512987221aaa893c6810ab135162f18d44a22f116c351510f8bc217ac686510395362aa47c38aa4a1d317842f58d46a18f03f44c14dd7888a375a835c3cf20d5422e34683e1211542de3cf90a187c24f1284cd12907f542562578d64a12324543f7508f81fa25b2846c05103dd41ae81b905320d60f4c1c68319064e091c2978a7d045a0de453b8a7909ea16c43e58a7514e61e7c852508ba24e4f12843c4f520ef160c904506d872248e2835d037071a0c641938239072a097c831866528f614a2831c38d20bb007c0f75053852e0f3c1c6802f20a6415e1c89324a0a7054c825c185061140de81b8dcea093450c2005045852a097a81bc48d0296431c2414d498bbe3522400c8010d2140ce2f0857b1bf93fee19891029b9f373c7fd500d9a16344a7fdc48d1feb120c7f4c6510d553f861a18fdd83ce14ba7edc7f1235d3f663e687c69faf061405e4fd5a6121af24bbc0fd12ed3f4e29c8dfc9f9f4b6c9ec4fcb8882110c6834fc786624d927e2c66b21813f0e19893609f831dfc3e283fb1f7f19142d84e3ba5b616ba6fcc10111b537de35f86bd0d0a3aaa6fac2e5060d37ce33f86bc9bdf1104221842d19cd375e220842d13a5373e1ca848d07020e14116807f06f2054417582390d56198c32686650d7a373c7df8033017e00d406b80d507ae097c7dc81d90b4237d46f986631bae37bc27a85b10f8e1ecc28f8331144e2a4c2c48a949beb38347248e691bd238ec736817704ce0edc38f4df394522a9c2c48aa49bdf19943318e8f15ad375e332866315aa2a442c08ae29b9f193400b805500ae043c16d838f00b2015c6e78dd727ba04047b44dd79bf237cc6fa8def1bee060c02082710766030438f4dcf80ae01546ee8dcf1bae0afc4214fbf846a053c05e4fb984fe18727dbc10110913eae3d587ca9db7031c76d45f1876217c209fc267027d1c762b3871c9f431a949c84f97818e48927c9c18125653e3e13682fe9f1705fc9424f8984e24a1a440c18511011dce2e787729d5b3ab484a4f878bc24bc27c2c17d27d53e0e24693c69ef715a49b34f7983124de27bbc0d723a53dce136822e8ff7032c3fd437f875a0dfa7b8c26f23413da601b80809bff122c6ff4ecf839e3b3a464c18d119120460c688108c7300fc31c4f5b830e048a7acc0e927f53d262b392d49e7f172c9954f3d831a4a5a2dcc5b9222d3ce629e86c29e5f052c241865f05e53cb61e5827f01793cae32c82ec9e4f0a0c18446d19e2e1b448594f259e4a227c2e588a29e4b17642e789429e471fc43474dff829637fa790c1c504213c762eb8f1d0bb6227a78ecf1d0bb6174c4534f1d8bb6173445192e109ea1f1c3d98f0510d93c6e15682d49e2f03f49cd4f0583be4e7277dc6850d753bde2ee91b69deb09e410b4ed7805a006c0f747698ed20004006929c9d9f0b1c10a4ec5838a085275cd2db0d213ad628085cb0a553ace097894e9d6318ac9ad86929d5f032436144d78326135a0d5c30103550d6618783589d570f1413f85bb0c351b0ea2686c29d4b06f49f14ea3809a043a74dc491082138fe2be8e3e9d27342c68885df1a2d342e2f185e11a153a46748856f0b122cca748cb390ae6343a747ce3f1a0e16245984e3f8b16161c5b64939806e24e2705c1b904e2080a5bfca1f00c62dfa700c4891bff0fa42414dfd8cd642dc3584de18a8e4fd24a5c1cd221d07b6293805103da093c43a49398182470a499d43f04423b5a464c3c308fe131a44ec5cd0a1a0e1c2df48979442222e0ef8a4a910305649d281528357034c0d581b3053a0a94414c49522a918660e282188c2f185c05d86188ee708f412c471d89e64b542f18e0089cf09e410944238e3a1c820fdc433087210fc69c41b19eee20a2084c0b50166174ca1e410180aa04040fd810906da0dac7ad8f86821307ec08084e702120dac211836f00aa02d405181b10846015442d839b1e8d06c61ed885b247a3d3a084c4e703f606c4080810900720dac1b78423110250b4211805500ae1aa4246945307360e447b48f8b1d223cf47c2877300e20eb47ac8f7091030e841b5842306de015405a80a307b60e7c91e8f8a90ab126c0b644e783f60404084836b084600e427384e109da133402a86ab03820e747a38f891d22031c09a817724a9108e02a8f391bf907ee0fd842310b620b6276880d8cce1376331846288470424096810103f620b4084812d101a04041b7836b084607ec0d88057099a138442a80c71102137481b4881821204b4791810090ab015c7eb8fb71fb206041d984210ee651dc7e04833892e104a416c82d08c120be2eb88218cca42e2211c1fb0362108c34d846103f606c4211882109261a6c79c833f24da1682410c1fb0362108c34d845e8847042409681fb0202108c4108457105920860d881fb08461a640808025002e2082416cf2311752086a059410884707ec41b845f03f610ac080805900ae209419f94110842108c416855d0b02177434687f50fda1b3c85a86b1107a507c31388328dab1b54358481989c21194261481188fe054a3f4c173019645da3c7c0c325791dce05a80a30d3618ec79283db0b4213ae273934089bb05cc06d91b9107e) (q (ReplayFast.packedGroup 6 0x197c1774dad891e363e0a58ff4965b123407c8f2f12b30e444ac4a1d9e561af24acc3d301f2287453880f912b23f5491c8a1d14ee0de45418a81238629d250ec2971439238608088e092b303e44ac4a1d872a096a504c08f04b5256624686ab0c7f194c17640f981f23f046c7903701f208b41bc8959141218fc50e8df71659363e81b86c101f303e411a8d8f072a0f4c6fb91a100e242e46f38ddd1bd61abc4354d8f9b1e36ae33291289b274b2442b4d8fa0ae373c1c88d8f2472364a6c7c3b9071a00bc0a9839507220e3c07c80711b1e091c938863b1bbe375428b8de89b27373c11683791bee422a6c7c0b90472418c12f4d8d8b1a15d45b34d8587720e32503cd7f19ee114c5034d7f889a11444ec4d5989a6441c3464d4d894e3562696c49706824c42662c10111e523be08088ee91d704044754cc3a3d214c25bfc44320d61a4a5abccc515d232ba07cc0f9206e08b41bc92ff12b2282431f8a1d1bee324464a85af0f8e1fc48d7858718e92cb66488c8d266a325250ec63f141225641168df71f820de450e926b25962cb42d78cba965b0de49658cc70cd64b5c5094a1d994e32ac99a8ca28c7f28244ac82350122330c11683791bee4a1450e8b5716fe18fc3358f870b5e2cb45a0463f9a762d2431f87c70fe242b466c463f893616c431f8645274233643f787f7089a1e643d584d925e211c25bfcb570936354c69b8b450946335422692fb21592d5e6968d31167e19ac2d78b2d8f8e1fc49d04a1d8122330c9428379165a49ac50e85af0b6218fc5ab8443088e33fa5abc091093648d250ec0910936287433590af246928766d7922701fa2872596c09106f22d5c5bf866b0b5e1f1c3f88b2d08864e845aa4b2da79a16242c38b2c96ff36145ae84430b123efc3494b5781220de46ca8d810cd6110c7df86909413256411a80910936330c5048b572472324a5abc49b06f237dc91c92851aaa35446978f871a7128267e08a0912b208b41bc8b5716fe49ac96885af259632da5bfcca7194632ac27a85af0f8e1ecc7828b1a96af08b41bc8df3195249ac2d884f5197128264ac82350122126c661822d06f237dc91c9285141249ac5ab85af1b5a489407e8a1a96af2dfc68e4a099b26365c5ad85af0bc21f143eb8cf31403162c313495d85560aea4acc95912ba323c4ac895d140237dc662866b25ae272a500c959194a257611a8091198637dc942895d1a9634ac6a792471a6925760488cc3250a0de4500895d07c2110c574906b1b8e2de42c48692940302446c68d911afe2d5c33584430b124e843f7906b0e82192450080fd0576076412f82831d6125764ae8a090cd64b5a661c025220525764ae92851b55256624d8df71b1e256491c8d4c92b308d424d89592472330a4acc3e10122126c1bc923912b23724942929d1b51363e24d92391b1d4bfe81b86c101f14bee3f787f70f321eac23784d325e304f40c98168a5bb4b5c1e98a06a46b0f8491a52d781fa4512968c5b109ea32ea360c2350d813ae627a8eb90b611b0636083cf004a0e3295ec0911b7636ac221906b0d26160c5bc52b387c2126c91c83791b52372494ec4a3278a1e6c3cc87810f4e4a7426983fd032603d4973529d888a286294bc2e91c293efe3f7906b0f8a3efa94ac49b247149ae048849b06f21f2c3cf92c9027a0ee493552878bc2189a942c49b00fe069c1ea8169028a45f2935c38d02d64956017801f021948d634887ef0efe1e641fe92c901ea04f40b55103816a0e32835c49b0fde1fdc3bf87ab25f53f0624d934095d30f8424d90a10f361e643c087a725f52b3685084a314d31e7c40586b08d83126c03f83cf07ae4c940a280bc89fb124c91c43338f0a1eda196c6850ac503e681b822d06f241ac8368a690cca37dc07c90b922062a8a07cc665159a2ba492a90b901f216bc2f0866b0f8e1f2440486b1065a3e1c968844715150cb655c817d894e2aaa07ccac5246a2b441f08a970b0e1a4c3f787f50fee1dfc3cc87c51f821b3c3d583fd259211ac2d88333065a18ac26c80f901fa05f427e86c101964fba92acae5157e470c85c8acaa38719ac22192d721412ba657191c321722b3a566c66515ce2ba4560866b1526111c968879b214242e456652478cd6128c3a68cd2a47715bc8b78fdb9fb6201a91ac44315a133ee221844719f548ae2b793d8a15f110c857522787c2110c1fe877d0f2e42946bb522587c242843cd878107fa110468c5209831603a40a951dd8c920ff285bc0d507b529a6836906b046a40dc1bc8df7234229a2735c57b0c5129a6116908b09261aac85b8a691cd62a9c5549335153d39ae735920923ba0f8491285af0cd63ae2912cadb09ea16c43e38781218e0ff2904c431088e2a1a735cac315d6178473584af156929a65738aa5045a2ba456b8ac10cd613d41f085b10f8e1f2c3e6879f05564b245349205827a4ff28d0c3c50c3942de5518ae115c62afc5728ad507c215ec85b93cd0fde1dfc4be83fca16f10c4558508ba11642dc881d103153942de85b8ad1159e2b1c99a8acca16f42dc8e1844323ba3e1c8d08adaa3bb2b1455d85af0cd615ec96e51c395863e1c57550b7a16e2ba2845caa315962b8455f8ae515c6422c56a4f239e461f1a845c66b088615ec84551a189ea15ec2d887c70fe21a4a8ccc13d05dd461e2c884ff224d) (ReplayFast.packedGroup 6 0x524e24e84d0a73303f49cc41bb83761b1c398822ea923071ca09548fa5ae266aa46c2ab058540de2e89036a88b11aca228470a2134424348548b81fa2782994c66509fe4ca29c3c3e1270d521e19d852ea8fb51f4a3b5471888651c29afd35f0d1d521624d85d7003e02341a18d84a9031784500547d888a112467e547b9916113463a54779416278422089eea72302ac9c8547587861322a39c101103d519ea1082ec9bdf519c6f7943d03f727bc0fd8d24a8cf51cca389466a8b35164a1754739a3e34e421d8ccca8e310c42238cdca8d701ec177546799fa10bc6b454638cd619c43368c6aa82319fc35e912b0796130c0559410a88b04f4a22546189f6177c2d6545b8bc219dc886545981660912a29c2ed0612514613b80cf0541513617782f100fa5082a22c49d1f7d510603d807d05e150fe1e584d4a87b114421b844d13a550e605080ab03664782a17d421006650b60a482eea80b4ff40a49404a85350a421f845319b950a64eb843b13e950169fe9405028a048aa12c0a90985508e5f591bf17b9508615982b50065306634886710cde3062a07c2f105de01f432c940ea83f02ec05482a09f7f3efc35e4d859b0a0ea2a0ec3a901a20f6aa09c277048950460c69390a81f447c178940b84fe1aeaa03c66f0ce2311aa02c2ad0d0e414c16d53fb89860f2c35d45b985da16e433053ef8bc2517a0b2c16527994bde27d85eb25ed4fae228844d13b94f962eb9238a5f719042d6846d045a4bea9f1c1a506114f862538c96a7bb174491c53d3855a4f829e3d35d235d4ea62f1856f0c4d4e9e2af855b274b0f241af539d89324e6e2e89340a72302dc88f538b8b0e4d9a9bcc22d05e137f625384371bf94dde2f0936782ca46ba9b1c1cb03d14d5e09e8470a66b1a0c156932b85da0bbc4a5814502924f82991c6650bae430a883d10725d54c863c6879aa63b4c742bd85871a054c766db85811a2537de6fb8a1ca63319ac3388c6ea603175c94652f1808e024a96ec5d3247135362518d4ca57b077c57c52b384f218f28e1c4a3163943e6344850b0cc141b60ef8b02a0c712bc2518d68a0a7252c1764afd83be2bf27eac581162d03e607c8d638ba64a325e3c4af1ac52ba632e82ec8f3b42fc34646c18ba213fc2c7852888f3199c2ea944e864f122c1f48051009a104a07cc0f9064e2f2407c832708f21b0464743278ba641b46d5879d01f211e43608bcd08f2174c3608327078a0e34018802f15d20e4498a8fc095d302dc13f82ed05e2194ca28432788f2174c3608ae901f243e41bc83b907220e3435583270ca61934176894b178d3f0612282ec978f158c5e346c18ba6414c14b85d30d813c8e1f38bbe978f2f145e78f23178d1e767e080f90f3a2e627e0cfc11b5717446d54fc187a63f02791c66b0ad23c8c8314fc181f211e47e08c89192a324c64584a318ea1604226910927993f3e9b193d09f8303e464648218ba2208275cd0630ad23f3a574c47915d132ce65993d09b530cc49e98cb3a7521eda5bfc3df1abd2d5e8618a3e964f077c57740f988f203e4574c79d0d7e28741e2860726020e323cec5d3164e3f520aec15d04b903e62e9879d01f2198c57490c3149d2ba65bf80f892b303f41fe40f987a61e7423c80f906f230345f38ae912b236a2574d1c317e525668e18c0a81f32ba423c879d01f2256414b8b571b223ae46e44b5788f20de43ce8cb3012232945ab92b29d730f8495e4cb395962afc8e18ae28f3b41b43ce4b7f8cc61aac593c49b12b11e761e9879c963701441a3479d88f20de43ce866516361aac24d8a5514a6291c8e18a48963b17ac33986b096371e74574cfc112b11e7623c837915d22c6c58e8bff17d60f8497884f50f3a1e7c3e492cb045a4bac5c982ab0cee192a58ec3790cd62c9c5bf83e1163a32cc65cc43117a532ce27a8eb9171632a615587e326312dfe5f084430cd61a443f787b122062eba593cbe323862fba58ec3e109ea19ac850879b0f3a1f343e482a925e64b2a58dcbed18260de46008bf916361e6c3d9910317792c6e8528bde95d32ba414b80f88d831b049df40f992b203e49df4ae9964e2ba4658847906f2256407c809104ba076465c8ca921421e6c3d9936106623212574cae90cd611e44ac80f9012209740ec8b1b09ea4e9c58e4b1b8cd64b746bd4ae98cd611e41bc895901f2024412e8ae903b2328c58d84f5274d2c9e664847912b202446598cbb19562c9c1f0858316fd4c46116825ca60300c412252ff972a2f7c08a89aca5f704f417852f197d642845fb52d19d06108474444798ba611e294ec44927ad4a1611692eaa4d70ab4975868305ba252c16a524783be2c128a8c4a70d612cb60a79301090511e623c8b2ca0af13cc33691509b1f0aac33d86ca965b415c2468b2d1b1e290a91ac5310a560d0c990522783be2bca912c4f103b214aa82bc48d2682415c596848d1b1e123491c8a52a34303f44b75057965a415c2468d8f149d415e1e9848d165a363c24683790d56194c97990569d734bac1168eb8a20f252c78d51038b024f4a857c67f0d713cae3368f2a9e5f123c797508b864a4f92831c4fb0bd616aa14ec0d70539415e52592cb0f8e295452487f1264540de27f858f0a553fd624486aa88f33f5435e84791f7f19641774f2b8ad21a3a758c1df1449373e15685089b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd4a118af2a79f53945e7478b89ea074c15682a90cbe087c5e98b9317ba2fac33e849f07ce1f8c3c591151355456ea0786bd29561aea5e9c14b281e53520e9c1d317e652bc27a81d318ae50b49e792eb27fa5014116894b028a4f4c334868917a62f845fc8bf1095e17ac8ad86b0a79f13d4a0393cea95f074ca6653cfa0ee2be265cccb917854e162579198a1eb0ce42094b1da1ea109a0e9cb1d1ac2074a902c57b1fb64fba6b0c451086e26820e9c1d31ac22c7496c8bd883a7358458e84f503a619ac251903320ee19ac4c28b0125ae358c57950c98d22128c9e741d3a70a13d46b08b1d03a62f7c1f394e3240a52ba0e9c66708ca0bbca0292d9028a0bb44d08b87045a52b465490c9048a0f743f781d30f8a1a142d68bd70bbe358c5ed54e997360f9c6548b80a9cf0f848ccc7ef0f32466423652d98cde4b6417753e1845a1f14a6c53cf8fee1eac26981931be94b6609e92d8900319ac4004ecb9d96146a6b0cb1d18ae358457bcbe70cd62bda6b0cb1d18ae4f3c6c88d6109ea19bc83b8b5ca79f2c7462b940527c24f3aa11c3df19514f3e5f38af789ea2bda87cc43708862efa57bd07715ed142628490f9285d304e62b8b9c963b539c232821f285a4f3ca0292eb27fa252c09e814527a61a2460984a3163a1e7ca114b1d9016302c58e8c04a79f539c10f82ef027a2f7423283e7279d539e10f94e198ae2faa883c687220d52be21b94aea7c319bc3388c44a70b4bec9f094e1181a110c9c29247217d53965f683e129c732a45ca54e1a7c22f3aa6fc37908d54e162c18b04a5f7537c10f8bf7043e4e149f08c13181613d4a70865f0ca60ab45c994d517d60f843e6879b0f8e201c97d9263181d538610f8c1318ae2fac177813d270e1e6c3c0939913551f3615586770f99456e8ad85aca7c34c8c9f08bef29c24f84991940f027a052ca71940508862f8c5c6867125b22f52a71d32327c22f12a70d3e129bf087c9918bfea9af2e8c5ce8b8109ea53461f08ca8a8231d743714ecb8f6a3b2a85fd0bf0d254f869f08bd3280a4f84a0894cd08620f7c5c58ca909ea2fcaa66c21f17ed50465e193e1a80a503c0a593e12822110ca668bd909ea2f441f08b87195319c465454cd8886503c0a5813d0cde4b645f383df0cde13d46548b88a87308b42ee85aca8234f84a02940f029604f410f8bdd07be4f3e9e784f518154f3ea1193cf17254f86a02940f029604f45df8bc909ea2f045c283e7237e4f3e534879aa70b087c5e6536185724bfa990c60509854bfe34690bfa17e4e8a3eac67d0fa94a7634085930d3d1f5608a87d48c9719f4155864aa32f181c88c8f99a7c602f23ead32108d90cce19993608f230ef4261421fa646087c3c88bee8d671acc3ea4791843e1e445f94dc781fa4a723c8cdc71f325044935821f09364b745fc84f517c22f4c5c58bf50cea0f9c25787909b8f052ca078dc69f33087c5cf4f5f85be512a534c2ab0cfa1f324d3c57f279d1e4615593848da72bcc5e58b8503be465a10fca6929a24c8c4d38c0129ae13046a68be324d650e45c78bd5171a26941f382ab0872045488a8f951efe1e4434d86d303d62bec7cc82c5043e3d7a89ac65f18af052c1774b8fa5f2049415a82ee934f535c62b94d1098229a489a8c0d0946126c96e926b29be2f646048b8f134e10e408a8f951efe1a6ca668f98a26b535c62b94d1098229a499192ff094613d424d92dd24d6537c9f081df056e2c0457a8aed0cea44d29c2d385292d4f8624d92dd094649ac0f593e11ebe2f6c5c8811513514f860f58f5f27c22bd45c391978cee465a9f0c675232e261408a8aeca32f17842bf86b1232e4e8a97fd4d718ae53442608a6926464f8493592ff29be07ac9238f5ea9bf0494093802d056a3f0605b8fc0a7c3127c5ef4c57a9a2535c5f38c5717d2483e24d92dc98af2fb490784f518ae20143d893e098af525c62b4fd99fb25362153c2a70b595376320846ca5f7128c27a85e125f61ac2a6dc13d08d94f867828af69fff04b47ba4a699ffe04f424d92dd29ae29a4a6d4c5798ae4cd46224c578cea1ac42f0933518ad29a65d293e117362e745d18675237e178453447a58f4a134a6aec4a3094e3572a1cc6750cee3122907c4a3241d44d6a4b83e727093ffe9918ba129ae0bbc156849b28720acca6884c12646536c88f80a7016e06cc0b4913505be3ffa4f9c4a3094e27ca7ffd3e1164e3ffa9f0c4a327c1536ea688ba8a9b313d42d6519f89ea4e8c2d681df233d1b362f586cca9af052ca688dc79b8e53521c2c385284153560a592c1262e0e049c884c8a9a70e640b454d1a81e052ca0854cf83be2c02a66c57d0afe2bc2a65d3cb26615326198857d07c232caa63c4fb0cf6177c29fc1ff0a7d531689583cb1be54c869908426a9870f0c261508b878a422c1c6522f80b248baa60c03107e552fe222899ca97b19fc9aa54bb86460d9aa5cc16702d252de023810ca96b0a0438854b38a5201440f4549da93a332c21c89d0a93f527c66e843313ad52c605484c8a95f19bc96c54ad817609fca5454ab828a0f2c26154a989861afaa53c0ed02491f7e3ef84d0a94b4c8485248ed820223b2a51c5e1278d52863e292f6a93f10bc22489f4a93b10d422789e4a937129c8b747df8f561f7aa4cc3e7093e4452a4bc5e10cee1ac2a4ac48f2735) (ReplayFast.packedGroup 6 0x1fbc3d893d10656103c1ee8ca929c62e245c38b91095e40ca369c04511d60092022cbeb008a2e8ca028c5713da1b4c34987ed216a2ea45d286cd17351b4e2c0857b190501160228ba28d9b12bc9f7404597d614240e984f517d6009402284950da63b2c3f781df0f624f44195841307ba32a457645098b0215ec5dc404597462fac3458025008a101408286670f162254a028405020a199c28486170b2e0ba484086cd180d1e2e2bd8f7b11da1422022cba317d603d427a80450da61fbc3d887410f8a1e2c176822d17b6467c923478b9d960aec3218581055630ca022c1d3004a2e3c5f5868b05c6102c2028667099a1e2c334868521aa3dec8348f810d1a1fbc3d893a3008a077c17781551f9a05cc76d4c95845a32aa608c14b090d2fae5f58ba694d332cc5344beb97d6304432c82ad26a930460e98025092a48e45f58c9505de29a40a581451965301e60885df180d32ae1bc85b0870b197c4278385090d1426a358508992b2fac0e98495004a199c3558c9511d7074c24a946b17e60bb4475823f04fe1aec32b840f1a5a0ce4a2c4a69892a29a40aa84ee992b197c61ec39d081d22560808894981b0ca4a104bf989ea16aa5f5c1d3004a115c5d34bdb8b02160c2bd8b3694d30e7420a402597b629a4122802514d22fa63458be797be074a42ac4af10a90916156824497b70f4c0e94245a85a074c0d392eb061209dc12294531793007408692a096fb04547be4a69973229a4156802516fa535a534ca69004a2e6462b8ba9173a19aca474a69804a29a45e48c5729ad29a66478c57004a13d45348bc097931a1c9954a6997a632a4a028b8493db32ac6528ca70bc215ec9e687ef27c20bb242ac3e722251b4e34886930cde19c42bd8c4c804b00943299263004a1b4c15686590ca60aa432f81d3092a2e9c0d386ab179a2f245ed8c0b03a6069c27a8a6913da2fac3d486cb0efa0ff407a83a310a92f6e0a594d3090d2f260e9939f034e3484a0786bd09760c2435d849d04f604f45f587a908da1e6c3c083fd01fa20dc1534b7d856a197c0e9849502964c5c27294b893d719643eac2df0d3d1b4e32981d324c60ab415a86d30faa27ac0d38b7d027a052c184828317922f9c1f08c0d187a0cc48dd87830efa1b3c3cb846d095e35d42be862a93d71b4c5d147d58ca6074c9318ba3034e348c18446d38ca6074c93182ad056a27ac0d38b7d027a052c1848d230da62fa41f08bf917b630445c887d513512fe61f08c9517f22ef25f4cbe917a22ebc1ef8c948da72f045df8bcf095e1b4a691d12b04f6304e1ea82a093d7194c0e992631732304c4f54d21896a4c5a609c49524720ab432c865f02964c5c243839902d2138c9aa4c0f81fa4f5a5ecc7b126610cce19991ba93d72e745d294c9172d009601281d313d60f4c5ec4bfb828a4e425eccc0b14d253845ee8675182617846074b1d8cea2c743584a699af235546e583df192a34724f6c6750cee313a4f5d42d14d22fec9358b7d027a27b460689eb07c22f6461ecce318621f544ee49eb9a4230f46b089ea93db074c5348bfb092a4b744f64cb3879a132a5bec1d3034e1254a5c49ed96fa27b41f0926b05de04f45fc8d23066232cc2c28b009a47339461989df0fab12bc3ea4bf987c232542f08bf5175927b693582ef027a2fe46918c3f13da35862578cb987ce1f525becbcf07c232e45be4bfb97f62e8a5eccbd9095e0cc484c846c96fb346c1988cb30b0a2df25fdc1d3092a4b745348ba517f60f8464a82ef027a35842f08bf518ed35861f08cb9977a3256198857d19652fee0e9849525ba2fec6484c13895e2fd4358813d100a4f841794bfb85de04f464a8bf98bc22efc5fac675095e0f9c8d586b094d3074c24a92dd1826315c9358a6917cd2fb605484ca94d313d45c48bc117da2f445f485e107be29a43e392f329b12fce0a282ee97c3181c35d4af789721afa012c1d3004a19fc3438af717bf069c6fa4af78cfe2e9a012c1d328d62bdc5d381d30cc651aca168c5705de00943c54bd387c23c8a57bc1a7281e0c240a282ed04ee23ae1228023054d1ea61f083e71a491e2e2dc86ba804b051432b83f3004a16a615385a5a8160bb2153c3d5079a02f210fc4990821074e0e9821f26462fba10fd32303a62fec991878b0cb20aa432f821f03a62f4c8ad8d7f17c630045ea866b1a9a1a441f387ef0fda1e643e287e3216a42942d485a5054d1e2e9918c57043e074c3c58be325b22f523c5c4511349087e99181d3043e2ffa0e9c78b17e6074c47587a90f162fe457b8d6317e92bde2bd937683a7074c57b865922b52bde0a5940e91d7087c3c58bf68f531ea497d878b19711ea697d878b03a60ab43d484f517862e2ca688be08f534bec3c581d3055a197c0a5848f090e0de45c5867115ed1e2e10f878b0f524fac50c844f1a291ea60e9878b17be3584156821f0f524c645d18be7219230323d4c1d30f162f7c1568659043e4c8c5d1940f0d7a1aec03d8145093a0f2c6fa819309a61ea447587f1232e4c743494d618cbe2f4a5efc78b043e302a57bc6910fde1f149bc92ca8f171e2c0e982ad0cb2197c5e9915b21f22bdc6b084f517be19ac251903320ee4f3c6b18b90a79f32a41f38af497bf2f7c1f394e295ef2bdc5f650f983a6196432f8bd322b61e2c27a82ad21f24f3c335907715da)) (q (ReplayFast.packedGroup 6 0x516425481088ff3015c02a903f057e3e52084c10911c2516433491088a77176c44844298952238218ad15503a504264709459062a042421444a9886e1296228882482131a1c08488511086045440941098d0e12742528109116a127c45c4109893a19a434284a50c9a12a4412890b25ae23dc24c86ab02121afa254c49f022a209a252c657262d10a621488e1094e24bc24e865709510c5624e88e10cae0c5449784a5094e12a698b8868894b0c54214c92f093a195c20ed31710a10c56a2c86690d0a1a1c18a88b512260aac43e94370aee1fe416243158d0e1a14356849d11c2516433484370952127c252841d1182249c1558f2927121fb43a582c5062a0f7ca4e8900862b09c43c4810108521b2c18a83570ed61d5417d441d91c2516421b8669083a1a443f6874b0f1210a443f82ab058a14ec654487f8cd210dc34386910fda1e24214835111611076470849f0d0e1a1424e805900ae01541ef841d1ed621fca4e887a90ff016402a80571ed61a1c45c81ff10fd5276326865709161204355948f8ba637daa3ec12f09a53f4e29e8fd2a33b031c0cc919d00cd24be470892f094e128c48548f3820223caa3dc83d094e2092a2cc8e1020223bc45d867f11e7237425388f2a8a70af417251a9888646a2a16c4a329cd4d6e9ad868ea8533b0402a82231d99509e15692eea8471ec43e292d5281753640ec822d04b1501e2ea82970c79501602c805700aa1a248ad865d05b532ce27f805900ae32ca404c2830609086e2798805100e20243d887bf0d9e086a9f7d2ed047a2ba2976c5cf25d94fb62aa8dd68e3b19cc38e4f8f82f63e3a9f0c12b27c1467e2e4919e98bb024462e4c11891e30427f0c5db1fc14b8e2eb92e29f0717347c150418bb241024a6c48b12993d6e0708f5aa2cb09d48b252a782ea4a9a9f5c21d284d4f860b990a4a7af1c9436e8065000a0812618c295051e02f2588c309052a503a4ddc9bb1862018c58853d38f62148230ac6850c2a1aea9e7c0d523494c0e35d827f0b4a0bc407781528c0b181498153cd860a4e4613d936ca6f31aec13d91a6a66b06a41844cfb99f6334c2268d34a6633c3c0968f7ca6574bac1238308a08b021c822461d816e02e430e531d80f201fc1d4433d8cae1964079413f8a060cf429440c5818a04fa97dc70f0db14b66225844713a54b0e2a98660a543069c950515b8d12157a809d00322b6404a820c50503ca14aa6c1c16d02d2038c9a84d5fa0c6357c6c15011a0220874820526b8ba22fa28d5c33d07d6104a8cfc5f90b81425e84b90849db301fc76c515b8d5e403a8a5c3bd0991425e84986af212d444e853855ca21b132424250f984ee09ec2e04f238a0214ac79190d580a214a20e4c65d039252ca7a5c02d25853b6618c80328eb33d2c76c812f1d9117ce2f9875b0eb1432600487aca14b036c08c5099852e097a7a5c12d026a3d2a826c5a70465303632f865d18193fce826822120552fb60528bec96ff51d424341438286059c0c380f28f531ea45bf8d2e828f051c2414edb8d123b6c3304d559aaa3fcc7f35033a87a50a27edc0ed0cc13dee24d939a9e4714042e291c90a553b6e1578eda97ef2eec5fb8441179907ee47581fa9aab08946aa4edb856200ca6fac10110f1375e14082129aff35fc4e88451199935fe225844313ad1b5633586d49abf129c6af41fba8fa07ea6abc3fb23760f7c6ab493d8d060b7a497c93d125e127c48f4d75a09e08848174d61893a2e924ffc9f5190a324c2208cb093eb51ec223844318f527ce4f989ff095e27d2502cdd7293927f6502849f13f92d2e25384a3169535567f9901a9a5b013c0864d25892a48e2072c0e501ce1982691c5cf247134862c893b099671644340855e995708a4111901a98bb126c94c4c3d85d20b52586cc5f18ba15cc5864c1381c605a2603c35120e12fae5b281ff1b492fa6332838497cf021c0b44bbf84f60a925d2cfdb28bd2e76332941694d3051417846d38b9e0e1624a86aa848b021c14a825a811b009421581d30da60e141e98245011922562f0910c811b009436981d3092a10ac0d384ef17f60f341ea88950996052c62b81690ca602341d193ec912b074c0d383d506122f9c833927322551b4e0e983d31746009444a8ed1280a1b4c5ce8a69174a2ee2534c43b14d12e965d68baf095e4812369c895266a2e9a022c6d3008a11242198ce6973b452c5de4895912a27b40124b89888e114c4f249ed93da2eb4534c453134127b621d843f133923ae475844708622eb2475cbbf08762eaa44acba7004a10ac0e984952472225447584950cae30f2475c42b26a922560128b99112a2684217899c912b11242198bac8da734944f7843d19ad01164f0842f13f500960e980250cce01140d392630da64bac184827718251b4e0228be9004a01140e9939f034e0e1422b86d325d64ff40a2830904ee23bc15346d383a60e1422b8bde870b074c24a86670d56069c1ce83a317f6103c0b4865f07d223ac534404597d6074c0128045055a225424a838517461b4c5ce43858cbe34b40a5838491db30844e5811519351b4e27a94e8808b00943339263004a23b45f580450da62e8c0e984950d261fbc3d893d10656103c32b932a91db2fac2bd8ba48f1719ac3378d768da72fac28481d3004a2fac02286d318ae12545d184f50d26) (q (ReplayFast.packedGroup 6 0x125c19f834f25c51e763ce93d0a9e7176c86144b3896608e4a3344b380660544a264381870212cc240524b80fa01fc9254fdd8bb20d147ee54f18a0a079497154ef8cca2502a76c2eb0cc153ae1c185bea9d3199433185a0a9cb198c333845ea9c711fc26a52bd9a82077c5a34befa57a2fbaa70c1df147153763b28792a9af18ec2d049e5826e2792a3bc6650cce34cc0ef8b4093cb27943318667130203d4a3b8663139e26ac0d392e6a9ab01440f792d980620d1a4f2c66725b227927cccc311f31534e900853a91c30ae447054d1834e13baa66c6d700c95326045825e97ef198c3338bf69f9733dc7e58ccea9771994333920ca96703f45534a0d8c0618f24fec4f30cda41da4f9c9f313fa2832a57c68905b552ae28385c0a93b125c45d453f8cf614faa3ed02f1f020afc830535f89f6177c2b7935ea8f706240c28fbea79b53146f993cd225551661758f3d0b714f369e68306a8a70a0c43e447b8cce4a22192c32508f60e32a27c6090ab150c630491b6a82b1764295540b892e0cfc207539187964e42810c18d05dd3fe624684809fdb3fb4110821d1ff13fb67f6822520414ffe7ca82251f714fe6333944ea78f128ca2f510b8cde127c88553bd891212540a95103a206111c3ce5123a2020f7c89153af8b9e08f417882ed0cba03bc40885c4a33f141c8cf53ad8bae14c29d4c5f925514e2603e827f279d4d6e3538166a66709c41034f39876a3ce297dc0c100d14b0630b861b07961af2958c3bb06c91e5e25190b50f2e5374358524188ae1a726decdb31b7a2db45bd856716e548c69ad862a9b6736cc9188b6b0ade2d9a91bc1df171948c62b4857b16e136ce2bb85830b1236ca6ded2311b7a15cc6da52318ada15fc6e051db8b0a36f27cac03b1f2946e6114806ca33b08847b65185827204bc7be41b1827206c28bec21704260b348a350e3805a041a08cc0df023141ce248928aa0bf05cc097919c9e6b0db41b78f34a0b71244270818f08220fb40914fe388ca054a7e9c52711853ee68ed82849f2f1a2c2d04f95844a01927bfc41b08a93dae01b80669e33063c0934e9780ea01cc74b42319cf639d41188e789d5f05cc8dc81169bff098c1454cc58bb214a2606cc0d05d92b265308a2f03fe2b224b1c4ff0b2214aa497c1cd04fa0842493d2c706ae247e00680130ffd0b662e582d8923b0edc2fb42c18baa096200ac0150581179e1c492c08957179c25586b092270384092490b8502085a480c77f1e2d23ce141862a91c319b491848c380a207c2160c2c1058a05fc08c48c1891e48e245dc5cd247122e62f192d50f621f5c9de48b585e20c240c293ce912346bc43fc7f50d9e4ea2399d185045d070e0e18733045d21f627a87b50f92502c28d486f8bc20c2414193c68b574ccc2d5486980a23b62428c055289a03a4019484388d23e7a41ec53d0a6e41ca290c2651d5d0ffe3d8877f0a420ae41ff483785de194c178807d218617342ed911e904b090411a81d29037061403d80d522f9200603e807904ae21ba3fcc54d06c1037601c80dd018e050497d80668fb73b3c1b394bb00620b3410a46fb87664fe235ac07d04fa02f229dc3ad06260d52252c0dd02e20502214c4cf02ee3e5a20fc181246d10769588638869716ec7dc42d98a0217020d9c5fb0c790426084943a836304bc7ae41098362042416c81b31176419c24e93ad0d7106ce47081b3083a0d2c16c805728a640ac15f905e883b10dc421434b85b206cc15e805505ca3df216cc1b108c2042445d849d0d7908060648068836706cc24e88bb016202d426181b111c21f6c40d88c321661fbc3bf93ff1166199c245853b0d5506ce0d881090d7906c60d881b30d1611820dfc50725d906cea1d88e111e606cc05a80b10992042445d81bf28a6505446141bf80aa06fc9d788c2837f015c02a82d88367107447041b1816a02c4264810911c2015410081b1036606fc1a5841d906e51ec45d434b88724cc20dfc6a1123906ce02a81b3104a114499841b380aa10dc998947b20f106c610080b501621324470805900ae015466281b10cd606cc89c87ed216a0d2c25386b5213640fc7ca90e30ff209c420f8fd301b605fc0968117037e49021a5c1b1198a06cc89c87ef0efe080405a80b109920d2c497883111ee209407e83fd07ba10721a5c10100b2015c02a909b207e3e5479986d510023f4c1da835b01b605fc096876b21de04620d9c4290363238466281b30362129c21c834a836306cc4708201123a22ec497883111ee11140d841b3998a080405a80b109920154252891d117624bc41888f7104a03f476487590162028c02b8825036603f416e8f190df63be2252c8e100b2015425388bb1f2a438c0968836840302d405884c90042005c100891f2862129441e810710a2258c45d8dff125d214648f80b50162132447080551e521fdc6ff87ab125e51f47ca44a591c210e441e42018042005c08680b50162132408488e110a224bc45d8201123a21a4a0a88b5094a1fe2434c4a510010806428892f10d202d405884c911762384051805700aa21f441b8439207e3e540978fe303660c04100905a90fb016402a8f7f20f2106c838486991c210dc33a910890a302d405884c907d2008400b9317020d210e21c8836904f196462b4813a0f641bc29c902a89530de42df410991c2) (ReplayFast.packedGroup 6 0xa8206fd4ff02de01cc0c88e830a6a0ed41b786c901be089c0e28e748323064c089813d032201cca7f80b90bba3734a88803103a207140e68e7506ce089c2ab87fd228e0ec4a5b8e84aa2353fc06f83b12a223a12a8cc6250515544618f80b906bd037e06f807302de02dc37954ff84ea39faa5dc2bd042152de9a58324a8e3035c73d5433a88239fc9f3c26704ea39ec74680d7077e47c29bec211005a04929adc373265b0d9c18b8e80826314cc13e8e7900ea09e473d82811d1a09849be8ebd0f5a1e8c8c58715026217d42fb86250b4e3a2c742854d1d060d741878e1a826302ec05b86ad0d5e3a2426484cd09ca13847398e870262067a95ec17f057e4a5c8c6919b0e46003c10452978012002ca19528384c209e473b8e7f037a0afc8fcc2090e0a4f9a8f4c257044a2bc28dac6f70eae0af49574fdb81d63f6a8b8c12f1c6545862108e329f43386c7424f4586da13847434ebd80ea09b48c6426b84ca09ac73d91f91cf1399e19190ca9cc3087473e82cb1ced39768f6932c9cab015c6e68f9500ca39d401a81c5007a00cc8f68e809c9b05fc723ce7d1c830b2c7374e3d839a07142ed825c9c6704a47374e31a1ae39f2717c3011cf938a61658e7c9c3b05d473f4e1b871e3a02377c5371c121bba70cce790ac245a436b8e15871e4aac7404e11a14e3a0a704c00100164582703c05928824ad430190dc9c07429c74247279cde4d643934dfb9b9a1aaa6f5c16f024d37a62ec91e89aff35fc6f1d47108a611344f34ddd9f9204cc7a24ddba156319a6ecc133026e04e475e4dd592d203f45214147891e051a6e8c12f023527961e493ed0aaa00c41b341438cc60a5c17481428e3f01d4a7f45f189724a0a0a1c71f0be2050c3318667052e37446ea8e2f07a627926eac15f1ba537466e8871f0be2050c353866705220a5ca5b8e091c5e04d472094e509de51cc9054dd18e3e17c40a186630cce0a5ca5b8e2f13cb27946c8c4631c851c7e38f85f10076198c14b82e91bb6030431d8e45044e49ec97d4b77876e1eb22f8c5f10e3f18ec38f45f19baa2ddc1238fa10cca4e342f886a70c9e194414c82910baa37ec31d86331bd217046c88de307720e346e881850312120a6e8c64f0c9a1f948f885591c0536463198deb048e175432785c10c7637a46ec8665271a193414885a71b221f942ac81d51c0536466f586a70c9a19440c281891ba2120c35d8ddd1bce1abc2348d909bf70a5c0a185f116ee3da4331866705d24d447178137025a390c7188dfa9bb7198c1748dda9ba7011c08745f185220a5c2f880c70182381c8da8dd29bbf013c0874b77852e2dda6eac29704a22dde33192968be32ddc31d86330c9e19342ea86231baa14cc2ac83bb0d4e19941af90a70062007c0f78e190be209241d445f19c460974708826f072a387418885a70be1375631d871f0c66199433182911baa07541098e211c4600c41b18e1b0a6a377a6eacb770c761c7c3198291052e37548da82471f420d8c7018e532a2e39b47168e331cb60af418783b51ee214f48b84e038cca198c7148ddf9a1e2ccc2c18d009bab38847118e0f0a6e088c59946ef84e6088c3774b778c761c7c14b85d5073e377c1238e211baa00dc9a686e70db62dda0a1c663052e0ba40a14b2f9652110c59741438cca3b5c70a803b028603846fd802d0c9a194c33382911c0604bc0858e0902be0b5c71e8ddb042203040418e270dce087415f87231c15380e0a180e101c6380c3328ed71c2a00b41488dfb0c9a194c16b8e3d0422389c10e81b91f113906332866726b64f7c0ef896682870a5c33182e91c5e199476b8e150286390c14b866305d218ec38f8e45044e262409681351bf63824718c187230138be33182e91be1050e3328ed70042009c35386530cc6194414c8291052e18ec71780bd02860ba47228e151be2089c09b89669c5f198c33383d11bdd27964f286650cc638bca3b84311b3e077c5b24e2f8cca198c333842d086e4af2714ce290a6e14e472e4e299c5e14d47144b778cc601a411392968e3f1c7c14b866305d22dda6efc6650cce09747d08b1a96ef39041b78e448e3f3984a8c86650c9e198c2ea86330e3e092412895110b8238c470c8e55214e089c72685a716d216045bb471faa3249fc8538ddf1c9a39841ba82910c66546433186670e3e544c733471f806e0304a2087e502de0ec438f827524fe391a730d5190522394ca5d95110c660e3c00c80351bd239b473087e501820ec40b7871f04ea3922a8cc663052e0ba41b98e44aa2f198ca8ac2e11c893e86018801f1f41544e1e98462aa23012ca5d550fa2ee231489bc01106a93f467e89001043a40ba7e8c223044e3f9a6bac97b01fa2a82655ccab1ae93ef67a78fd11f7944360ec87729fdb0f8489b846a9f1704b47c54f09898e443405e4ef19e123bc41108efc9fcb3f947f6550d964e2c7aa85c4db24715426907896eaa0f123491c48c3868e00c446152d9803a4b62924c07f00fa4922a82c3df08620ff2a81c5d7092e0cfc98e550180f201f490a510d815e02ac03f807b221953fe13691729de3088c1148ef0a9fb1a0434e525f8b9e497aa7dc6590cba15622e1d2610b853f961118229044e3f92a7cc07d24cf01ec93351ff8fd647fc7c2544f8d0a141ca2752358bae48d2a7bc5d70a5153d62ea9238869f)))) (q (q (ReplayFast.packedGroup 6 0xafc8ba853326d107368538e85000e39dc11181cd1d12003c05c81d123ae4afc74041d180ee001c73b86db26de39fa007c0071cee088c04c81cd1d120ebc742800f06e6386a007c6ef1d1a02640e68e8907663a0c00786d7075e3a14034803d1c3507360038e7702de063c0c48e6f039a39fa007d1690e1a02740038e7703a214cc2b08205040e39e400782d1063339bc17ac2bf1cfd0b460b780b90316063c7388e89075e3a1418f85bb24de0e320e8c099000e39dc0b78e7f023e3a240c781891cde07367598e72823f0ebc4508e8481bf09a4a8c40b181923e52030c06b06e60dbc74084c51d0500460c381851cde45ac7384007800e02dc3fe8e7c800f00447468e6f00ba001c03040119cde02dc00882110fb64fb415e8e83025e39cc0c28189268e3a2473f80b1083d004600880071cdd02c6380870923221dbc06f81b7039a02c206fc21327da14cc2a48e831d160ecc1b789e480c339cc73f81891d12061473880b7002208443ed82bd1d1a45aca8d8706802339cc0c281cf039a0bd2003c011018e04bc0308e8d0fb6071473a803b00ca1b7c39e8e7f000e487418c4061825e1bbc030803b01be39d2030c12f0022154c063816f00c20194004916280c30174008816f018e53fc8b640118022018473780b700ba3a3473e84b105963c82030c0b700c20af4008805d025e018c7468e73096206140c481c526f64d1c74493ed0a663a0c20f842107661c243b7835a80c302dc10881c5002201742588e8c802302dc3d08e8b00224dec10b8e75044a398473d8e6f03a2477a008c7a11d1605bc05b85330a9215342a58e8d1d060ed40088e6f0316061c73f8e711ce609d403980c7253e471c740919100c2084449781b701633dcc73c4061816202ac6e6820f1cc20b4408f8e5d1ce900463d08e8b0a923a342a68e83076a23140088e8903120182462c7a11d16029405b8211038a39d41128e7b1cfa0744152859305c1074673e82251cf60c04030c1d11ce5004674184211d1a14cc0b782bd02361c243b789e506ba0184006801129fe45ca3d0c16f014a02dc6e687a1044e08a47448e751cfa39ec790937b05960b1c15e82cd1cde39fc0038e73030a0c049ba8e71268e0a94123916b233e1c04383870f0eae3e140a093e91d0a11948458e8c8fb702dc10985491d164fb47418211057a14cc0b7836f0f423a241d98e291cde10844f290f102351e860c781891cde001c739435986b23a02258ce75044e089418cce8b118a39ea02ec05d00bf3a1c9ac8139030e39ca02ec05f00ba39ca02fc0b7025e39bc73e805f0ffa39da02fc0b90dde017c745812f1cde39f434d80c702de39fc13a818b1ce201cc04f87a10dee1e8c0c78e890d5e1f6c48e85a31d1239c40b780b908c2117c2668e01096211a4742838d06320fac4194dd1a57e0d7c230845f06421fce24884128fb714cc29e83651d050176377805f1d1602dc0c38185031239bc7388e891cfe017473e8e770fb61fcc06491411cf51fce13a86af00e605bc05c86f90fe61d6c21085f51d0614cc1b2405f9cfa1bbc05b805f1cee017473787fd85964df2377c3b50762380c741405f8a6e088c139816f00be39bc0c38e73018e1bbc1b783731d06044e93f8e8080bf09cc0978e7303123a2473f82bf040e1c943aa916480bb04bc7398e7f03123a24357811326b217743fe805f0d7e017459d49e588420d6a3fece7f04ea062474486af076e0614738807302de02dc04f86f90eaa1d6c3ed85f50a66085c9c082bd1f1e39e23edc0b9014a188c90c4553857a24bc73c826f00ea02dc10881c51cea085c00387fd1d160ed42a68e8283a3001c74580b9014a02dc6e68553057a3c8410882171cea07440e7854b044a198473d863b054242f41ed4553800e3a2c0638e7f0172373406f8e75044a39ec73e88c51d1a154c741854d0fb5231605c80a5016e18c42a492730c364e0492c455382de09d41da855308423a240c68e71268e01cc8b94553918a45ec03a8325801a39e41ae85332701037e0038e8b018e02dc0e293f326f63a0c29985491d1a0ed494f93451d01001e0638e7f02de02dc06f8e8d2a460c941138e751e420754a8882bd0a663a0c1b794b71d120634738934723b24dfc38490ef1d021dbc36e8067000e0d5c1d69348864b548c06f8e8d018e39fc0b780b9016e37344f282bd229e39d401d890b042224bc03285330aa615540db8e790dae1b6c8a38e8304da3af48d192b907663a1474483250b4608ca4f2c0df1d1a031c0b795251cea00ec8f380651ce21b5c0c686ff1d12374421089e51d05549606f8e8d018e39fca888e8306de52dc0368e890dae063437f91d91ce1548e0638e7f02de02dc73d822927fe0af48c195218eae4aba9ffce7f04ce031c864cf2127fe39d206fc0c71cfe05bc05b94ff01be39c40c68e890d5e432473d8625045248443fd82bd0e763c8436d951d9f2a39d2864c0c701be39c40c68e89076e53fc73f816f016e02c40558dcd2a3a089c73a8e7d038a3c84a5b81d5057a0b341638e830aa219840788e5d1d02475c9bf90c90dad547674483b72a3a0af48a78e750ffa547e49780751cf1547673f8e89018e05bc8c1951b8eae4592908c0c70452484417e5511816e15549bd54b7818e05bc05280b706de10841d9876904ea099c1368e8d1cf639e43198191848e) (ReplayFast.packedGroup 6 0x1c243b79179041239dc0c08421013e39c407787a1005a466c75e800d1cf20d7413e853309ce086474682d70d0e1abc49043259c063a0c06c85571cde0bd420f87090ede45e41048e77030210843d0833d23363af4192433d813e39c40788dcd019239ec13c917d0a6603ca17ac2091cee374473d80c9057a155c73781811c063a0c210802d042a04c410842098aae39bc17a833d1cf6380c74182091d1a14f42a785571cde060421087a101b203cc94b919a8a9f380c74185571cde036413b8e791cfe0afc382841e84130cf473d85571cde06047018e8308421e8406c827b118a0824273c09f1ce200bc273454b8a7a08840a0433d8192155c73781811c063a0c210809f1ce21e840178221028214f4746833d09cf01d403b8e791d0a0f142dd815107190cf62ab8e6f0f4206047018e8308420364104c2f523350506963891f06b9027e73f82091cf6027c73b85571cde0afc0a0420984123a340108027000e09ec19e80d701790cf610483bf1d1905060a080c9013e39dc2fb85571cde00840138007075602f406a87d31ce5050606482091d1a027c73b85571cde05e47018e8301b200bc00380bb04fe39fc73c87130a9e05041d983ad08ca3a24742838d0c22132a104c09f1cee155c737833d1cf60324104433d867a02ec7018e83013e39dc29e85571cde05e406c800704ee39e473f81bd25060afc2a5841b1ee23a2474387210e1e20640a0433d9c063a0c04f8e770a7a155c73780d90042009c003833d017e02f41de83b91d1247fc742433d8aae39bc04f8e7704130bd47018e83076a155c73781790f4201cc37c876f0dee457404f8e770a7a03648b98013a2ea0824009806306ad03ce7018e830aae39bc06c8021004e001c05f80bd077a0ee47448f931d09027e016809f01e603242738e7a81e704f404f80f30a9e39fa17fc3bd09c2130a079ce031d06155c7378021004e00b400383ab076a0ecc7468e8905024f3c8f28219017a0ac407983f109622fb204fc557027a0cf4016809f1d160bfc0648e7b224a09e48ef82b105ae0c040638e7285ff14cc73f809f1d161524746854505fe380c74183b50bef155c737807302f21e84952454f8aae39bc039817901b21e848e3870f24d10bfe7018e831d1a0ed42ab8e6f02f201cc3d080d9005e00b400382bd1ba239ec0648211125e471c37b80bb1cf21c3c3d1814108ca4d2c1c68e850b4e3e142fb928f1d11027e73f813d1c063a0c2ab8e6f0042009c00385651c160a04462809f075602f406a87fb01ae39cc36b8e7b0dfe476409782bd27fd027e2ab8e03027a15947058281118a153c737817900e63a0c3d080d9005e006c0108027005a001c6e686f7013e1d5c8778b77083e3a241e582ff0d5a132c1f88edb0421382e19e94fb0ab2196c079455181de03c42a84e098aae39bc013800701ae39fc8f882bf1ced380e1dd92569c0301a400282029bc3088c70491748e0b1c147524dd184f22dde01694ba924f466c15e82148e271c4c39a81bd1ee5247601e932c918b00840138007017e46922abc0e901d60bba2a8c5510aae19823fdc0d501ae39cc73d812f06de46e23d0c7a129fe3a323d0c02704c200843d0802f003600b46e694210ff6084c3fec54f25851fee01780270042006ca1087db81e20bba3d0c0211cee09ae1398e8d000e0efc13545ef800e048a2a9c1231cdd152e13984210a7a47e2258c6ad1ce605cc15e80bf014239ec1408007025e39fc9f3921105fa3a2c3a985490db64deca8e406184ee0182100c22104010b467188e72859f09ec8d24287818e04e403341d1a40e39f20cece79036e047e137904c82374e0473b405fa2ba3a9202ec2a1002342ec1ed400f8766003c7414007800e39fa007c3b7075e3a3408d8e84800f003c74580071cee05bc05c80a504e20044737818b031e061c7388e891ce601cc063805d00be39ec31d811f0e2a067c26683da823f05bc9b987ad1d0a0edc1d98e8d1d06046e18f8de080bf01740088e6f030e39cc063818b1ce201cc0c78e89001e3a2c0038e7702de02e4052822100be067c26683db000e39dc138816f0c4618bc3fd8e8d16ee1cda02fc05d002239bc0c38e73018e062c7388073031e3a240038e7704e205bc38a871b0f5a4f5c1d98533023e3a0a02ec0111cde061c73980c7031639c4039818f1d12001c73b8271001e3a2c0b780b9014a017402f8e8d1cfa18bc1ed869b099a374474183b3013e1c6c0ce4011801e3a2c05c80a50022017402f812f1d1a486c7394011800e39dc15f8271001e3a2c0b780b9014a02dc6e681d12382004408d8e711ce6063406387d31d124a0473d84191cea3ddc31d82871d0d07460038e77057e09c40078e8b02de02e405b870721de1d5c8ae81d1043a088473a8e7b1cfa3ddc31d90d7048e39cc73c82fd018e01d40de8ea50d5a17bc29990d31d1907460038e77057e003c745816f016e253c7059159019239d473c8e7b00c3091c7bb400f800e39dc111800f018e39cc0c381851cde39c473f82bf03a200447c4870721de00148ae86dd00c214cc99941d1801e031c73980c91cf602e4052805d00be3a3427681cd8c660f6a007c00f000e39dc111816f039a3a0c29c836f124e09c473f41cd800e39dc111800f02de37348538e8500ee073402e8e8d1cfe074473793a5005e0b3c73e41d184e2)) (q (ReplayFast.packedGroup 6 0xdac74085271cea06e410291690dae3e540978552863300340078e8900264744737406d9d16050402e8e7b077e18bc73e8121033e39dc11082651ce6032409c83191f7201b2192c14100ba39ec74583bf0c5e39f4090819f1cee0884739832523263a1c09c8988864b0c642cf869b1d0d067e0538549042e187c16584b11cdd05061df8e8b000e0c9402e8e7b04ca3a2c1968e7d024239cc064862f077e0034003819f1d0e1a6c1ed859f09c214cc2a38e891d06003c0bb81410842154a0cfce8b00ba39ec19681211ce6032431783bf02720c6403686dd0e3603241df83db099a39fc0ba819e865b0efc003832c867b088473b4121877e001c06a8121065b0884192ce77050215249ed412186b23a1c06a80c90c5e0efc196833d1cf21b5c8d181211cee0a04192435981aa18bc1df9218867b0efc006800708560c64036812326b10c661b8836d1d023a0c2a38360824300348b49159057a048418c432d81aa18bc1df80071b9a01f413f93890dea01640808e6f1d06216c7439359083601b4900853b1d0a3aac299838f06b10c9600380570a921ad49bd861b1cf239d42d1930c80bb3a2c31783bf1b9a035c13d805c85fb035ca3f42cf89260f6a104c2bd03e7475473f4131826239bca2080c91cf6001c07987e51d060dbc0638e73017e07cc93e8e890842274a0f9c0c91cf6031c7178e728263031c73980c91cf6001c9ac8e2f230103ce0648e7b04f609e413b8e8d1cee39e429b82230ac21ca43b780f31d06027c08ec313061e3e82079c0f3022700342f740f3818e39cc0648e7b000e39bc73e830101e646049ac40f3819239ec13c8e771cfe0afc111827b1d1a14dc13b8e790ac245a436b872521de025408b800300d60dcc08940d9800e02fca2080c91cf60b3c74687e5017a3a0c1dc809f06263a1204fc36f260d026600380570dbe1cf4a2080bd23e20a0473d8e8d019208a406f405b81ae0b3a009ce73025e004c02d8e7b0c6639fc02c8e83075a3a1404c809d00ae39dc05980a31b9a0afc9408e750542094c8944013a882001c009827b23c9016e02b805a802739cc73d805f025e026404d83ab000e02f40098e77013e0af425880d9099a13849678eaf033e3a1c30f80030e3215542a486db1d063cd414340d98756001c264409f80be04bc04c809d2191017e140805b802639da006c0071b9a009c010802f0aae39bc7018e83013e39c407780f1001a0eac1da83b3075a3a347448e8508fe0e342db86610d6e43344648e73054e0a0413d8e771cf6004e3e98e7e801b027c73885571cde1e8406c8021004e001c0068e890026016c02f8e8d09ce0f2c05e80d5241639cc73d812f0fd1017e0068e8900b6027c738802105fa380c74181311cee14f40068e8900b603cc00985571cde1e840108027044205040b992b51ce5016e00981311cee380c74185571cde1e8402f805b1d1a14f495e8e7e80bf02ec00981311cee380c74185571cde036404a80c91cf6382413d8277023a3a3473c87070a7a017a02dc013026239dc2ab8e6f0f42036413f8e7f1cf205fc15f9202802704c473b800d1d12380c74185571cde001c20d8e87002603240798e7b01761384704827b04ee130c7468e790a7a3a94a15833c8027155c737801302fe39fa009ce7f1c063a0c2ab8e6f026239dc3d080d9057e07cc74684e7231a471c8b986db0e46004c1a883531c0204c473b80d903f2016c36240138aae39bc3d080d922e64634391918b026239dc70180131d0507ce0f981311cee0034744809f1ce2380c74187a1004214f4104917504420bf69058e7a8413380c74181311cee14f42ee800d1d12027c738802f0042009c003807500ee11cc73c8e85078611fc1c680bd17da16f419641f3826239dc0068e89013e39c47018e83005e001c05d81f300ea01dc73c8e8504fe11fc1c68e8d099616f429e832d08e507ce0f98e7b026239dc3d0918d0e460824746827f1cf208848ac42099c063a0c3d0853d0442081a0f9c1311cee380c74187a104f609dc7468e790a7a01d40f98ea4826300347448e031d06155c73787a1000e082405d827d04f20a0473c8e7f1cf63a3403a817f01921be43bd833d05fa39cc098841b0986138c7434131864a155c737820904f239ec0648e7f02fe04c217ec209001a3a2413e8e7905023a3403a87a104f239ec06485571cde39fc0bf86f90ef60cf43d687150dee1d5c8c691790176036400382fd0fb90c960068e89041209f473c82811d1a01d43d082791cf603242ab8e6f1cfe05fc37c877b067a1eb438a86f70eae02ec06c802d000e0c94739892705fb05fc26184cb099a1ab40cf811505f90cf604f8e711c063a0c232847f06fe3a12192c20904fa39e403a87a104f239ec06485571cde39fc0bf86f90ef60a0474680bb001a3a2404f8e711c063a0c192841b1d0e138c17a84d51d0a11941bf4325841209e473d80c90aae39bc73f817f04fa39e403a87a101b200b449342f58786538a104c00d1d1203cc04f8e711c063a0c2ab8e6f0f4203640108027005a001c95a83bd1ce605cc097820908363a1c27084c308fe3a1403b86f28413380c74185571cde1e8406c91770ed201dc1b58fa081e700840138007017e1c0a006c2091cee00b473f82f5001a032473d827901e614cc109400d9cfe0c947018e8301b2155c73782f5083e) (q (ReplayFast.packedGroup 6 0x8a402b80c9001a071403688691d024aac36f873d01bd01b60e2802b0452018413e8e7905023a3405d80ad00ae003474285a701324aac740805100660c5c18e8e830b8e0dbc59a400f801e46cc741400f801e4d24030827d1cf20a0474685a7001e00ac0648283023a01b4118411d844a39d4036c1c52689003e740836b023a018413e802b0506003c76291e91ce9003e740836b007a047403082811d1a0ed413e8e7900ea39fc130802b001e39cc09882251cea39f4036869b09da1182098c0c91c9a47aa08ec06105023a341da827d1cf201d473f8261005603242998545041a04c4742838f1d0200f4187836b023a4ada098ce8d1cf201d414183790b4e0c4c2e3811d166a0dac740934504ae2bfa08ec533076a03240068007044a39d49a28e8106d60d5c8c58123231a05fc737406180ae00ac06480071b9a45fc7428077023a3a0c03083ad062608a41128e8b00ba39d473e8e8d26f63c8416582c7059a09a429985451cfe39bc330817f231a462c1ab87eb06da0dac7448e871d023d1434d9456823b015c00383bb0239018602b800700c23a241de811da88202f2030c02b00c20dbc02e8e8d033e09a418983ad00ee03240068007231a462c08e87eb067a0d7208ec269019201dc37c877b258a1cdc134828b0bbe0df2030c3ad00ee015c01580c900c201747468269033e1b248f5853300764dec73a40618056001ca2080bd077e3a3429a8269033e43f201ac73d051900ae73d8007006a3a2c01583bb023a018473b411d84f215349ed4061806a3a2c31d802b07760174746800700b247d473c826f059e06f46fd8393073a3a1474083b10b4e0c441be87790e6a08ca015c02b006a3a2c6e68e8300c2017431d8e8d059e047417e83b504ee39e46fd8393073a3a1474085a706d60df48fb835682530af46f58e6e823f0af415f8e3281b309dc0c840619d0600d474580bb00c2477c01580d91cee38bc73980c7075602ec05a80af001a001c8f283b904d63a24742817700ee46348c587eb0aa5036606c82970d5200ac1d580bb0252047c1684129925e453c12e411f818e050494f839b1d01036601a80bb23a63a2a034c7a30be9018601a80bb1d163734030884b006a02ec7458dfb0c6e092c1298e791cea087473b8e7d21ae39cc73f800f1c7a4492030ce83006a00ac1d580bb016a02bc745800700ba18ec8f283b91d1a0a847448e8500c200f401d8e811cea149c12992390b41018631d80d91cee01a473a80611cf2169c3e84069a7ee108c03440d9862603641ae87670ed646443aa811f224a24bc0ce411f833e53fc10440d9801a001c0944069a7ee06e439081e32322144c2d0811f2472092c73c402b80d239dc29980351d1600ac06c8e8d0a7a3a0c450863b098a0eec14f82cf253103ce8b88e7281b318c45df402b806a3a2c31d80691cee14cc01a8e8b005649cc1508e8d017614f474183610b36228416785d7075100ae01a80691cee0a3c299800700ba3a3429e8e8307761f94015836680d314cc01a8e8b04f207549c0863b054209742ec859a806b0034003944101b214cc10280f31cee00d40ea81d11cea00ec1dd8e830a6a0dbc7468069078a0f2c36b8e851d121d9429d81299cfa1084720916081e70364a2080070a6e14e47468e8304f648ba06cc0d900ae39dc111888701b2015c73b822300aa04c47378565001a001c73f940504e204840bf894f22e239f4739830123010366a20800d000e373406c8223044e39dc73a8e7d23e209e48a781c5059a0b2c1d582c70262397474083bb1d064a7c0a081ab1ce503661698e8d288215940038325025239dc2ae827301b247d405e8e7901e601d42b08e7f0e4607cc0898e6f02fe0afc3778de083e70dcc74092930dde4dbc744412985a63a34a20800d000e47c41968e8307720ef4a198e851d1207cc8a78e7506b604a409841f38626027c3b58755057a067c0f9432d84f2510400387e4864b5104003832d1cee00d413c81d51cea07441ad832483a30034063813103a239ca1bfd14704250d6e1b7803b0756003400392b900d23a1436b83c30eca3a241ad89e5067b391c8b0432d85a63a34a20800704e603648fa80bd1cf203cc2b091690dae0cb474183b506310cb69ad891d00d103661399441000e02ec1d580d906320c963f28e8286330dbc36140d9801a001c09880d90eda4574927812885a75104003805a840b088c1138e7703aa39d20cfc1831cfd00d600380d723e1003e73e800f1cf609e413680750282387406382bd00ae001c1658e6f006a45ec38f934700f6482c3f292d0806b035c00383ab288247c2007c26d045a01d40a08e1d018e0af402b800d0506067c11482251d1639d48da81c50756081401a8067001e3a0402882d2806b0eac02b800d006a00f474082d39db21fe474283ad1d05081636b874f255d003e1b5800f1d063a242a6924c833f39ec73f92670282387415e80c9001a0ab495787530eae1b6c8c18e5505a639ba0a0c12f1c8d0486737817f0e4d01b61da8e8704d203241b6806d1cf201d40908e7704423ce2090ce8706da3b1473f82cb1cde4d6420d817f2a1d01b613480c900da4e0419e411b8a0214ba036c36d1e72046a02ec14100ba39ec74583bf0c5e39f4090819f1cee08841328e730192003400383250a66151c741806d1d0e1a6c2d083190d86) (ReplayFast.packedGroup 6 0x16046c6470f862e0c84209417999b633d42538cea823b11fc08e40c38186066a08cc17902310a8e32a865d05451c1e84886928e0b125c8704315891e0c52381c5d508f51be6a7981d28def197c32b86bd08fa0bba175c5db05d62824a1046018c0246da379d1b11e511bbe34091872812520c36fc2811e411b2624692dc89af135c97a41d7841e075a10dc5e3043645ba208c457082103b622b812301c203b474d46c3824e1ad67ac93fc8d674824177462d8bb611ea312d35d0d1d184e27f92e28bef17645f445f5892a53422f7c6a3127a1a722e2c8f3061516f6279853e8b6f10fc5be45618c760c2a2abc591289115562aa8dc10bd637122aac5e10bc636fa2a9cdc31b96177c6e441cd877e07322a7c5e117b24f422a5c5c50b7e09fc30f45458d66189a29ec53d08762e2229ec53d087e112c665453d93a210c44e94521940a527c66689e7087a347a273c497081d046e578811b0cc6498c520440d8cb20d5e49782ec8237046c5dc84e70e8e1e1439f87890e8a1f043da84b7170603d41ab8bb722a62ecc2068bb5083f15cca63440d8bae258a1abceb51766077c7828f490c8a2ed44ce868106ae1a745de842b07fa2eac9208bb1175a129c88a411b89ce1d143da86630aca046c20f81df27462edc1b38a4086af1824895411b8aca2ee427387470f0a1d143e084b717062ed42cd94c7176e172c08d832b0cc603d4355840d175629042008d2506ae2ec2273c4b717060aac07a82bb03be2ecc9918a408963165425844b7972e026e16e82ad01364ff2258c5d10a5511d67da812f1ecd108e0ec9056883f16445d943678b9a430a18ec31d0d790d6e2e5811a86af0d5ca5f8bab06af1104227899e86ab15f42bd8d1c867b05cc0cd432d8c5a1aaa06ec13501b9093628080130bae046c7c18049049a003a192c54912150c8e34284b90c261ae218ec307060a4e4435d4319809e49541a342fd86460d7a17ac5e129b10b562fd91b685a70ecc267841706aa537422a42d18d0a1af2167c3af26a50b360718152857f038c0c2815285470c8c1b1428d9676160c684428b89461e92139cd5f1b6109ae13585670ae22cc2135cb330afa2d9a12bc4b7028d08ce2e6945c84631934870420d841a089410e8fb2841b3e941108fa2841345242604207a61e14b2102c5cf047a0972101d3bd0d5508063d8874127aa146a0f9c49725b9078e0f19043043a405a0f1c223044e3fba0e8c5fb0d7506f69fe92eb01d24e0416d41b98bf206fa0d5c5ff24b5067e32083fc833b176c12f4191929652ba0bfc02f003e041a0a0c0fd154904c603f83c326d504a624f8d768243356c2538d7c823f36046ae8d94823b0634a614117a66204cc09b8ec28227195c32f82d681e73e6c0968f3a81bf0a5c182409b8d0602667ac82d6812746146ee406d8bb214ba032c3e727090186497911280bf0cac1bc8c5c80774c5c01d8c1080bb13d4654403ba04251d2015c5cf047a1712009c38924f1003e0688092801b197432a82d4801709ec31982a28013185c30f83c50b89001e6f78f0e800b0e0c001c5cd2551000600080051cf6099c73f40018006035400080071d0a00247084007822639bc1d883af000d00260898e6f00060ed41d980d5000f3a340098e88800b035c0014001800651c40048001044a088402f8e75038a39da000c1131cde39fc00080071cee0afc00240078012001c01d8e75038a000c0538210800f00240898e6f1cfe05fc00180bf00020034003802b22d900060048e7f022639bc00180a700ea00040058e79001e39d40e3805f00ba1b5c8b480611e4239da030c2bf0405017e00180a70442084473b405d800602fc006800700ca00ae06a80f2801f00240898e6f1cfe08940078e77057e21ca007d51f001339fc0019471001e002415e81131cde05fc00180d51ce604bc08b95210e0d003e15e8005800602fc06a80d71ce64a9c73d400380063a0c02f805d1d0a01dc00780051cfd003e0018e830a664ac2002c0050056003c73b8265044203240068007023e45d202fce7f0776001c0c181751d1239cc92690dd09ca01b202ec0031c210016015800f1cee09940648221022600140908e7e800b044c73783ab00063a0c02c802b000e1bbc74680051d120ebc742917f1142017c30192191ce500163778e8d022639bc0018e830026381c9b44003801a001c002809b0005001604c800500c239fa002c00f1cee0014015822104ca081c394875b0132032418c805d1d1a1b0c1b68e87001a001c70e8e73024639bc0c08e89077a43747bc86230d5a17d204cc00d000e000e0918002800b14f429c805d1d19000e015800f1cee099411080c91cde001429980991d1a01741b7831921fa0ecc7428e890026037c73f8221057e4ccc392916921de1b5c48d80030401037e272841b21ca0bd4743847502d6485a04cc0050056003c73b8e6f04ca088406480071e720ed42a5836d08423a1c74484e1077a436c036d14909910016737802b001e39dc1328221019201b4746853d076a152c23987ff22ea1eb40028115299901b6737802b001e39dc1328221000e017429c836f08e6148487e88031d0a3a240098e1911ce4e22030c17f0251003e030827d1cf20a04746802b0192003c74582290c4a01b473a872f1bfe169c39d8e850db63852036c02b00c20a04746800f1d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a202dc01100b538c60088f98896700442594e2f80223b6a714c011261d38760088f089c3700449c44e198022519a606c011181930c60088c309c2b00449e7481b8022206a302c0110c0922d600888b49c230044a1742a780220a9a705c011232d382600894209c0f0044a264e03802248d2700c01126d9033600880cc9bff004495a4dfb8022482a6fac01123c937ae0089118817b004405e4033802200ca659c01121510bce2fd92ed047a197432a927505e6047435c4b338d0e44f476893210d751ef63de853e95d31f143de48ef87a616a2414c495105223a401245a998ea29bc47785a911ef198c37c48ef98fa16a45378663092a23722d4c5a914dd1bce24f86f28b53126c5378c770b5231f46f78c8507be19bc641857b0d1a31ec4588b968b5316a453748e3896a4c9a2d4c01118fa2374329864d28d62fcc2d448dda1c20d9c04648dba14e158a45dc5cd07121234a0e416b802202449738c5d103605aa458c09120d521ee0ef856d22bd21e632681d090e3024462e816b06f24d5a42ac49b117521262ed809104b9207e36794530c512076641857b190916ce218868c8aab160c2b48b328a1f17242fd85bf0caa0742016c02d29810ce611e8ae90055083689a8c108407052c17841b3a25616cc17841178cc20426008850e82030d0420740b58c1206fa059c48d2459028e2aa8854812717240d940598d7a193432b8fbf02a2053c2448481291e080a02bc0111e5e4c5c11c83f080ab166c83340238672139a010c0e10245005e7ed8122802351cc40e81090042005c08b8107034e08347a18011103e0162008c109103a005c01088ef00b2045c0838d2500ae024c31a810105ba008c33180b50166028c02a8cb310f250ec45888e30022077c6f58115054208847a9420d903a042400b802100b2045c08381a7012604040118fbb286a21e208bc10111ba024c02c8101103a23bc16e820d022e21e447b88b0903f040440e88ef05ba5032106d41b0202008c02a820d10f1015e049881d11de016416e81090042005c34e8681103e043443d8057286e03f46fd481f91de024c34e86570212008400b81111d36041c1ce8d2480af024c40e88ef00b20b74084802300ae0154010801707ea10cc0868759022e069c7f2941910e23b22049c0590202207447782dd0212015c02a8021002e115c34d881f11b637d4a1d88b1021a03f408a942880b30164a39809302110166080810911de115c02c40238202008c24d88489173159c45c405980b2207a6fcc30f0669045e40e8055022e0c043ac48ef91de51cc6fc81090922199c7db881d0166028c0d386ab0612176c9d54df99bf2112c40e845f1f6e37fc0d381089bff01540108017021a1d626f0c43722153736807821d207d23de08a8dcc8047005c01188f703d1365647481d29b03173c2e048f7802e008c956944691670a0c9184093903a005c02a81170042378404940599bf2040446e881d0146016402a8021002e04340848d81022e03f40d392171b2921ee43d88f71bd622ca6fdc05728363be26f5c81d00ae01540108017022a3db4a0d8f431bc3069c0834ddf8cca4c126eec48b267537467ff8f06841b04dc099821d1d7d04e609c820c9b9b015c02a919d1ee9372e10e8f649b93176423d4dc5886e1bca6cbc0910339025604a80669b2b3b0c78684211e2136362058d2c9b03015476994729aef1a043504d5b8bbe189a5f3c1a517cd347e2e79315265d33ae1f490b0999b510418e4ccb999633346da85851a1d33362bc856d1a0d332e59c8b6d0ad62dca2afc65d0cb2197c2af94b529f532a69c08f1a8a3b13cc2c2851c838b14140e2852a97db077c2c19000978f2ae455684af15a12efe03d8fd69713199c6f78e6497072e0c5ed8e8f1a0a16345b54b83970634648ed8b7a970738fc747857f16712df62eb948296ef1c043af833696cf124420a4b2da152104a57fc66107e30fc41f780329413110c5a24a05880e439a2a0cea31bbe14ba28ec7b50f82147410e854093cf4baca1c86ba833f1dfc0cf49e58cda4d7a4e9c04903dd253e141910c927b08f490a492780fa3cb2490c0a501720f6a48fcbc71b412476251849f19d1246ea499326921748ac96d946091e7474416d483da10220f48174141828225fa473d0f10231231606b83da8aab40cc67e843913c1154e2aa8552910f1d1c8fb853a90b708f416c4855a06627ec673844f1ad1212e32c865d0ab5000e1c480029033502c32d92e29007167c75a47ff8afa532a3fdd0f922851fae222844112dd1f96221912e8fbb182495447d38cda15dc34747d1951e15dc51347ada18e2aa23d2c02f003e043a3d1c7a30b06163463e47a39faa2c7a3d0c0510a4e48323b6c0c127291da6a5989808ecf3b740968f4e8eb7357c6cb4757a882447a061c17101851be61b386f8837b0ac40de40dd82e203723aac67522a10236289808c804b144c012417b816e52b2062c17b01891d3e11093708e8f0eb4a2a441189221042151c64f0545073606b81cc8463124c118474584925142005c0d700151cee24b90f4870312241c0473781823daa160c29705811cd601b92fa86970f141a546fb882e1bea397c5d521311ca624592e4857f055415f47278b9649da392c5c927511c860388e9683db071c0f6471f8cea2152022c53d00891c5625f8b2c8e27) (ReplayFast.packedGroup 6 0x1554389850f1661064645d87a30c021a2c6bf85d307a60f3c1eb828d165e118c73781eb141a02dc15693fd029e40845df8309032218cc392838f0a2d2836a2085651bd6283405e4e6f91761e8c1eb83cf28821594a038603017a4bd40c293fc9cd716042c18af09c17029405484c683230ab40e981909b2b0294a584d7f9ac622ea689c2ad03234ff497592090321342e33383e90cc1320e3338cb31c5d2fee2fc850725da28fa5f6d34310091326264818d090d0266156809893a709644e9825a96872d0c5f6858319be10c46674bed965610c45944bab87a202f2146c28d0b1a16045b74517a12e145c8094b2f8d162d0c7e58583165d2d0e2c68581088e2d0a534c66b0946442248bcc990b0231da3c5c9170f15253e89e83cb236d22ee3458b828d671acc16d409981320bba459c2ad27fa3d6416d4643841e456a1ffc3cb1c610d5625384370da905ae5c1835502d60ffc5dc8643148220740e9464380aa05ac5fd83550c860ffc4598a410932199c91648b394821fdc3d587ef103a2ec46bf8bab117622cc48a48bb8cd626745d592d7175d22ce19588ba86ab0d54549816b0c8601545fd87f506aa22cc2ed881f152122ce321835500aa05ac5fd87f50d9e22cc547823d0b9e06fc92f85dd0c1618349308e6b070e0a0c17682eb05e122ce3fa86cf0fde1ec42f18f49129e39aa1aac16b0c8619ac45983550932199c35585cf11cb344c27a9077166d0d561aa90331166126433386ab0b9e29a21aac3ff11ca0d5453485a105ca2ef6230907a94d322cc24c866707fe05ac32181a70d5621bc2d08b3505ca2fb4129918e91cb22cc24c866702d601542cb89031a16185c1729080916701540b58bfb0fde190c1ff88b319aa365466a87c50f6224541958c5d0bb602441bc88e51a1a0d5468993a32596076498848e5a0ae3ae40ec82051a2522ce0b583ff103a37bc1ff816b103a1684231887f85ca41ea1aad25f06a9207633588b3234d190e5c1864286ab173c11e81bf048a0d52321c16b07fe01545fd8d050fda42d43fa86cf151a2ecc3218d030bc218a414191a719ee1d5466f464391ca173c11e824510fe340428ac1bf06ab182c3068a69017905ae02a8d0906aa346c61a8bfb0fde1ec43388a970a2a34447058bbd0c8643049b293a301ea13c41958d1725da183424d816a8a2b13cc7828b3a87ff29bc63e881d07fe39746418b9726ee14546404e618fea1b3c94345158b9e11ea1ffcc7d1cba30541ff881d0a2936562188ce48a2b052c8d787ef0f8a2e5c10682f106f208b411e92cb19010ffe40e8671235e1fbc3cc8c8318f231d41f082ab07fe1f8c5cb832b0a2a36543214e5d80aa321a723c19325e938fe78c8f7c9c17077c59d4cdd82f2128c2578cdc9237024424d8168903f178440f48bb923622ec32d83bf0465365607a8871893621c21aac0551a120d5468d4bfb8d1e46bc3388c349667182c30680bc95ef182c9f883c12551236e46d92a893ff0ab481049fd8d0e44f48db945925d51c16381866709323652379c4370de5143e2bb8d0080ab015428786670e0a29024f3d2c10d751f0e3d787c329b123ce3428ccc913b173494647eb8c1222741af944e8c0b061c09345a9828a30c2101c1a50342135449382028a1f015424c866729e623745d944b58d0e279a0d8c1b11f5a04cc7a041bd8976186c35f41b389761af2067c6bd287e1aea02ac5a9037a44ac02a94c50cfe07440678a41288237cc33f8be11bfe4bd2067d4411c16068497a8bfa80ab01540678a8480ab16a40de94411c7e01540678a8d23422a4c16e8a8b0fd606cc1558a588367269c51340cf80aa391c2d440558b5206f46f9912b298a19fc331944100b212ec0679303017a06a41848c3118322c4430481b32a160152067c5a9037a37cc25d9441298a19fc9bc91a71c6202f40f580cf02364a820dec1bd199e335c25a914919a227f459444b5837a16a402284b51c8e2a1225ac1bd199e27fc54241bd8b5212d48a4850f28f606f4183450f8b5212d4302850f229251040de8305060e43cc6f541bd85ca1a1c15692eb227a06f49c088f291df0a6c59946058b5212d430291490a1e23bc1724605a8820c14183829b0526068c3028af7017923be02c868727fa44f40de84bb02a5143e4778e55052e074c08ec1d10a1e484c32c811d05dd3956a20830927c639540d088270c0a1aea72ad44106124f8c0d08605295239361de86be91df51040d38309052623ba599cdeb0c0a2bda2dcd3fb0d7912d62d484b51c8e51042dc8305060e0c740698659035a0bbc0a78b328b7316a425a8e4708c616845c182e517122ccc34382ad236e123437b90e10b7137de37b8df70901391e37c86530c9a0bb45f986bd0d76249c720c0d727c512d602284b500b227fc5994c199e7a054c15a85b896672a545438a8912de19bc96b49ff892623742d08b8313b3117c73248ef88be22c62fa84bb1be912d602c8d0719be33b433792d713b1016625a80588b5331d42d488ef11ee29ba2d4ca6f0b5223bc64289ff18f61be43298c7717e60f7c5998b9711623062596c1d3147d00460088b2c924f00444934bbf80222efa57fc01115fd0fc600883f0999b00446664e3f80224f3218ec01106390bae00882ea840f00441034131802204c271ec011223506ae00881aa9c67004472e48698022)) (q (ReplayFast.packedGroup 6 0x3de0828c21020a272c07b810514f903de0828ba3020a03dc65a85d90cca19c46e48c8f25ae505c65240f7820a16dc66088d316420174338868d0fda1e243a587ef0efe1d043d882ab1e0a077c9e9864509ee13e44ae832b12b203d407d80f7191e1b147638ddd0ea2197c65288ed19360b14161842700ca09c40c182fa8b6f041402e86710d1a1fbc3bf85b7196a49ac9ce8caf191e4e64a4a8ca48b6f041402e86710d1a2c843f787410556077c15d80fd0e06323a082c105135e16dc0828b808b6f16dc0828a568b6f041402e86d10b6e30742ec86930fde1dfc3458dc9182e03f40cf8b2f08020764195890b1bd2520a368c10500ba16dc60e939d182e1a4c07e87ef033e4514a4a8c1a8b6f2c1c27a81df1d9504162db810512d916de0828a2500c629ba082c5b7020a266a2dbc5b7020a2e643688b9a820b041433285d9070a04145a18b2c8b6f16dc41781048b6f04146e48b2c820b017408285b70ce21a343f787b10f3916de2db81050f4628923cec79d130d16de082805d0ce21a343f787b10b6e1e743d1c06302d51e764e49153139916de338868d0fde1ec460f87c50f3a2c7a082c1050f46017451f85b70ce21a343f7877f0ba219948398a71211e4554897848914e916de34582e70b6d29ce8478a708b6f25b434584610b6e29ca082c7a324d632f2081c105020638a265ec7a31847199437c47a380ba19c434687ef0f621e8c53c8eb127451e8e02e86710d1a1fbc3d88c1f18461e8c3818c8c984719c434687ef0f62307c3e284f51995307e5d08b272745242e60f8c232456177c48587f5045a1b3c9dd82588f470174338868d0fde1f143bf8741139229e415580fd05761e8c0ec89590656191464a4875a5ee32f23ced2ff09ea05343ce45b78b6e049c489818710e9380e27d8d8e99974e8c9e8814d83b20cac64a4027804e05320b5c68b02d5015e9d9805691bb126c46e450f8a1e332a10dc6730435101e70c8e0283ab101c0ea4a05891e4cf218dc31b1409342602a8d089c33140c73a473b87d61cea0b0c1610812042a45ad441116937a63608de8981b510460646ef816e4c0a136c5910ddd086e2bf821a838709b40e14851a8822142448c577112138562e58f22896751042594da9a882386264ac849192a3172320d1030c8236a2703ce070896111c4e14e07938a114c63a43fd87fa296a558caa32a0a2ac221dc453087535366f7907a938f46bc40f87f4887710ec4e34cd5a0420b42609c1a7092a304c9504871865621c2625c5e10ea9255e4ab92e1128930ce0938187060d30662bd8a7e9097197c32c87111095145e6a685169807053c2434989848e0bb20a6c02f003638647038235029a02f2242c0f90909157e329855e839319b40e4494181fa2702090c121094642520e4c66f0ce2312a02ec05d041e07247bd89888fa30a5c72a41c9839201743e841c9839225044c48b438cca53ca4c4c05d0a1d250602e858d0aea28ca0e4c05d041e01740e4898903a5072652085750b0e0174601805d039225044c4c4952736143a4a0c57500ba29320e4c5751662017602e89891686072424c866703221a2c8aa894102d5262602e8989032207245a1868b02d6180c5374b6385ca33325a1c1c9032201743458b4302d626262b28988968707245a18f7b14812d0e0e48e6b17652ca60e98a409613176c94641c98392161c2c0858d00ba15944c48b6a93bf1a14a0780590d7a1aec4c9c18d1831262627f8b70923f12442ea928a922f07140f441c99ac6017602e84ff0392245c4c9891f00ba13fc0e489170aca264ca0a81d90322277c2c48b090ce22d8c4c449df89fe50540ec8c330ce22d8c4ef49938b1a161c5a28565282a07640c88b130ce22d8c4c9491f99aa162459449178392245c8828bb8922f07242c6858716011e8e15c90488393072448f805c839339f40e4460385ca037a146d27f0ab9072602e90370d8201442b285d123920724176405d8d162e0c8a4868b17062d0c73c805d0f460a3489c87f70f561594a03860328824bd40c98e1509b2068c0d08ac680bb160c2c08b291cfe06442c085831612160448b8c8107be017273fce791cfb037c0c891c49cf339ac73c8bb293d3114c22389e89cf7069c0e94e798b1a160457d4e7781c2474273ac33b29ed39ce61893349ce30124026816c9cdf13fca048317274d35fe1ec80bc9af71a1c4f386bb05020b6a686d44113f12df630391b696e30cfca7b4b6381fa112c5974b37855a4bda598c1d314992cbe34887ef0efe1d048ee82ba88632d142188b5083ab039c696419183aa06441074a0994122d8a16bc0b7014a0a82006c6550cba0b5c0708123016e0032107c20f0d163a4459b85771a19083e2c685870aea2dc20c8c1910aca13fc10785d90a520cec2b28191041e13fca0a81e720821994a2080331c5e03c49fe420f832213fc3448565165e45349d3820f03d20144393894b25d52cbe0c8856516f928362eb852a8a0b038c17742138426375c959400d8a0a084c00648bb868a38a243acf0f026a3f220eac6b5117606442e886650aca21d42e893ad0a52197432a850505b6375c0ea863c93f30f5c1e780bc917722ec0c8491f9ef628942c68a6e91771b041cd939a8e271a1c2aad2eb129622ca0d9c687036510de228843713f106460c8850e8a2f247c6bd450f8e26) (ReplayFast.packedGroup 6 0x1c5632992ee8897112c44e8a4e8897022c225881f14aa293c2e68a431492110c34987070fde0cac3bf87990e2a291c1f087e5288a23841bc87dd14991c56a20848d0e2a37dc7c180b3097a0344329864d0b4a02f240fc08b14aa51045278493245a193432982ef0b4a1af40c682a688970f4c527808b023a29521e7c2e51be1022e55c91af0fde1ec49d181d915161fd42ed881f08963a042ed829705821cbc43e823501161774a0383cf074248f432992f5177e0bba55cc44b15162ae4570866b0a262c240b58aa31f8e077c51a4ab9889646bc3f783d31596358c551844327922a42545ce8f235e1fd43678a8b250e2942545ca4f0897361c717844b0b9a4a348d787ed216a1fbc3bf8ab915163a4e73f93c695172a746c58a8a95732ae45448a9b089a4f226c3ce2f0896361c52344a9a78e12a49e24d879b0e29a45244e8f8a26358c7474e7387120ce2225c5cd251a124c916865325de112a717c0b30ca2193c6b0c233264e17746b04d8b866235720d4c1a30351236e2838e2e8b7b17248cf892f11b514362b28d8b00b90fae2728308879715b42de41d78a16075a1c3c50d070d008e1f5802284070f2c10148e18ad22382050c0a11ce53a460e98a508a0b0ad428249fd93fa4ff2458d39f11612e263318b8885d701ec1754e8f8896292a746c36b1c9d3a2e49392ea9bf739f435d82d7283e19341c294a89b17024c2fd82930d76484c32c8dfb05dd30c64a7913d236e1a1ca1394f925d60ab49fe89ff046a3cf46188d8b2582097c3528e898ffa22ca743ce7301793a1611e93af14390e0616083810e5d3a0e345859c870308d497a947b1996033203cc773040a01e42d44257a73e0e0412b4e818cd628dc8438ae0997b11ec65e92ea8b5308f419c82f127de0f142d44e7f8bba4fba5fec50915f616245fe444ba35e1fbc2258a43279229020fdc68b03f539f617283049cf30b945a04e759c4208747164e559bd60c12663c44728c93306156932890eb330443a8cc69c9b0ba46544de999ba249a254c5dd09513746230894c99531a1c65492ea966f1fbc3e28a7d15062cdc53d41038cb6040c7634dc9a8264baa2a0c0e50a810abe34389e683af0abc0eb4daf8d0e0c726d3c6550d0a167ca0a4be98b962fa2310c3bf0c4106a60d481aa9b170c24879947b0199112e4b4844b1485361e520844d149135ce25d80bc9ad3063405e454b871208cc1df854a9acf4e041764d5fa8260bb26aec4472375353e2b28eb500b912fe7e884be900302ac05080ad015e4f6c4004d4d8c5e3ab26a4c02d228d0a9605080ad054a5402400cfe510013516925860e99bb0294a124ccb877e393265ec24b234d236e2fd86850a0e236a3e1c7c3274532be1778fc12161184619d81048c1f184430780bc95d33bd418445c58326171233cc67915320f9c54d47bda7822ba420f467d8ada13d4a1187bc8cf30f841ef8aaa85870b0c627867918d10b0e33d867d1ae100461618010838b172c10a8129038932967d7812f1ec112fe8238f131f0240bc7c59060887f23b418443f18aca1c9c02e41bd816e02e40de4329865200ca10cc43f0431051e25f8146801f3614023800e869b47b41a6432987e20ca264dc3cb0a95323e19588329843173485c4c1f85de3f04166425784ae02f260ec8a1246616fa60dc0bb0431305e50c8a1b0bc2287a5bfcaaf06a22b4a243c48706e22dfa21ec43d20dd121e841836d21090e2e0a5848f07de0e2c243475b8eb643a46a2475b9aa635246a7412182421d6a194c38b06512dfe1b590888b8f46f46c343c18782171a1c3c38724f1047e260811e89072dfc241411f823e41e25d1cfcd025e3e02090c1211b16127c6b9475b8242369a139cd5f04e61d6c24f8d789737518c3474b418b422e0c5b24b3f9682128c59f4b81a83e23125b2c4631a991d9e3b38135025e3b32590c1ff12f52c7e4758bcd089226aa4c6cb0b132a11344c64b0b88a6113c5b2400d89fe0032030c5f90e4a01848cf4325a14e4da479f4129925e0c9416c40a38252028a368c9350b4113de36884f6825340cc09443a9892e0ea229fd02b02663d9a29bce950a7d14d629a85370a7241d229ad0270a6a40c21aacb0315f22bd41aa8b04960f467c16c859c801300242e04aa1a14e151c79f49fba24a0c224e6c9cd043a08847fb49cda03e08947f549cb939608846e849cb9df204b47b649c9a1a247f24d7c265135d230e29388c2935f03241109468923b178450b490ba0a2088481a836b207523b605380b7035921c612394908fbf0eec462417999ba05e448e8cfe8f474f0c9d146d19d261b423cec42b06e20db48288225200915162f08544825304a4227843513f504a6505843d1ad1047e094811e8a7f14fc83247519616045459e46d1a21e346a08fcd671b5e12bc08f41299aba04a408f46c58fbe18aa2dbc27b0c3514fe1b5906e89f343cc85b44f7a01a345a008c34f2a060cfc24b85d723563614024801129e2003a21fc2810d7510ee89791bb01ea21c2213c07d00f209720a6c4f51f9e05349d142fb89f617ac29f426f8bb24fe20ddd2e117f24b2c13781ba858b2a64550835115090b0e19f8ddc820b175c66140fb893e134207bc0f701f6266a07bc0f708a610fc5d680fb820a03ec4b6410581ee114c53780fb81ee381c07b8667093245546e4843b02d5))) (q (q (ReplayFast.packedGroup 6 0xbc41768551039e212c4fd80a7017622041af92bf29de007c8a68206963b0174a51458380aa33a46738b2b19be160c311816b0b4246bc3fa86cf163a17742f185e119c2338c28386890ab2429c95485cf17592c762c4862695bb2b74114822120792b7682c822320392b466878d1d0bd63452405c28122fa1ff42a482c70abd187666a861c8fcf2c9c5d0478d9dca04ac7ab45c78b2250522a5c02501ed145e6c48c5903fe2d6a269c5c70a2e35b2216c3631d5910962118e8487ab17342a5435387be19cc253842d0eaa0f5458e8805100e202c3bf878d0f564b3421284d300861f9c1a98b768373140411e8fe103712ae602e868e89531fbc3f68799216a12a2558c54726d1072e37f876508420ecc89b883e805b00b40e545c78a2e171a1c8c39125f924ce5588933044a08847a84133826e4fac0998ec08eb337643ac4ab19266106c6e58f52827304e44e64a8b925e3f9253fc56b146529de590896a94c33bc409b89ca8deb3f040a982ee82271bd408949dfa49a4da435c4983877e187a158c2b12239255619f93ac8907123c24141af835e0c2a1e8cc85192632c465f8c9f07a233220ebc23903ad23ae6eb912a82fb128c0be4407a08200cc0f3840691c7196c7ee8cb291c3128c899912e9177123449a485f90be44c489748b18cc653ca43ec3891c2921260e98a54903f44848974105867e041240ec4a710390a8e15184c50a512076268895522dd040e45d81028b5718dc2cc454fa29232a202fc54f00be16aa3fdc5e10f8517163eb85c509b114767fd851d0f05158e59f8b488783141c59980bd0782158a3f1c1df13091f760bf870e8e6317ac97987c28acf159c96a85e317b11b1e0bf873a8cf3118405190a28bcf253c261913c8a131124a2143d597da1d521e8c4410ce60d442539122879f4c9c11980130bce36540c6892685cf035c05e83d105410266343809885c72ccc9a541fb8ca653ca0a1c6530709042601280f70116126c08481fb012224f40a1915483f7042401280f70d16144c0fd856500c2143a0fdc08b004a07eca8b88dc83f7022c345802502120f4c24d870505ce07ec1e9923d1ac63642152d23715d9042601280f70b9a022c24d868b0a260b8c2848091054a0f542d08bdb2a2e434497381691ce2038c08487fb079d0776048849b25ce07740b44509804a144c284868b03d60b9c14f85a12002413c112950c8c7f2ccc00245ad993616fa171c02501ee1734045868b0a260b8c23d8b4087ab21246cb823722850cbe59780fd133506ee2e6849b1fd20f52012c08b004a01740dd81a70d160cbc01285810a2605aa0ddc02500ba16042b285130376022c24d802500ba1a2c2d68d6311d20b942318def1c8517fe24d85cd261233322d6c509004916a61ce8384822f32cc08b4025804a199c46e808a8ad3126c2ed93932612438425cc65308972fcc1ffc5a50d7a0ffc35d43c9878e0f2435f41dd81c634b2012c1dd004a1a2c28982e501be2d02211c5a912790f9e92a8d2d1b090f3e9df8d97038e4aea0eec1dd004a074c04541dd8d1600941e781dc87ab0e2460843cf8b9a022c345911124920cbc0d081a505ca06aca758e54865f126c47486531cfa0bbc14d81450b9a444492481ab29d638f2117ce8d1cad009604583d3004a08bc1188205056f138435e422f81161a2c046939f0936173491690c50c9a238c35e84bb07aa183c6fd402587a6022c3458513004a168411794f2804b0f4c0458513004a05ac2238bcb103a2f3a012c08b004a0f4c045868b0a26126c91685a1045f0b947224205a34e0a3c45841e1806241720eec5131cf1027630793ee811702740ee808b1831077604580f717f602742b4808b14f5027604580f7013a28fc05a81dd084629ea0eec23d040a06f604781b9870e36a204ec08b01ee02740dc8a830ce21a3c3fa86cf147e29fc11e8387037a18a414192ef05d60bc20deca3f0bba178c0df8a7a8373022c52b409d811603dc04e8e8503ba022c0de809d01ee06e4541808b28c61a3c3f690b501ee29d47498a7683bb022c07b8e73013906f604580f7013a124c11e863f22a9027651f808b811601742c085650a2602740ddc16b052e501c2ff823d11690276735808b8116176c946809c8117022c3378671170d022e225808b013a13d4345868f1f9e43043f7832b056e1f8c6e88a4507ce291a045c09d092e199c870808b013a199c22585a31ac6277c02c940f039206f41668ceb191e3f3a045c08b14a9027622583cf013a13d452d867120ee28a204ec4f5097219c4155868f21823f3c3f781e103ba0cbc3e287e325c20f841f286c703761cc43bb837b013a0ec411785ac897313d453084430fba3b2a1e7c3cf00b2510425c83cf00b2112c27a88eb0d2642fc51e86790fde0adc33887e2897308c435e86ef097612e474343cf8116124c3458a550bb61aac08587ad079d1f760ef8a228897112c2ed928d08961f74045887d15ca207c5658aa314ce2b8422186710d261fbc3fa877f0d9e23841688685093a1aec8d485dd03263c9c314481f811621f45729149103e1fbc3bf88e195ba2384558487d8bb6022c24982310d5626ec32986710d1e1fbc57287990d7a0164177849d157e19e4a6d481f99f61a4a3eece8501161f747398a6d0ce21a3c3f7877f15522b14568939913051f762ed84930d56) (ReplayFast.packedGroup 6 0x74a1e2c18f22950e1e0a087691aea27944be42eb8c3e351430d409d997e301404e84f70c05027604e8ade84ab4bbc11e93ef06724ebc1c3865905e20f1435e90d305d50276602809d046a0a3c9df409d813a051412a8920813b301404e84831b7e160e2e792ef047a19740044483813a343c2c185b51b8637046d28f871b12315c0a5865f090516d627b8bde813b30144a98e31015202744f3864d29e5160e6e08c0509ee31a44a98379067208346df8d89054e36942c185b51b86332c71845b58cee128c44a45839b82162c5b940cd819a1cba27bcadf01664bac103864d0b060e148d3824b09ed160e05982070c9a4ff42c18dc115be16b60e992f502b245522c1c2071ae236943438dc3016636fc9fe813d1896201456f87991da246fc6c444f7a64602346da4255a34e095414b8c0484ab30148d381a7092a05a4128825526822dcc6da8dbd0b32077c7108384883b031c8b34355936e284c508945b142d0be68d08a84859b24cc4e6429b894e478c3aa427186220b3ca08808283d313dc35841ab803a438a0d4c465098105d605981d2800f118c00340b3a7fa4bac12082ad28d6509c01786230b920b5405180b30b7605d40d4827103d20a6c6f58bbf0316358c44b810b03d60af416681ab1f521e344b442cd9c463ec47b18eef0d5610741cb8e9e83d3206c18441ab8b460af40f481aa84e351ac8108d7f119107a613a83b727d21abc2f941ab9c3e44a20d4c383016505d697580b3005e0904156946b27fa05141c18e3d034a02f2059c02f055a51ac9fe80b3028a05d42fe81ab1bd64f8a0bac02f0166172488885be81670ab401787251ace4ff40ba864f0caa0b6c059920882eb00bc2e485bf005e05d401785fd25d609049fe8bbf0c660c220bac29b01aa0c22051c02f05aa17249758243055a51aca1393fd013614047bd81750e4a16fc70a8d670bba18c41848185035207a40518461139a0d520f4d14d03d23d2c026805127ea054c6ee84631a9a29020bacdab005f00bc6ef858303220b340179427013616640f581751c4248b20bad42703d6026c1668599005e48b42c18191055a0b346b382bd0c9a392471682db04e205d43a987231cea3e320bac1911c92193c32885cd25d609049fe82bd05ee0be40c181750d5a35847348e0d241216b40d281308b070b34a13809b0c2219946de859903d616d471042cda5d60ab4a35942727fa0b3430886a52552160c59980d71c360c22166d2eb04820ab4a35942727fa0b342c1863f017916d68368bfe859b4baca1885b50b6e00bc120942701520294975834b055a51ac9fe86ab1c820b3415384c6859b19940f58667014a0b343238e231c3e385c6f686af0f59191e33288968b6f0e242db86510c2300bc91645b7a7fa053c34482ad0a0e00bc975824128d6120433086a52552386c6fa8308805f1a9c05986a706ce509c9758241005e035c150402fa7fa509c2c181530d4e0ab4a3590b1003600bc46d8d671e96026c2db85991fca28822dbd3fd284e160c0a9801b0d4e0ab4a3590b1005e236c7a5809b1005160e16b904a86871a2c308428d905e4ff49758ed102920d0c2db82430472074a140c5831a320a04146434386860d6ca4245b78bae38a4a438e10851b0a340b5458395260a04682855b8cc623722acc6a10d02166a140d323152509fe27f85910d024e9c79080bb05020d7c8c341e389ee078a136c67f298a1af433185d904561dc4949826c845708ac2ec86bb0d7a15442db80a704fe0c2412d91ef09bd154611589e68a370b746d7428d851a509c5dc428d80aa346c33588e51a0908ae9918e84803f2eb400f8cdf16862a1a109c0f7250a2792103c2ad1ace22ca0e7c5950ba241042ca8683042622ca00fc01f0a2601546748ce109e6073c6718b2b03be15b428d87af0f760bec61482ad0e61073e63b8b2b03be073c6728513175a07ce2e4823d052e274c15992ee839f144c02a8ce9003e338431185830e3a166c0ff94491851007e0e78cdf003e198c46e8a86803f073c00f858319c9007e0e7805519d2337c00f85dd0bf2338c0f98ce70cd601742a5868f0fde1f1494294d883e743b41e981f308b5073e9918a86803f007c0df8bac80af191c782401f9656338c00f81cf19be015427a81df19d207d46738593039e337c67184f503be015467481f500ae339a0fac05d1f89015e02b944918ed073e02b8689003e13fc360858f24fe156202bc01f00ae1b042e8858f206e014463b9407122e0a3202bc01f19be152c673859318ee501c5d6401f98ee3394671801f039e0a0c5d681f518520aac02b8cdf00aa13d40ef915319d21ebc3da85e10cee2a1c85a87e10d621e8c1ee8467093a4c5c66d40578456339c10386ad0bc22e9402b8d97150d015e24e81e7150e469c02b81788457176427f8681230e16442e387710ab63c8405d92be83eb31dc8db8ce90bc207d466f855726ce339a0fac1df250a1f0a0e7c01f18ee338c67281cf236e33a42f08b1d0c52339c3eb85570f62454c66f41cf803e338c67281cf1df633a42f08b1d0c52339c3eb86810f62454c66f84ff2359073e00f8ce503ea24bc0e782079df633a20e7cce30bc22c743148ce70fae1f643d8872b05da454c115865d19be2eb40ec85c6803f31dc67288df0aca01742bf8ce719be198c9d882dd0d0213fc8c3855b125e)) (q (ReplayFast.packedGroup 6 0x389c01f8f9f0316030c232920900f6107426686f8818749fc813803f1f3e030c0409029018e00dc1d7817700ee471c3ba87468187062c03dc07b0042098405e83bf016340c413a9022807f031c0118ef3010240a401b8177010a11a493284a4806f00dc81580812052008c779803f204a010c1fc831106e20344061403f806e40ac01f836d02e500fe1cf803f1d4100de01b902d01624edc81683bd09c200841ed80370162409c1cd8e2706de48f48174037a05a008c779808501ce00e406380670db21b941cf803681cf031c04280231de640940218081205202c481383ad0626138407386d900cd039e3af877500463bcc021808120520dec19b84650a26015426040e189921302058c0210046020e1e384e107b60d7c9268083091a1c3c94e84588103429c0588ea100463bcc1c790250086021404040dd88ca0e32040d3b7010102fe41f84210e121dbc92e40b187320e5c058409f80463bcc0c3818b017e3ed201fc0231de600fc042808081070824926404189da3ed404284cd09c2066c0bb902c806f18e47504023813e409c1dd8023013e0d7c8134023813e409c04180370082008c19081110f49030e01e8286813f020c81280372056010401184cd010a0da406183f50922103c073809f1ece106c7bf87930eca1bfc0e5853b023240b41d89028813f008c0618491010600dc20780e707ea4094187902b06d202147ad8fb505a6027a061c04101863a8406e818f1ecd037601b902b010640941b4841b003d030e01b902b010609c48124083806e40ac042927f204e0e7c75080832052037409b4083a4fe409c01b902b06da00dc020839f1d4249fc813804f2056021439b86d70dba1bfc38d879501060fd408780e101c63d9c7cf841b0231020e01b902b0082008c26680851efe11547b3841701c23d6c81688111f3e030c7da40378046020c75084cd010a13b42708fb5205a05dc7538037101e1c5a041c0210046010471392f10bb6488a020c083204a0104750815f1f6a056c7cf8171004613340428e27007a031c0cd87190db6019c1b881c12055020e0208ea10046389c1d38384808307b47da8041204a008c713808320560e749114083806e0304713839d0106433c374902d0e3610a20f6c1551f3e07b47ad8f6683db098c01b80c12911035e818826920350106060802304e240ac06b8f670082133404284ed03d9035e138902b0046133404280e123a240b42768fb502ee066c38c86db01ae1cda138c041010a0dc404042638e1a4d3a0f6cfb524a60cf20c7c0e11ba501ae042806b0e6e32ac7e891951d41008e011845b2056008c29040dd882e106c8168e771ecd03467b786d8813f47448164023813e008c81381611c4e139c32b865f1ccd008e04f802320560344812894d01b903460688fb5013e40ac1fa8085071e0cfc8148313031e0db402a82d3078a40b209bc36d026d063e1c79029067e03447da809f20560fd47b3836d08360c4c042805505a614ec443902d0ed611941de84c721de063408c8f9e81a3027c0688161873a4a3209bd4d30e6d03468158085204a253487282bf1eb640b47cf8f670832239c37d409f892e0fd4042840b204a00f4068809f204e4edc6fc87630dc21cdc0338ea1019244fc80d409f8776027a068d0250042389c7da80d106e64edc81783bb28dd0376865902706d2007c20d84171ece40b40c7879081a3031c01e808500ce1b643af8df9066a409c18690ca810b03447da808501b9027e6b190b6810b03447da802109da02140d68e27030e3d9c0968ef302c249b4490408581a23ed427681371d4200dc0608021010a0f6c1d583bb07720efc24d9027205240c404183130dce1b8c8c5875d013e0df481785a303a62d0c3684085826e3a8401b80c101a23ed4311808506b218ec818901b04d2020c375873d05110216817808506e60dbc8128173a4fe409a042c1371d4200dc0608e270936020c37386db010a49c480d41638216041c073840e826f0e8c0688fb5026e058c058413781a23ed401081ed035a13b4815853f026e05cc77941ed873e40940688fb502de06140c481871f3e40b48118f6700e604b4779913f20360e54064826720520c441d786f1059d05ce02390f681bb40ac29f81371eb63bca068c0d105de064c7ac847481af03846c69025006e4edc8538f59205209c47cf40d1832604d47798475055a244a05fc0dd1f3d02c671386aa81530bfc19b40858e9e1cd2010c0bf1c4e035c06880d520363a847da8071006e00842db80b100ce1db47f381730e9e02a481393b7010a07b43729019071e098c81483ad238d02a6054903101ae406c0688ea1004216dc3b68ab10e9d0ec64088f9e85ff144c02a402181aa3ed4052802081530344750803701aa3ed405f83b5076e40b405493b70b6e019c23a81351cee3bca054c5f320560edc81683b5204a035c80d80d11d4202a4052835f05fe429c186846520520ec41bd877b0dda4a421dbc0d51f6a05dc0688ea1076e035c80d8269076a4a8c812402188ea04d401045f3817e034475080d51f6a0ed4812803706e249ec14345b78db21b940688ea1006e02fc04143b5a4fe409c1da80d7203609a40688ea100e202fc2db91c70dca0212010c0211de516de06a8fb502e705c40b98f9f1eb23d9a02fc4f500bd16d630b908089ef052c68f44838376) (q (ReplayFast.packedGroup 6 0x259a187c50116e108163c2864a8107081404186670df228da041cb23061e2dec1028b45146e28241ac8b1303221a4c3f7877f0f320814768817501062d621acc30f16f60af40128b6b264628da187c30f146d0cf600287ea866f19c4a46433580fa38220b4c5711ab503ae07581688643142c32142c389fe171a0e4c1c90585001630580048623197c6574203834e080a186c0511185028605280a085cf02cc68942059646222451b8205061a2d1418882e5047f4bac9fe80b3197a469ca09823f028a0b9a188d313146d08161028457061a2d12102ca370cc61254444830d168a081492086570621081698986970642197c1f485f5077a069c81084cb040a4de417383088643198c24a83118b52103a186ca37061a2dec187c66329e62c02186c3f516a21e2c2188691160228dc3f784950efe0c34a77950516ea01749b08b6a861b0c345bd809f16d653bc5f48a50861b348c58042ff91ba0bae99182be85a70534513866329e62bc20a6cb39162e2bc417582d300aa0afc59d80250cd646bc3f787b10f8a289c0a680b316690b4e1698af085d7064401282bf05a72d0c51342678b22099a167c2bf26462962164c191235d0afe5d982bf1a0e0b4c54642bf857e31f414b85d51a1207cc02e91af151a11ec66782cf0ca60bac16491a719ed0baea738c5719d90b6676b8152857f0bfc16c8c2d1a120a0400f867505d6341c0c8868f0fda42d418682bf19ed0c366848dfd1896526c2ee8d030006340217fcced05d6341c684866b05020b6461681910d1e1fb485a8c7d003e1b340598d0285d70b64616809b18f90b261648d0885b32a3415e816b1a0e0b4e33182cfa9e62eca164c4a7003d0afe6848281032231f40598d0310de069c5464289848e188431e428797d6318213fc3a50e5d009ea0383bf271e0f5c70c8027080d09d63bf8799010509c62c7806084cf386413f4263a89616d2130c2df1a410826a0b820d073228120f6c6850d7618242aa41cba0a622ca0e0cf3d29d9004e2808013038e21f47e991cb1f0506de24b94ee833707fc0ccc021031f3bd4182418b9cb60dac7294189a94a52620c0ca1503be26520bbc59129f905ce30a8df309760a9a04cc2e9013105c6302830882d30b24092416585f235d41a8897282b743542954137855a1aca08cc5030a5d043e29a883c81f3491c60040e3891a174c98a80e281cf1f8c4d240e385da12342e980e307124c9423f80f881c7174c24686ab0ca212342408c030c9a194c03e83d313f216948a540d781ee2a0202fc5e100bd03461d18168818f1a2c40140c3846a0bc205fc5d7173902c61f084a8815313d425a409f8166009204bd1c905b102562f08164808f011c071815b020d02160ff802081070f8421d40818d4618dc91c407b98e631ac2ef8c6e80d7121c84b836b21361abc84f406980d2198c5e194f3153901a60348d331a72019c0128c8a80d32f0c5a18a9c80cf322c69c8bc3284e2f0c69a806727fa2a742d6866528ee34cc3e884f503ea34ea033cd35032234dc03393771a75019e5e188fd236e253c3438a9d055a16944f3861d1c61010e24784f680831f9c02081eb0b420ba4800404197fa2e9a01fc2170d0a1c4201ccf55025e3e9a011cee3044a3c02010c03f006e3ed4011802100d20d7c1908041007240b40c484e50106010c0d64041807e01a41af832106ca019c81280371f6a008c010837306e240bc81584ed07b620cc020403980d2008c7798039006e3ed40428e2700f61cdc75083a1074647bc8c4806a80f7007c0409029075e019c812831100463bcc01c80850dae1b643ae875f066e0dec28984af00aa278a034c3bb007d019e93f803f807e00dc7da81870d85010e8158023043e148201fcf67204e020481480231de6021401c8067008600fc29d404380ce010c0118ef300723d9c06d80812052409c18983ad006e3ed403b808506da0dbc815902f06b240c4034902d030220fc91f87010e1206dc3ba876f06fa0d742d193b50bda45dc06480c120363a84124941280d300dc7da8e2728f24372033c0431ece02048149027075a00dc7da8421083640b4815818909c6019c1a8836f21ba43948a5902f0c461194356835900f61d1c81880690ef1019e81380371f6a0204814808521ca11941cf87471d421ddc36d87368087008c77980391ece036c0409029204e0c4c1d680371f6a021481293b7017e010c816841b031240ac27190e5229611943a387770ec202a2021c04324ba00fe3b5876f21de1b8404a90a4806f008c779803f1d4218e43728036807f389c1d19228806f00fc0409029006e0ebc0bb8077018e471a020c59308b100fe01f902500820dcc9db902f07760d942a380b0808300fc068809700463bcc8128043006e021403386dd0e36027c81390cb00821cec22d409f810a008c7798043012e019c36b8261010240a41d7802106924a7c0e585331ece030c80d809f01ae0efc319898305d6015206bd0310a6a1794817807b0501027e04090290316210c04f40d1a04a00dc0118ef3010a40ac26783f906e2275c5b389d08187099c811407b8c7618bc06b403f806e05dc0118ef3010a00fc7b3807b27c245e438c80c3012e0662061c037007e3d9c03d80231de6036c0409029075e05dc03b8085018e45da03dc42102e500fe0409029006e0ebc0bb8077010a) (ReplayFast.packedGroup 6 0x5e208dcdf3033a046c9ef81df0a420be4807806313e5046e08d81df09a61484799411b80f63bac77489f3086610e4034403d82aa042c991866302be126c92a819d0a420c6449a80e7200e00f41b590cb2015039e08d80e682bf042c9a894f31e95046e031811a82ab23dc0aa849702be24d4080415f87d2125c3318f3109cd04060d58497113a307c188810121f5055624b8415018b0e7491c403da00e008c89d89131eba067401e905f1f5a0c040af8155200627347fb8e9d1f3a24bc0628ff0833b0b3c584819d14410b3e89d802300f60674192835d06f6042c5118115059e3b22192c35d033a01ec2198a28859f4be407582ee833b198c99194f311ba2bea03dc07b033a0b3c9918b4c859f156c0ce421f91da085a0cec07b1455012e1a3804b033902063ac8301010106664b580fd14b504ce3ac896882434be4178411f83d60a5c2cd407b80f600ee01d8972810304cc4e6407b9162007c03189a080db1cb476782ec8077018c00f4023810201ec0368121043e1a8432c865721be44ec0418023033207fc6398c4d1e1e047c085931318be129c83c803b21d5047e088894d023d008e040806d010601ec090821f0d42195c6bb913b059e4c4c088810b0046021462689bd086630fa011cec51dea008a167c083033631344de843918bd01ee35182cf0b2a01ec15f8d77098a048406f832513ee018c5a6432583d60d4421e80e71ff90b3e1928417059d0c9603681211aee44ec0cd8082859f01b489d8b9080f701b489d807b01022e44036807b2276020486f8c7302421a8c2b286a10cb2020c0ef92ef0e6231b2040c3050c761a8a03dc6a30aca087c19581210a321ee43a4895d03be01b4041830501be020424d8a2080db01b41ce839b247101b6090821f0d42195c86f913b06a601b4628807b18ce13cc58a8f050f6e1e141678c63259a310c207849914d90b3e9898a6c80f70d4c86f913b00da314431181210d42195c6bb8513059e0d4403d8435085e318c0888c4280f741bc9b4832500f641f2036c353024244ec2088513059e106403683a7083510662088353043e1a8432b913b0832139c61b44198a260b3c5c382311176311c20c8c448823188c208441b947a4c4c5c5406da2761a841a98121074e106c20e865500da1a8432c841f93120c1220ecc5b2626298a20dc6230d46198c28990d8883311044704353a27635dc090819b06a500c61b183650062306a1a9cd7705a64ac429b412182420d4c6bb8b3110aa293220bc39b126904863318b09024253cc085412186a6087c6bb90df11760482208c5590d45048626081211e210d4e3508d77262608c452642a590121b1210fc41d043e35dc3318d7526262154a798b30843f35dc07a86a10cae44ec1528417043e490c0cd8b3c843f35dc89d818f0832087c20b82a50d4203d432b8d7721be44ec01081ff145210444188ac909822d2c83c843912cd087e20b82a50d4203d432b8d7722764c4c10f8069094e063c01081ff13161d4421c83528833105c15286a101ea195c86f841b043e10645a4441b854a35dc86f913b033628ea20cc1ff033335dc89d8198882f0a946bb913b01fa066c1ae43539c7e41e2152d13b054a0d4c07e896a86a70a9420e913b14b50a9620f841d08361064351913b0cc64c4c1a98c37187e01a420b8c39117253cc1524353a626106c20f8419227603f44d983531369107e20e8d77227630ec07e89b8883b1a8432b80f52485106e07a86a10cae490c89d841b241e296a20dc6a30b2a1a843348d772276483c5118a6514ba298c52c83510662147220cd0df227629b486f86a101ea44ec32b821f1282310a1a9c0fd227626f4253916f0bc60e9c40287b106a60ae47a444178b2a30fc1d38c268817424c19894f312f1101e76283630b360a5c48543f98cc622ec4f9802d00663da40248eb687b71f741af43d78b4216742fc8b06878b14f458489ec87731a1c9fe92eb227a06346f486ba876f127c56243b589d253ba1d8c547248a42ba1d7cf47025a3b521d6cd550d363f921d5cb8d004a2e4a1d3c43510390576354815c874b153476243959c320782008c33f002220640268162801f038c24b86c700220cfc007416382c61052115c22b071b198c46e89688457198c85d42098456278410489dd071a0afc04f89c2845708244ee885512dd08264ce83951386026c1d2820904550e961d28281072a17742f0912b13c508264e18209072a0e94140835d0ae60eaa115c3ad138608241ca83a50cc60e9c4f1867f0586531411543ad9362270c10483a505020d741ca88070f7e107c1d5c2c313b50e9e4d8867713860aac10485d9074a0a041ae8395292e48e416189db09f61ef40ff91fb08ce2754247896e8587099c1614209872a0e94140835d0cc6015415f89e309ea15fc8a981df0bc21ebc3dc87a3216a1d2404d89b1055619dc4ae94970d9603d4233896f041227521d2d5090729009e2ca8026872b27842d1838d00aa0afc4f184f503ea077c1ae438d933a2d0c4b74389889e1124034437b81fa28a21b4cb7d26a90d761ac898f130e259c1ae82d306d226544c6809f0a961604349899125d61fbc320822d0f8a262ca6c87050bba46dc4cb436986b2156c4c7435d92ce12544c2893505a626144b3898706b2263c4ca809f0a96160465e898b0662111c3834359a646))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1403b80750b5e16c4a30930b0c8a11cc2ee8efb12921764332879900e601dc2388931282e21aa009c071004a1fbc3e2807700ea004c2d79461261611cc2ee80bf1df6252205fd3231081004e451807300e200943f7879900ee227c280801325c622649648841017e226a009c7ef0f3201cc03b801311364b249808898823f1fbc3e280d1024a4b843cc807300ee049c09980b31da2047a099c0d10fde04943e292e101662182093c071013e228a092c7ef0266049c3f781330cca1e640a180b31e4a228c0a389371fea04920a3c0b30f3201cc03b846f243e24aa0a1c6650c4601bc15692eb27fa02cc4af91b70d0e44f42d292c109fe228c22581c0824f1f143cc807100de01cc03b807513ca049c98584730bba46dc45682ad25d608e499488e312124b244358ed1126104ce3e280b31286049c9858ef71291034644980d1108d049e038807700ea38ec16440d182661fbc3e28799024e034446a807100de01cc03b82ad284e4bac76888d3042608e446692e108e64b2446888c711c64ca2099c071024e0644347866f1195049e449812702662342093c071115e19c407b80d111aa01cc03b808b0af61a3c3f78799008623349648b09118d03460388127104223440848127108e03442e4889302864bba068c12710422344266884700e201cc03b88d325c2224c3e387cb0e061fc43cf88c705924b240684127828e04cc09388d0828f01c40a388d300ba0554468884702bf2d0c0e94155a74624a4970414780e204cc4688109284e224a099d323108d049e0ef8876824b01cc03b811f92564b24584890482034ff423b913c80e304040388846823721e4a79410180e2235c08d88f680e301c4080811b00e2040408f80230856198c78e8ff5102a03f498d8856823f01c4080802308ae213208dcf1d1a4904064328071092a069c03a810112ca22a497a94ef12c222344a3857f03be046c3fd895a82371c54369410180e212540378f1d11524c2425c838480e301c4080811b107201c4080811b125a049408f8906824b03f4222931a823f0404038811b161222a208dc11b1e3a047c092882308f62052092c11f1e3a049447c847b10a5049601180770312116c04d847b1089047e03b807325921e6c3c0866327321be440a411b8cc63c748618856820301c449d8923121e008c21580730136046c45e867f0d7a1274080411b927e026c45e890f004610ac03984af020332e4415407180e23c74a8340e786f60d72038c10112b6219424780e700e601dc0e9814b01862f9c038896122aa12143298e0520420f0c70e40718296259403980710c461784048820d05e20d2c74c410190ca01bc1c5814b115208f403c932f0e42012470440e781ce040437b8865029630444139317028e0bc435d8927040616ec58841118a92375a080cf1d0cc601bca0b851b27f2211442688150cfe1af424e940310a5039e49d88590cc63c74a0b40d1919a236402c88ce815f01f403f80ad015e170a01ec0190079031601194bc8103473c12f407b9502022c53c403d8052492c01e4053852e168201ec6a903de109a018cbc7094e0eda016c43508720822011c02d092624d401683cd0102034401680312276008c03d849302360674331803d09de1aac1809221073a0e4c029872902021052029c2cd125e042c0298c0c807b00b41e980d12276124c08d90dd007a042c099403d805a0f4c04080d1007a00c489d807b0926046c0ce80c5129a105408881630356195c00c869d0b3605cc26580b705ae084416640c5805a124c06240818046034401680312276124c08d819d2562432c340817f0d3a46cc040896881a344ec0168493023600c401e8855034e17d41e986630b52047c340869d0aca12749cf819d070a0e8c06892a1031a039c15381b126f20e341aa411f833a01ec89d8ae90b36493416690671d5a4a6c0f1411b8c0a3c64277403d905e00b2018c82f03d500b601688f7007a05540ce807b2276148408d811f024a049c77481991aea0be41a881ff201600c47f541279baa0894783412582ee225c6ea8ee8823f00f447b802d004644ec180811f21da0b5c0938132823f00f401681550a4223dc08d811f170244ec77a92dd0c62123489584c102bd047e0118301033a44ec34e90670caa1a0477a9011023e1d640938f1905ae1b240af411f841216142bc8b810962283a08dc0232276198c8a681eb1e9605dc2eb812502360c0435587590412047c1cd842c823f16545c0411ba29a07ac0bb836322763b147a58125033a0594186811e805b23dc01e8155033a44ec49a811b005a1a741ca868106c63b14123817102cb2b747788a6102c9091e34e86810caa008c89d830107360e54a7b842d1dae08240928758805b00f408d81552276198c01681770b2a079c2938ec5059e091c3ef852707223032167c19d227605c4958811f8a420b3a016c11b117605540118697007a047c876802d124216e2016c155007a23dc08d85db0046078458d88bb0cc61a5c01681ef0092432c89d8ed7024a4e34290819d09820c44180875907f227cc20589708623096c49782cf92160b3a08fd13b1dae04940f08b1b0a42067408f8ec5080e0b3e4e582088237176c45d88f7007a0554331811b19ba137c184829721b5046e89d811b02ee14846f9815f02f324bc77a825882bf06746e689f300c6) (ReplayFast.packedGroup 6 0x4ec40c78009004651f401b8457034e042c0cc8f12806f037c9d89449031e3aa401b8171222e5274087403781820084655904f04ca0a14486873880134ec4a24830b1dea3f3401b828f052a1a7c61986552896037c0b88ba306ba3f440ff80d904a627044de80090bc6098a087d44b0c2e1f7c0874171a76251240c7869f0cb230cca3e8b0f083e3f420b2c6850cfe0274343865905c20d5c04240d38d0e19fc17294410c9a0c1c182815701a612340b940d382ca0c1c18280d30cb205c432c841f0cfe369a0b2c1570c9a44b40b281570d0a1a1c0c78305060e510433f864d0d5216ac0b98dbd0c0a51f20b9c293065a1afc25e8e0082cb055c32c8c570d0e19fc535868702e5055e3428687031e0c1418394410cfe055c0d381a30c0a23bc0b28dbd0b3251f45358173804a298a0b8c2a104ee0bb20b2c82f02af1a14343818f00420c14141867f0cd2055c24e86bf0bba05940b880df02e60604586862518bd06060c08b611b4616243124181810a020c2b7862482e705c43438685031e055c18380df0d0e1a1433f802102ca00940c9860502e6083c06f867f0d0a167c0db8b6482e736f42cc947d18aa1bcc62441718d0e1a1433f818f0042055c0b28305093a1afc13d830701a649cc15085fb078a01745de4165813a145c143849f02c5055e3428687031e0c1c33f815702e62c0c34286870cfe063c0108173060e064c0ab816502e207fc5c94173860e064c3428687031e055c0b28dc5060e064c3428687031e055c0b2817102e600840ff8b8a82e70c1c3428687031e055c0c981651b8a2be20b8c6850cfe02745f886f317c905960c78bd700422bd40ff8b8682c7313c0428b5282af1a1c34280df02ca00940b8816302ae35aa0b1c0df03261a143348163169e35946b78589086e35620b1c5d901be19fc342816282e31a1c0b281930d0a05c46e28c5316aa02146be41718d0e059401280df03261a14379817102ae36620b8c67f0d0a195432c8171083e50520b8c0df0b3d059606f867f0d0a02740ab85d902c7167c01086850caa14a40b283c9021e1adc0b1416589aa0d840b1d07f0a7241c20abc67f0d0a36f42cc815720fe0f2426a41578cfe1a146de859920fe1adc08741559a4e077c47d81551a5e415c6448bc11a522a6c01280b30d120ab4695844b09ea07d469841558cc62f04a798a9a828f1af481085b882870ef46b44125816e051441b411f836646dc89e894f25d602cc49380a10e2502465738ae30bc22baa03bc077092e199c87089aa80ef26044d58b43023e27bc03b8a0b024a286450a8143143602442d387ff13c102464e780910936047c1bc929903ba06840c98143143628542ed849b139e01dc5058125143220ec0a38a0302aa287c98481fb07fd055617a8fab0369051e048849b25324cfc0ea8c108287273c08f8379052e175424d80911b2e4a64040908c823f047c11689ab13de049450c835d13022d0c50a92cb03be1f1c3d98fc313c1047e08f8181028626aa08fc9ab023e050e5a18980823f26ac0928a19142a273c1ae898125d626fc172811f143615fc3de87a3013a23cc60b411f8baa0b0414b8f4d13a6096c0ab90fe80ef273c0928077130226ac0d384931b2e176c85e8091208a4b9c1478c1304ae18b41f34077939e047c4c08493034e01dc973411f83d626ac33285d9023d04964c0812526462852092c125143e273c41d89ab1302021e212823d143a4fbc04382f1031a183a092c1250b9e26aa092c1251436273c41d89ab130208f403c8133848a07640998567013904ce11e8514824b26ac4e780b30c05047e1c2898081a323b46ff40779612042c0488d8280e7175c27540718b9a0e0c1df85be80c308e4471401380e2004c08f806100ba01cc038806100ba0494099801301a200940aa82c90286257a030c0d100e2027c099811f002601c403b8147129246bc2b2806108e61f4c442414780e2047c03b88bf0ce204cc2e4801301a2047483988ff122214342d941258266047c0688071024a00940a3894902ca058c2de847282cb047c03880d1024a009445f867100262ae20b1c11f00e203440928025028e252445f867100261a3c2ba8054828f0344099811f024a01c40128013235e159402e806108e615dc4424125824a01da0a1c601028501de038801305920644099811f00ee2522092c1d903be01c400982c902660344447838110d9047e0998821002601c40a3847322923dec08f812511ea42b449f412580e219ac1648124823f01c444782c9023d051e345866d0fa61a441ac8b0b029904ce099801300e220d48598918826701c4009814700e219bc3388133116d051e9d0868f0b0e0b4a0a1cf2b08e504ce0388013024f06441e28692824b01c434787d30aca01740308472823f01c45138873110619c499b40778c020f149ec847280e701cc337891080e71a3c038401381a21fbc3e28013023e049407187ef0f8a1e64038807300ee049c970809f12564b246b18904824f01cc03b89252592358c47f412580e2251404f8956823f047c7bd80e31ac61fbc3cc807300ee364c426411f914e2d0c4314075a5d621c421f92e880df208433293fd014616b42e892f5030a2722009c0d1023e1fbc009807500e200940378125128621740488422824b004c3f78075168606e443040bf8372185a03ac071004a)) (q (ReplayFast.packedGroup 6 0x34c07d80a100b2051c33f868702521a1404e811102ae1ea432c816504622f720b2c12900ee3c5c3c1877d0f92363c4dd8c7125e651820a3c3d3014104a600c80f6822320bc05040fb8cfe044407d8bcc82230444094801904a104a605081110bee19fc55341118142016433f86870d0a03ec04e87a91882350443d8b4681f71a1c00c826681a702843268c208143034c34380a104ce1a1c0698109014204443348165028e04a434887f70f5603ec65641298222034c343810902ca051c1f080a101ee19a405186910fde1dfc1fd832b07e204a46f08c9c828f1a1c05080f7028e05c40518ca682e31a1c05080f7028e19341b38aba82cb1a1c06980a101ee051c08481110cd2059434887f70f5605c40bd80fb81f632620bdc68701a604240508ca282e319a408880d301421a443f7877f0d0e03dc0a38171065646ec8808c9682e3188c34380d3014203dc39386850cfe167a0b2c0d30d0e028407b8147022219a434887ef0efe355c1958165025319fc06980a10d0e03dc342864d0e4e04a4170802106ce2b220b2c1091959055e27984fb1b71051e32a865704661adc99340d3828e19fc06981b92646294a069c67f01a6074c52940d3828e1a1c33f8b4314d6034c51c4147828e19fc3438c6516da034e0698164828f055c0a3867f0d0a027443d87a9104e2a9c1ef8ab482af19fc343864d0df229aa0a3c67f0c9a237451c41118cfe37ba06ccd490431033e1568e888033006441780a182e2044434580a105ca055a050c0190142009c08886bd019e16e40a38cdd0612063432e82f11fc20cd406c834282e3028400c80270d0e0ab42d281b700621542068c6710cda2992050c0d3199a00643328171238900660bd80d10032074c05080190d160b942ff417b8ad20062068c68b00322f7c050c11f003244f405081a1236e069474540a1814200648db913d129e47840e68e31031a246a050c17500330444050801901a23a140f68231199605ea0f6c6ef13cd012e58d804a839b09ec18440d180320a0c14b94070baa067445a83090362386a00cc019005300945254019803200a40e6913d01a20c220e6d1b700320732014c019022202ac2f3401981420a0c0f68029003207c41e99383100107b60d991b700b60fac89e40a1822202841738284814307b4191861505a251040508d7283db07b4142c6850d162d8a0f6c1110c0244f40f689ff02e630c2141ce8322923e5a0e5c5a11cc90446a2086f700b21a2c06982830d760b940c880b325d60ab410388b3078a072c11c81110ffa199c22e8e648507034c18e427d8d1621fa097cf91025e3f7a0e7c595039e008c2f741cfa7ba208424b845a82c7058c410827901c613020b1c0d7004e17640b1852b198a073c13e8e6f0cb21a0434482e101ee26246558b2484fb058c0e780d70bb214ac13c802710420a8c13e80f7050604fc142828913d60bb2142c2e108b237bc409809c8507176406b815b0a560a246d4427d855a035c2ec81630a5609e414482ec839f035c82081cf042a0ab46b341cf8bb2035c0ad8cc5039e24bc1768da9062e157a0e7c0d70bb214ac66290410cca53e4156868926521f6c71941639ef61974176823509fe140c32a865b04f2035c013866506fe09f40b181cf0fa909f601380f701c604da0b1c02701ae410441085d902c6079c298832b068a0f420b1c09d06c6214425982db04e60b840b18c07190909e613c865d0caa1af4a3585d901ae067481089f884f3035c6628665073645520fdc1271735035e06b86650c5e0e4479f40d781ae09e40938b430b1e009c0fd8b3684f3009c2ca8b431501035e0dc8595004e2d0c06b406f85325322013c06f004e180a0d7c2e5035d09de22d802284cb0994649826784a2042464642659732198ca798a7084a34c8c53841e5963231d403189c482c70b840b141d79042028c33281d313f905f614e863c809b01349b140a390420472035c15b2391019633284ff0d120ab4330806b014653e403288e28147199434485d701462d5a035c6890062028c1e2866509fe0ab433083dd024e1fbc3bf8b9912b2266a018c68909fe3f84a7c8665055a019457f83c5105e00c2032c1e503ad00c6345845916860ab409383b900ca00c455b8aad15322aac0be94e6806313042ec8b4304a201ac01887ad1e6501ae2608b4300621994156866107ba049c3f690b50dfa517c1a485dd05de03c41a6806a80cb007c54b80651511068e9fe86ab01e24ef40d1830881470ab405181ca84b753c4a8184ff0cca3f744718dcf1905095e228820884a709f44a592f507b206145d542518cca150200ac2cb0a6d004e00980148493004c3f442478026455a122ced300ed084e0ef82d2841f2c24231420da8da41a2101c341196507ee410939b02020ee20b1c163013905e6762817883eb52ac04e41e384f20c0a0eec69b199907560c68df2836b115c01141b1a8f60c220cec607052218f20c0c1810181062607e8b2e8303015433282ff151105ee32c82ed02f61a1430d86bf204252a20b9c2d927f9021e04380b504a905c608f817513f903060608cf4821f099c4b140c1a3e62d72004c307060a008c33180090182094c35584e9251a445a060d3b12892063c34f865501be3f44a0a803784d6020a004c037276251240c7800918660c1489f8251049212fa01bd4491866) (q (ReplayFast.packedGroup 6 0x7e057801f0502028c1698099057e15fc02f401f803e00748768209085603f447040c3813629ba057c0a3284e00aa051c02b096e007200fc01f0056028c00e40998056007c00e80990147026c63f4099803a116c0bb406f94de016e029802a80ab00ac02980af14dd00ae00e802b0046116c044928c805729bc01582650932022491c801c8057305463d8055190e016c03782bf172e0aac33b802b0e860262015c02b0f3602bc63c83e121421b2c1bc87af0426147c1958c5c813319dc5cb802b0f661f3410983f712b900ae27884f51902010c0df802b18f217741bc8acc80bf017c640406f96862e5a02dc01f18fe007c617805500b6007c547801f19a20074011842b1a2233e433b80890cc6505c67784a3041203f49cc8fed10be1df41bc8193216a2ed419c92f503d1016e044847b00b5015600f806f18fe007402a826100df01bc00e80230112016c23d845a80df007402a8089021d016e00f8a8e8093007404d8c2a803f030c00f8a9105a601242f580c30132007404d8a5900de008c00f80a30a6602240bc81ff00421a6c02d82bf039e0a042b986172085016e02485eb0186026400e809b14b201bc044856d0cfa016c14b82808187022494a801c815f0224460801c815b14cc0cd40498146321c02480a3003e345c27d8089003a198ca0b8181013611ec6928c3519b233fc1f08d8f0efa4e64104404981462a5a00fc01f0146007442a8a96803f01bc00f801d011248e405180ad0a6608f412a858327de0bc40ac81cc803f02b414085e300de028c2998089015e08f42c192ef27de0ce4178827b0cba0ad415988a1027a1dcc49e886900920ca400f8c78815b01bc00e81cf03e6007403781cf057e0b4c2b680ad03b24b543d794270f7600740e782bf00de305473f83ca815b0b4c00e806f0a6602240568a6f247208f40ae82f0815b0074011829705824e041d6406f803a198c03740a381462e5c02a8b4314de028e051932300a9028e00e8a4100aa073c299826d039e19fc28d80ad2496279a04cc01d0cc60bfc537401f97ea007a044c01d0cc6176c037c2ff1481016e02d85a30c461ab429986170a26178400e821b0b36060c131806d208607fc0fc81fd03be0bdc39987c280b719cc2a240538136007600e805300b617242e785cb02d602cc5cb405b80de014ca13805b2646022400e406f803a01bc335805b00a62e5c04f82bf17d22ec404c8baf0946442402d8053172e007404f82bf17d2095c5d8409980b6014c5cb801d013e2e7415f406f80b601bc9918e5c80df016c029801d013e0baa02dc01d00a629bc520809f03720afa029c09900b62a4400e809900b62904029854b14de4bac11a822d27fa049c3f787c50f6201749d182f503b20a042e9806f25ea0f4c8798bbe81330074029854b024e1fbc3d8851300aa017468b80992745016e00e80530a96049c3f787c50f62017402d84f527a24e8c19581d9192a023202dc01d0cd6014c2a58bb71da233c45848cd325ae0822029c2bf00a62ca402d8b431521016e00e805b14de006454b82bf003a014c594805b14de009c140807980ba4dda02dc05316522d0c15f4053905e0afa00ecc85152a028c140801d2646015415f8d1d00a634540e98b8300bd014e99180551a3a0afc051828111e22eec11e80790b9e04ca00ed31305ca069c24a812501460a0447880b325d64ff408f8d15234e052411f8d1d0bc21d140b6810d003a37242fb80530496016c5c18e6d0709028e06193fd01463d6406940a3990a030c54a80a319e633f40ba87051bde1f4497a8cd71a3a064ca45885e81a7030c64292eb045a02cc68a82d327fa0ab44788821023e094c15f94af03be2b4428787c281872eec3018c84816b06e40b140a3977632142ea80a31b5a2a52051c0a30cbe2a540a5848f1822030c5f381311235028e62b8a948133077c0a6408982120afa03fc0711a82198c54f94f3178901c6038808900fe144c09481270fde1f1400c80a280ff02d404c801901122cb4050808901a604a403f82ad0b4a1542069c12902c6075a05ac07101f5022603880190d1602d404440c780321a2ca1382d5008102d60388019037228fa054c019147d01ae2e585010d16031c2cf806a80ff01c400c807f0152182442d8a3e815301fc04c8019025200c45964089811201ea03fc071003201fc09481270fde1f14051ca7d015229e203fc071003201fc044d427147d01fe345801900e201ea03ec07d00fe49e2038c0710132022405180190d16308c02040a3825200643459323016a16646d9951706cd0226038812902360064084812901462e82038c07105aa034a038c0d300321a2ca13804101a64bac04c88250a020ab45f994f909360a3403880bd011203546c140d3813200645968099003227d406980190d160ba42a740d380321a2c06980311c99034e00c81e50032026409387ef1da21ab413a81811942329c9e58ca28133026406983d3022205c424a81291206006405a94ef0d1605920b8c495025202d4a778db282cb165ca8a411182220424069811102522fa400c8ba08223034c02c81270fde1dfc3cc913d27fa127409e86ad022206045e08bd11ff6051e9918be282232f4c23640d3803228fc069809980321a2c04c40d381a6022c07dc01914f1034e00c8129016a071434582e114ae29ec0428a248143) (ReplayFast.packedGroup 6 0x62441789ad0116268a070c19f165d034606d80d1037203da068c01100e2034400981d903ca038419740d18022381a039c01d041a0eec1ed401181a2025c06d868b092e01cc008882f08c101ce19f87270b3e0cfc39382e5003a2a8408680730a6d043e2c685870105034600f80db0bae4a22009c0db0bae004c051c49b012b007c355401381b600740098d4f0a024b8c1ad832b0372290c6638a448027036c009861312aa1a2c04b859e802704a406d85d71a9e025c345801d19860cac0098095088e1a4c3f787f50efe1b3c05191011566288ca408a6c8147036c00e8095088e025c34585d719860cac6a781290d261fbc3bf882f22021004559801d155a2adc51582b90145025600e80db012a20bc6f14095812e2a9406d801d012e04a434585d719860cac0098aa91a9e0252009caa31a9e04a498c868f0fda1d2c3f7877f088e2b845338ae5146a0aac4178acb0a1244041fd840101460f941f180ff03b6087400940b5891a012a058c849149e4bdc5984097812e036c0b1805d1ac63dec00e88211bc602d4360832b01c602c434940b581b6025c0b18d631ef600744108a211bc6017403894630d1a1fd43e08a4f14aa293417d8a3c81631fbc3bf8de3021d025e06d80b501b614046b180711ef600744108de30ba2025c2b2858f01a21a34088824d0096290c52a80b11491044600e80db1042358c6f180970b1e3dec2b280d10d1a1fbc3bf832b01c6043e02591bb1485025e06d827101b6358c00e88211bc6025c2ee807128c61c9c1958821243e1a4402587ef0fda1dfc85a810e812f14042e8815b012e3ad2087c071237601a49e38bce821b007417284610a6d038633586711849036e0848028808717ec35c402980522e845848029003a1a2c03880f7191a01ec5d084470086038402582750fdd00a600e80db005200944f4801901c21fbc3bf89a5178a3c5c5ea4029804a036c00c868b003a00a40258c010756269422990ab0fda1e2438f8bd48053009406d80290906292a070d1391bb500a606d801f09161aac1f480291822069c0a58399272d036e0618019004a2b6c00e80e100a6030c06d868b004a04340258479170600742268ad7012a39cc56a410d889a29a2070c0530186009456340db804a2b1c6f18019004a2b6c2ed80cb01a729a402540cb803e44b2061c01f29e5030600f92628097007c02594f311ba051a05ec3df040a3c5a057c585003902b62b8801c814719ac9d087ed216a12ac3fb87ab0e961fd436787ef0e8211342c4895d140248c43a684d90bd21abc253833701b604ac1244099803e0e12045c66b235e1fb485a84ab0fee1eac226938b0e9a48c426c85e9095a032c12340898b160072040c1d3234e39ec15692eb27fa357c3a28149047e2f22037c2ad05da0bbc1208145017901862ee85e303e9017e00f837680b70cc400e400f82c617440074055838e3d2c37a4053803e42ea028c0a11999012e0288ac314ea25d4523804b00a628b4011801d1576077c2158c0f16120552029c02314be073c2ec826d1582030451681b9157e17841618617157a05e405681ff0ae61a6c82140518096291c0458abb00a206e455f4051948e012c0458abb016a2b0453a80190182297c33885a300ba3984347404b94ea02cc04d8abf1586014400c804b0181014655d8a750032027c0608abf0cd613d483b8a2c8097049c3f787c5055a4bdc0328abc8093090c15982ec808b007c156868725d60184330402b92ee01a200fc02b07a6007a015c0510056011402494e52526393a024c045003a0dcc00f83d3101a399400f862f00560f4c35383c70c9a194485386bb01c10116022801d29ca012a022c02b0cc6199c0228e5709c2118a022c01f07a6199c00e836f09ba00ac00f86a70ca239941de83d3071e038400f862f0c9a1aea015c01f0d4e199432686630cce194400e804529ca00ac025832b071e0e7c1e984811bde395c72f8de507660dbc1898b890c5e1ae402484d304e6049c9a687ef0dc61ec43ae93d106f9012e117837106da392a015c01f07a60eec01594e5008a007400f86a70cca1934333865124fe012c317835f0d720c7c24080511c9e46cc2698e2b066208842b1404b80be016a015d4e5003a007c01586650cce38e41b680551c6e0c5c1e9804b00a5011600f86630cce0114a898e62808b007400f866706e20db41ba8e511cb239a41cf83bb0f421fe41e98de7008a0e2449c40518cc6199c6f74045808a08941108e0e808b00ac709821d1c49007e00f804529d239140158663105a4732022c0510cca198c0e58045003a00ac33186670d4a0dc41b68e4b073e097c58f4051a9d2014202ac02b06e238d2029c01d0cce378c5fb40519cca0eec00e92bf00bd0116022801d29d2015433283bb03c20d7a022c0510056199435281eb255a0e7c040402b80a600ac93f804480a700ac00e86630cce014c72d836d13b1014e333801d0cc60dd41b7805280bf0dd41b88e52808b00743318667008a117c02dce4f06e6399202ac18b06de07da029c45f1cad0126332866304e60424269402b8cca198ca6b401f8cca198c5c1401d803e007404484fc803f007c044847b00dd007e01582bd003e012463d401f8132007c02d8e5c803f00ac00e801f013631d200fc0550056007c0298c78803f00ac00e805f0136007a02fc0c30039)))) (q (q (ReplayFast.packedGroup 6 0x6c022805d002e009434581270fde1fd4367807500fe0ab4975822d00ca185c9c080cb02160e1c3ad8eff01620054110862881631f1405840cba5d60ab49fe807f00ea006c9c080d30196195416d921f2411034e345822d070e049c3f781d9078a0382065c68b019501fe03c815f003501d600d8f7b003601140188027024e1fb485a807900ea038c81b804b149e295452491c3149900c601880790036058c5964031808a006c00b807f01a62d0c07b80311506224453d40d3803601fc02280f7024e1fbc3e28031055a21d2051c4a3009501fe03c8b2c8063096c0184079905e006e03c801b004a292a03cc079008a006c0128ada80f3006c03c802515a901e600d802500fe01e456b407f80fe124c08d407f80360094563801b014601748d787f70f56009403f80d316122a7a069c0250886135c53c407f894601fa051c05d235e1fd436792870036009456b401b80ba009406080a3003646bc3f787f50fda1e6436780db01a603b49fe8ed1027a012c07d8103250e3672081c797270e178400a40fb80ba46bc3f78799004a366c9c38b091a7903b606080a301b6074c069c053273e020200dc0c1008a009407d80d3005200940298da1009636ec09387ef003603b46a140fb804a011460040d39da2036a051c045004a32ec06080f7024e1fd4367802500ba32d49438cb6808b0064012804500e2028c06987031741034e038804500321a2c58480408147028c022c0711612011405440c58d160412022c12900e2006434582ad29f20bbc0a48103008a0ba488340a3804a03ea00bc0a3018a005c58240c5802e00645774017818a005c99180a31476031e03894270021031600b80a3018a0044156825b1ace031c5bc8687168609bc09b40c7818a004409387f50d9e005c12d801d02c6020c0b48b431465031600b80a316860422051c017243e005c063866b0146012c25180d302c6031404140d38096128c42d85dd287a1b52063c0a3099a031c02584831441031e051943d14d2028a00bc0a3004a049400b8b6f01a60094518801716de048c04181bb00ba4ddc5b4401781461334012868b003201c41fa80db018e358c5b4801700810496a1e80a2824700940608a30821301c451d40cb8b3e2832051c02501462d7c0298afa81474c8c4178a2e813f4ff4245932b030a05ca033cddd009500963458109024e1fbc3bf801d004a01c404f805f01c6378c0258d8b00ce29a45a4806313e100965848024813f00942ed80a3004a014c2ed928d00e204240c880250bb6032c0a087ad138e29cc04f897c8197042409387ef032208040ef8a2f0212049c3f781910402077c5148109024e1fbc3bf80250bb61f9406540ed888609d2062c74d0039009601280c502b2293a062c09f018900be0ad804a804b031401281270fde1ec40c880190a264e8c07c802f018a00940c881270fde1ec49d187c5055a4bdc0ac82e715f900be07180c5004a049c3f690b50fde1f143d88191057a0064076802f09ea4e8c923866b0bc2481417a895117f212740c181c306f21b2c1ee84671ff2012a017c0c5004a00bc4528081149d00be062802f0049032e065804a81db031401281270fde1ec40c894cf274600bc60440c5947e02340768a3f092a144c34580c481db03b40388ba9147e2e640848b9f165a049c156942d0376012a076c5130d16358c020400da5c60d3ca05869b001903ae9cf823e818b04c4020405995b22ffc02980591b3d01fe071804a80b31334068401b87ea005e00a8b0900fe350c2f080170027004c025401780fe350c03484a3002e350404d8c8c802f01745d24015802a2c2469f4015802a4c046489301055a026c6a88127006200643f78d472942354a00acdb72602352a005c67f056e031400a90670016131418b83b08017437c8338015036619fc00580ed0246005c075801b0a460492005cdf309ca062c89590df002a0554011805300b2002c4cd81390eb20c6c0ba4015a0ce19fc00a818d13bd00560bd818b00a6008c14f90df05be06cc0aa8015003905ee86f802303160b7c0d9815520ce19fc87685f102f600744ef91df07b206240c0418d8a8e44aa0c4c8eb04164f6a00ad0df00460b7c8338181002a0b1c0c4859b06b635ea0c5c05300462bba0aac05320ce07ac2928154831319fc89585430a92005ca5741818f3a27320bdc0230cfe0da2026c22b1349007e00f804c81b3007c06c40cf803e033a0bcc01f0345045e00f811682ef007c0e0403f803e00fa0bac01f101505c600f8e6682db007c158416b803e0dfa0b2c01f1325057600f831482b7007ca0b4017803e005a0acc01f11b9055600f90b8829b007c4144147803e4382099c01f05f904c600f88e88257007c3fe4125803e4942072c01f01c9046e00f91548223007c388410f803e48f2086c01f0cc1034600f86f88117489c5e24013803e5002003c01101b61a2c00e80070b1a022c00980d104f9004e34580db012e004c0088007003a0b940458527105e118c29b87df074a3fca068c82f08c5022e34582e5003a03440088453088e378c9898970800f0074003845306b9001e04b801d021e004400981d9012e036c345801d0106001c045882f133e1a4c3f78741021a1fdc3d58069026a1362086c95d1709001e5a1882f05ca0d64085837b000d022e038808b0cd619c45ca408b80e2) (ReplayFast.packedGroup 6 0x167c5b88b830cf100ce03f810b1bde117479b4031811e4bac438824f0472030c9fe94f90d1201fc085803103de13fc660817702f203c46f7845d1e6600cc02a80aa8063023c97581d9018608b401281e70033016400c8b83006100b6061808f004a02440168042806302443e1402d80d600b40184099847a06f2047c0c300e10206012805c80f306147f140759612017604b801781a2005c2e68098802f030c00b4045818601e2020c82f00a636f404e8059000e023c96a80a30f721d244ae80450102025a00ec01d1e19001e020800700a63752020c0f525420e8c04c400781ea06d4003882100b201dc02081a700ea10ac0a64041800e06d40128096800f06d407a80070082014c04b4041836a12440d381671eb2029a003c05d015203d40da807700ea0b940668007080601043b393390b41001e89e81b501ea1fcc32b865f000e05c406b80eb006212bc02140d7825e03d400e8135075d03360da86b505c902a607a81b500ee138403ac49109de416c3ac405d836a069c58480968083010419f8b8280830cfc02c80af01520cfc02c80af004a0102016c02d0535005602e8075002a1c145194075839e1c14518405d819a02bc0e7870515a5015603a8055093e017200ec36b0039018e031801c819b15e400e40cb86e60072063c351003903162be801c816f11941f9404b829e012a058c14b009502ae1f7804a814b122c02540a18912012a040c0b30101024e2ab82c280bf047c02f40878022021a046d2eb024101eea7a802480bf0044618403f8c460952008c0c100be0474008940f01c6358c05080c50d79004600880d7007e1a1c33f802500f500fe35d862f0023452402f808d002200fc3438b7d03ae0ab416a913d05de074c4ff80cd08fa05aa01fc08d229200fc5f08216807f10340464011811a17540ce80110cae1a1c01f4011812617540ce808d2292074435d80110c661cb430c82588127046c046914900be123c38280a107720362046d14900be036c04982f302c602945f9815d0e0a05143e882a90cb20ab417886bb045a17747af8019013a016405881c9011a3f62052c0930baa4a3402f80db01260bcc08d80b9014a058c2ea80b70156452405086bb0d7a1774319814303620bc411683a104be00741b281d90196031c53e409381b6029405b80ab012618cc35d86bf0cb2050c177409381b602dc04980e103aa1d5a070c0db036201e206dc05f1a1a02ec30386bf01c6130a063c0c70f8503360a990b101de0332069c2231dbd0336288810c819728c45bf8adc818f29fc1b78adc818b059435d402580a60092013c5d507420252012c0c5003a009c02c85d500ee118c6f78095018601fc0858063004a371c19881d904fe3c7a062c703018e247c06240c7852e06bc08d40c58236009c97593fd046a4bd404f90f3030a0332001c00329c10166001805880c3000c03040b18006055a054c0031649029e00182448123000c0484077800601da051c00311550276001809c812f000c529408f800641b2046c0030f5101fe001876880fb000c2a9407980062e9a03ac00320c501c60018a8080df000c433406b80062b3a032c00315cd01760018d7880ab000c6d8404580062e4a021c00315d501060018b028063000c55a4029800629aa012c003168d006600c80c300062b8a00cc0031815005e001808d2646016200ac56b00390046343913d13fe452415682ef04f2046c79e810102da054a007c5d706760462003c3e90095000e0078007002a01c424c81310032000c34580c70022010403592ea802b003c00a80db284e005406d82ad001e02cc3458003002e19546b38c3c802f003c00a80db01661a2c02085c90006167400b85c1048205f200bc007001e005406d80b30d1601042e4809903d653e415680030b3a005c00e858d004a17742fe806f18ae382c2698ba501f2405200ad323000f00a400380030d16005406b859e802b00a44178017003a16340078029061e01c400181fb0fde1dfc6f180070b9e14043938c1d06561a2c00a8459058a4272014c0250052003c01280b314f100566ae83fb00960f741e74007947e003c00380b3012d001e52880a914aa188c001800f004a292c4178501149a29241ea80a32475000e0128007000600a2002c507125e08443068d8080070ab40078507000a1a2408681270fde1e640c88007004a1a2c0228a070006342c02180150082168400c84c108c2428a00ac04b07ba537c3924003808a003c2838689021a0f7409387ef0f32001c0128071002a17e4392800306f200c4025404587a600560078005000e1a2c0598040800b003c00a80048063134c2354005801e497c2838689021a0f7409387ef0f32001c345800500620fb468584970266012c02281170406010c04794df2531010e003800f004a1a2c24e84d30086168419e404584760f5c19040318a0e1a2408683dd024e39cc01280710096134c8cc401b8a0e01f405380b7046e0b8a00ac5070d1242f4086400780ca001a007c01b001e0194022400f80360054007849900f253bc0e9400f808a0054018801b0d16015497593fd02a2017400780c480bb213c19381c7239200cc2ec80270b3e04fa02ac045002a01e400d868b25d653e402a823911c6083ca054055808a005400d82ad25d64ff4829920905b6195402a92e2808b004400ac00700f2)) (q (ReplayFast.packedGroup 6 0x4e00080630026014c00280c11351004e00180c3241e001442a8e908017000c00782dd0dbd001e00182970046003c34d800105ba2a2c160400180060014041920f0006001404181cf146228840048a29000a020c14b807b0012039c08580270736016c0008f03269a032401a86ea800b000c0048277105e000c0298007000a07ac0058089002e004c02640178012022a005c00500122bca002c00b01fa0014003801c800b000c005800f01fa0d74004800701fe188c011869b05ba1a642ed80c3126a00ac40b8199016a0f8400b93df0afe21ec6ba801f12fa012411e80310036001457b89d3263e170c04690c707820c041cb84a302de4ebc7de878f1d75007e001835d03be008c215805b0665005e001800f05ba0024061819905560d740dc809312fa29dc4bd85730cf64ee2009c0030046003c34d82dd00123bb40858913034e3292005c01f0042004c031800329de005c00580c3037202d40498a3527320f845198e030ef9002e00185d9004610ac0058053005e0f8489780930efa1e1c5b087490049002e0018023001e1a6ca7785d905ba28bc049800b01420ed426d8b8f146628ec51582a30051005e001800f05ba030c5114013803e030c010801f0006008c215801312b21dfc3d387830d9e014c0a380b50006008c2158063145e28c406284d909a2189c3158197032a128400b401387c2004a010c01f01860082012c0030046003c34d895d244a363a010c003001e0d7416e80230d3610ac004810b12d60aac4d38979012601b453b897b0ae63bf200fc0030046003c16e842b003e00841ae896913320aac4d39323134900860018023001e002c16e86990012018c5108af515da2c140d38495017a011427880b102ce0394a5c401f803a03440318a20803b03444b4400f8006026c0078025001200746ba80e7000e06640108084803b007c00e80250012042c00792b11e1a031c5194021801e009410f803e803b0074012803a803f000c012800f00c6026c0c78a7700410076012800f1466009400e808301be288200ec0250012039c085800f007a188c0568f130b36288451d80bf0bc63c52007c003253a003c01c8082801f000c9d88565004a0024007801d005a007c514402d801e00945108053145d0076001800f1a420094518400f801e000c04d81df1a4200940048a9f14c62abc0198978801f000c9d88565004610ac020802d001e080400e402d805a003e00180412762348401e80250012042c77181eb29aa003c2a38063037e3c5448e8a10805b000c020809b004a008c2158009005a1edc3dc87850e92257415d864907f900b600180411a420094011842b001200b4034810b1dc6014c0f54041804a0024003802b0082000c00493b10aca34840128043008e007c54c404780124f7a021c00327621594011842b094e0a92020c003276215946908009007a009456d801f155100fe0f18216807b00240284039804a00de031897e804b4c4c068401f8006008c215805b122a00763d385c480330e741cd8094802b089c069400d800602240578141039e4f7a004c161000606d40068067002a06a401180090d36009400c801f21e623b427c80d5039e18d431d8497126a20cc0d681eb263a044c0c382171aaa007200fc0030046002434d80250ac24c042cd40158006008c004869503b900360018019036a00fc00180230012009400c8409035600344898215002a4f942cd40158006008c34d8019039e18ec7a681eb1aaa0d7444b8038801b000c01180090812043c0018023080a002401286950b3600340db801e8013000c0119449003206d401e86570caa19fc34086990012005435480a5081214a4619818f035207ac7e8801d86ba007496f80f909462fba00ac41300e606ac3e78015042a14b47e88036807b125c0018019036a00f401fcd6309f100f600181b5247200f46b188c5061100f60019449007e02ec1dd83bf007a157400181b5003243cc2eb8d63028e507c0f588971fca0d74041826b194900fe48994a7082500f600182170222196c8934015802a000a00cc019000500ce0018115004610ac07e89010e164b4c09d402d80ae269a014c0c7095e04ba00bc269048d000e03a8003002e01fa001c033007a017400180170052011c035806f008200b4021823d0b9e01840278295007e06fc599809905e2097409e804b03b21e5c39f895c809f0174023802d047a026490a404780a60172020c03d01020102022c433103e1c7a020c01700c900f602280708067005c04b807100a2000c17240318b9e021c01e8094804b164c01181b50d36125c49a8b810616034427c401d9eaa04b47714019836a0342007c01d1e15000e04d801727fa02cc0198689008e000c01886bd0d763cf406740038136005c019805f00264bac02080b3008e08b401280031982003c05b400380b2000c00c40418136005c059804700661a2402f801302164ff401282ad01d203c416d812b0081011e04d8017002602cc97593fd00aa1414083817f008e3f8c03c804f01720374184824b0751015605980330d124ff47ac809b002e01f402f8013004a4bac0478ceb019e010602981a900aa010403b408f830a0c24125928c80fb026c019825b002e4bac127809f0129010604880f28067026c01292eb046a02cc157807d0c2e005c00980410066081c0d480550caa) (q (ReplayFast.packedGroup 3 0x4c085800100461a6c16e842b002a001400b801107a6501c03d8297000e01a42ee800b1de206643d68677016a391c14540058006005400780090026042c000800500461a6c00d81cf280e0a5c003801900163bc49ef80ff001a03f402d9039135e415200dc001000a004c01b40158006004c0028015039e294200bc0090026001455240158026000444580150196000c00781eb0012004c08580230d36007200ac003001e07ac00480130216008c34d801700364b6400a801d9baa3bb200ac003001e0024009810b00020b74006801504524494770401b8006003c004801302160004011869b1dce00348044017912e) (ReplayFast.packedGroup 1 0xc061800500c60002001c00300c6001a002c00301860012000c00112d9001e000899a800b0004512400395de0006001800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33564 : (runProg 6 (evenMask 217) (s33564,get4 s33564 0) p33564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h95 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33564 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R Z7529 u28 28),(R u1 Z4 1)⟩,⟨Z928,(R Z4879 u76 76),Z928,Z928⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5302 u22 22),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2856,Z6246,Z2856,Z2856⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4162 u84 84),(R Z7768 u28 28),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),(R (R Z4989 u14 14) u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),(R (R Z5594 u32 32) u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4570,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1649,(R (R Z5070 u22 22) u84 84),Z1649,Z1649⟩,⟨(R u121 Z2538 121),(R Z5693 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3424,(R Z7118 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4749 u14 14) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1899 102),(R (R Z5209 u22 22) u32 32),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2680,Z5820,Z2680,Z2680⟩,⟨Z3710,(R Z7255 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),Z7586,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2207,(R Z5439 u32 32),Z2207,Z2207⟩,⟨Z2877,Z6394,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z318 71),(R Z4235 u22 22),Z7838,(R u71 Z318 71)⟩,⟨(R Z1231 u84 84),(R Z5016 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2403,(R Z5625 u32 32),Z2403,Z2403⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4619 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5123 u32 32) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5757 u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3500,Z7149,Z3500,Z3500⟩⟩,⟨⟨Z787,(R (R (R Z4775 u22 22) u76 76) u107 107),Z787,Z787⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5241 u22 22) u32 32),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2718 u84 84) u100 100),Z5842,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3754,Z7370,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4055 u14 14) u22 22),Z7628,(R u1 Z42 1)⟩,⟨(R u93 Z1064 93),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2253,Z5471,Z2253,Z2253⟩,⟨(R u57 Z2940 57),(R Z6542 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4350,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1363 u28 28),(R Z5033 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2448 u107 107),(R Z5647 u32 32),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R Z625 u29 29),Z4675,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1756 102),(R Z5150 u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2637,Z5777,Z2637,Z2637⟩,⟨Z3564,Z7188,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R Z4812 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2016 71),(R Z5269 u22 22),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2767 u125 125),Z5866,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3789,Z7436,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4107 u14 14),(R (R Z7739 u28 28) u95 95),(R u4 Z160 4)⟩,⟨Z1129,(R Z4959 u14 14),Z1129,Z1129⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5492,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6666,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4486 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5051 u14 14),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2485 104),(R (R Z5675 u100 100) u107 107),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨Z691,Z4723,Z691,Z691⟩,⟨(R Z1814 u100 100),(R Z5173 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2664,(R Z5795 u107 107),Z2664,Z2664⟩,⟨Z3635,Z7213,Z3635,Z3635⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4847 u76 76) u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u57 Z2089 57),(R Z5285 u22 22),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2827,Z6074,Z2827,Z2827⟩,⟨Z3833,Z7472,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,Z7544,(R u1 Z12 1)⟩,⟨(R Z943 u3 3),(R Z4885 u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2175,(R Z5307 u22 22),Z2175,Z2175⟩,⟨Z2862,(R Z6310 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u102 Z288 102),(R Z4180 u84 84),(R Z7778 u95 95),(R u102 Z288 102)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4994 u14 14) u100 100),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u126 Z2377 126),(R Z5609 u32 32),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z3059 121),Z6898,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4587,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5090 u84 84) u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2547 121),(R Z5697 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3430,Z7126,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1905 102),(R Z5214 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2684,Z5830,Z2684,Z2684⟩,⟨Z3716,Z7269,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u76 76),(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z4911 u14 14) u84 84),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2213,(R (R Z5445 u100 100) u107 107),Z2213,Z2213⟩,⟨(R (R Z2900 u54 54) u64 64),Z6422,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4247 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5020 u14 14),Z1235,Z1235⟩,⟨Z2408,(R Z5630 u32 32),Z2408,Z2408⟩,⟨(R u126 Z3207 126),(R Z6999 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4631,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1706,(R (R Z5128 u84 84) u100 100),Z1706,Z1706⟩,⟨Z2607,Z5763,Z2607,Z2607⟩,⟨Z3506,Z7154,Z3506,Z3506⟩⟩,⟨⟨Z804,(R (R Z4781 u22 22) u76 76),Z804,Z804⟩,⟨(R u102 Z1975 102),(R (R Z5246 u22 22) u32 32),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2738,Z5848,Z2738,Z2738⟩,⟨Z3760,(R Z7402 u95 95),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4074 u14 14) u100 100),(R Z7689 u28 28),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z4930 u14 14) u22 22),Z1105,Z1105⟩,⟨Z2257,(R Z5475 u107 107),Z2257,Z2257⟩,⟨(R u57 Z2947 57),(R Z6594 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4434 u32 32) u107 107),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1370,(R Z5037 u14 14),Z1370,Z1370⟩,⟨(R Z2452 u107 107),(R Z5652 u32 32),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3322,Z7049,Z3322,Z3322⟩⟩,⟨⟨(R u93 Z631 93),Z4691,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1765,(R Z5156 u84 84),Z1765,Z1765⟩,⟨Z2646,Z5782,Z2646,Z2646⟩,⟨Z3570,Z7195,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4832 u32 32) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2022 71),(R Z5273 u22 22),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2800 126),Z5871,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3806,(R Z7449 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4118 u14 14),(R Z7746 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1139 7),(R Z4963 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,Z5501,Z2310,Z2310⟩,⟨Z3018,Z6702,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4495 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5055 u14 14),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2493,(R (R Z5679 u100 100) u107 107),Z2493,Z2493⟩,⟨Z3376,Z7091,Z3376,Z3376⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1820,(R Z5179 u84 84),Z1820,Z1820⟩,⟨Z2668,(R Z5800 u107 107),Z2668,Z2668⟩,⟨Z3645,Z7219,Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4862 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z5289 u22 22),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2834,Z6094,Z2834,Z2834⟩,⟨Z3840,Z7494,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),Z7562,(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z4890 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2185,(R Z5311 u22 22),Z2185,Z2185⟩,⟨Z2866,Z6354,Z2866,Z2866⟩⟩,⟨⟨(R u102 Z293 102),(R Z4194 u22 22),Z7804,(R u102 Z293 102)⟩,⟨Z1212,(R (R Z4998 u14 14) u100 100),Z1212,Z1212⟩,⟨(R u126 Z2386 126),(R Z5614 u32 32),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6909,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4599 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R Z5098 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z5701 u100 100),Z2556,Z2556⟩,⟨Z3446,(R Z7134 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4764 u76 76) u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5219 u22 22),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2694,Z5834,Z2694,Z2694⟩,⟨Z3724,Z7275,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4031 u76 76),(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨(R Z1046 u22 22),(R (R Z4915 u14 14) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2245,(R Z5450 u100 100),Z2245,Z2245⟩,⟨Z2911,Z6462,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z327 71),(R Z4322 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5025 u14 14) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2425,(R Z5636 u32 32),Z2425,Z2425⟩,⟨(R (R Z3232 u61 61) u64 64),Z7018,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z553,Z4647,Z553,Z553⟩,⟨Z1726,(R (R Z5132 u84 84) u100 100),Z1726,Z1726⟩,⟨Z2612,Z5767,Z2612,Z2612⟩,⟨Z3521,Z7160,Z3521,Z3521⟩⟩,⟨⟨Z808,(R (R Z4801 u76 76) u100 100),Z808,Z808⟩,⟨(R u7 Z1993 7),(R (R Z5251 u22 22) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5852,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,Z7410,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4086 u14 14) u107 107),Z7705,(R u65 Z71 65)⟩,⟨Z1114,(R (R Z4934 u14 14) u22 22),Z1114,Z1114⟩,⟨Z2261,(R Z5480 u107 107),Z2261,Z2261⟩,⟨(R u121 Z2952 121),Z6618,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4447 u32 32),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1381,(R Z5041 u14 14),Z1381,Z1381⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5667 u100 100),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3337,Z7065,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z644 93),Z4703,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1773,(R (R Z5162 u84 84) u107 107),Z1773,Z1773⟩,⟨Z2655,Z5786,Z2655,Z2655⟩,⟨Z3608,Z7202,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4839 u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2064 104),(R (R Z5277 u22 22) u107 107),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z2809 126),Z6038,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3824,(R Z7459 u95 95),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4130 u84 84),(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4981 u14 14) u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5506,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3022 57),Z6885,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4508 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R Z5061 u22 22) u84 84) u100 100),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2507,(R Z5683 u100 100),Z2507,Z2507⟩,⟨Z3384,Z7096,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4741 u14 14) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1833 4),(R Z5184 u84 84),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,(R Z5809 u107 107),Z2672,Z2672⟩,⟨Z3656,Z7240,Z3656,Z3656⟩⟩,⟨⟨(R Z915 u90 90),(R Z4867 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2128 121),(R Z5293 u22 22),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2848,(R Z6130 u28 28),Z2848,Z2848⟩,⟨Z3860,Z7508,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u76 76) u84 84),(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨Z969,(R Z4899 u76 76),Z969,Z969⟩,⟨Z2196,(R (R Z5434 u32 32) u107 107),Z2196,Z2196⟩,⟨Z2873,Z6370,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z306 7),(R Z4215 u22 22),Z7819,(R u7 Z306 7)⟩,⟨Z1224,(R (R Z5012 u14 14) u107 107),Z1224,Z1224⟩,⟨(R u126 Z2393 126),(R (R Z5619 u32 32) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3107,Z6931,Z3107,Z3107⟩⟩,⟨⟨(R Z515 u3 3),(R Z4611 u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u65 Z1692 65),(R (R Z5117 u32 32) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5705 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3471,(R Z7141 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4769 u22 22) u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u102 Z1960 102),(R (R Z5237 u22 22) u32 32),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2714 u84 84),Z5838,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3735,Z7290,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4043 u76 76),Z7610,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u93 Z1054 93),(R (R Z4919 u14 14) u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2249,Z5467,Z2249,Z2249⟩,⟨(R u104 Z2920 104),Z6518,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z331 71),Z4338,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5029 u14 14),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2435,(R Z5641 u32 32),Z2435,Z2435⟩,⟨(R (R Z3258 u125 125) u128 128),Z7032,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4666,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u102 Z1743 102),(R (R Z5136 u84 84) u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2623,Z5772,Z2623,Z2623⟩,⟨Z3546,Z7170,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z4808 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5255 u22 22) u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2758,Z5858,Z2758,Z2758⟩,⟨Z3783,Z7416,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4095 u14 14),Z7716,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4954 u14 14) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5486,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z6642,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4467 u32 32),Z387,Z387⟩,⟨Z1391,(R Z5045 u14 14),Z1391,Z1391⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5671 u100 100),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨Z682,Z4714,Z682,Z682⟩,⟨(R Z1789 u3 3),(R Z5169 u84 84),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2660,(R Z5790 u107 107),Z2660,Z2660⟩,⟨Z3612,Z7207,Z3612,Z3612⟩⟩,⟨⟨Z864,(R (R Z4843 u76 76) u100 100),Z864,Z864⟩,⟨(R u104 Z2076 104),(R (R Z5281 u22 22) u107 107),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z2816 126),Z6054,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3828,Z7466,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4142 u84 84) u100 100),(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4985 u14 14) u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2330,(R (R Z5590 u32 32) u100 100),Z2330,Z2330⟩,⟨(R u57 Z3032 57),Z6889,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4555 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1575 u29 29) u32 32),(R (R Z5066 u22 22) u84 84),(R (R Z1575 u29 29) u32 32),(R (R Z1575 u29 29) u32 32)⟩,⟨(R u57 Z2516 57),(R Z5688 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3390,Z7103,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4745 u14 14) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z5189 u84 84),Z1871,Z1871⟩,⟨Z2676,(R Z5816 u107 107),Z2676,Z2676⟩,⟨Z3668,(R Z7249 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z921,(R (R Z4871 u76 76) u107 107),Z921,Z921⟩,⟨Z2151,(R Z5297 u22 22),Z2151,Z2151⟩,⟨Z2852,Z6158,Z2852,Z2852⟩,⟨Z3864,Z7520,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7535 u95 95),(R u1 Z5 1)⟩,⟨(R Z938 u3 3),(R Z4881 u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2164,(R Z5304 u22 22),Z2164,Z2164⟩,⟨Z2858,(R Z6254 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4163 u84 84),(R Z7769 u95 95),(R (R Z269 u14 14) u38 38)⟩,⟨Z1182,(R (R Z4990 u14 14) u32 32),Z1182,Z1182⟩,⟨(R Z2344 u125 125),(R (R Z5595 u32 32) u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 Z3048 121),Z6894,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4571,Z473,Z473⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5071 u22 22) u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u121 Z2541 121),(R Z5694 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3425,Z7120,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4750 u14 14) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1900 102),(R (R Z5210 u22 22) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2681,Z5821,Z2681,Z2681⟩,⟨Z3712,Z7265,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4011 u76 76),(R (R Z7588 u28 28) u95 95),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R Z4906 u14 14) u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2209,(R Z5440 u32 32),Z2209,Z2209⟩,⟨Z2878,Z6398,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4239 u22 22),Z7849,(R u71 Z319 71)⟩,⟨Z1232,(R Z5017 u14 14),Z1232,Z1232⟩,⟨Z2404,(R Z5626 u32 32),Z2404,Z2404⟩,⟨(R Z3123 u128 128),Z6964,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4623,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R (R Z5124 u32 32) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z5758 u107 107),Z2589,Z2589⟩,⟨Z3501,Z7150,Z3501,Z3501⟩⟩,⟨⟨Z794,(R (R Z4777 u22 22) u76 76),Z794,Z794⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5243 u22 22) u32 32),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2719,Z5844,Z2719,Z2719⟩,⟨Z3756,Z7398,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u14 14),Z7632,(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),(R (R Z4927 u14 14) u22 22),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2254,Z5472,Z2254,Z2254⟩,⟨(R u57 Z2941 57),(R Z6554 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4362,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z5034 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2449 u107 107),(R Z5648 u32 32),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3318,(R Z7043 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z626,Z4679,Z626,Z626⟩,⟨(R u102 Z1757 102),(R Z5151 u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2640,Z5778,Z2640,Z2640⟩,⟨Z3566,Z7189,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2018 71),(R Z5270 u22 22),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2769 u125 125),Z5868,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3801,Z7437,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4111 u14 14),(R Z7741 u28 28),(R u4 Z161 4)⟩,⟨(R u7 Z1132 7),(R Z4960 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5493,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6690,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4490 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5052 u14 14),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2487,(R (R Z5676 u100 100) u107 107),Z2487,Z2487⟩,⟨Z3372,(R Z7085 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z693,Z4730,Z693,Z693⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5175 u84 84),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2665,(R Z5796 u107 107),Z2665,Z2665⟩,⟨Z3641,Z7214,Z3641,Z3641⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4848 u76 76) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u57 Z2091 57),(R Z5286 u22 22),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2830,Z6078,Z2830,Z2830⟩,⟨Z3835,Z7483,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,Z7548,(R u1 Z13 1)⟩,⟨Z954,(R Z4887 u76 76),Z954,Z954⟩,⟨Z2177,(R Z5308 u22 22),Z2177,Z2177⟩,⟨Z2863,Z6322,Z2863,Z2863⟩⟩,⟨⟨(R u102 Z289 102),(R Z4182 u84 84),Z7799,(R u102 Z289 102)⟩,⟨(R Z1207 u32 32),(R (R Z4995 u14 14) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u126 Z2380 126),(R Z5610 u32 32),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3071,Z6899,Z3071,Z3071⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4590 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5092 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z5698 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3433,(R Z7129 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4758 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,(R Z5215 u22 22),Z1914,Z1914⟩,⟨Z2685,Z5831,Z2685,Z2685⟩,⟨Z3718,Z7270,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4023 u76 76),(R Z7593 u28 28),(R u65 Z30 65)⟩,⟨(R Z992 u28 28),(R (R (R Z4912 u14 14) u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2242,(R Z5447 u100 100),Z2242,Z2242⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6434,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4248 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5021 u14 14) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2409,(R Z5631 u32 32),Z2409,Z2409⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7009,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨Z1712,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1712,Z1712⟩,⟨Z2608,Z5764,Z2608,Z2608⟩,⟨Z3510,Z7155,Z3510,Z3510⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4782 u22 22) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1977,(R (R Z5248 u22 22) u100 100),Z1977,Z1977⟩,⟨(R (R Z2740 u54 54) u61 61),Z5849,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3762,Z7404,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u14 14),(R Z7690 u28 28),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z4931 u14 14) u22 22),Z1106,Z1106⟩,⟨Z2258,(R Z5476 u107 107),Z2258,Z2258⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6602,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4435 u32 32) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z5038 u14 14),Z1375,Z1375⟩,⟨(R Z2453 u107 107),(R (R Z5663 u100 100) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3323,Z7050,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z635 93),Z4695,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1767,(R (R Z5157 u84 84) u107 107),Z1767,Z1767⟩,⟨Z2648,Z5783,Z2648,Z2648⟩,⟨Z3572,Z7198,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4834 u32 32) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),(R Z5274 u22 22),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2803 126),Z5872,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3808,(R Z7450 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4119 u14 14),(R Z7747 u28 28),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u7 Z1141 7),(R Z4964 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5502,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3019 57),Z6706,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1490 93),(R Z5056 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2495 104),(R Z5680 u100 100),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3378,Z7092,Z3378,Z3378⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4736 u14 14) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u4 Z1822 4),(R Z5180 u84 84),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R Z5802 u107 107),Z2669,Z2669⟩,⟨Z3647,Z7220,Z3647,Z3647⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4864 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z5290 u22 22),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2836,Z6098,Z2836,Z2836⟩,⟨Z3854,Z7497,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3974 u14 14) u76 76),Z7563,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z4891 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2187,(R Z5312 u22 22),Z2187,Z2187⟩,⟨Z2868,Z6358,Z2868,Z2868⟩⟩,⟨⟨Z294,(R (R Z4203 u22 22) u32 32),Z7812,Z294⟩,⟨Z1217,(R (R Z4999 u14 14) u100 100),Z1217,Z1217⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5615 u32 32),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6910,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4602 u107 107),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z5099 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5702 u100 100),Z2560,Z2560⟩,⟨Z3447,(R Z7135 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z758,(R (R Z4765 u76 76) u84 84),Z758,Z758⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5220 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2697,Z5835,Z2697,Z2697⟩,⟨Z3725,Z7276,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u76 76),Z7605,(R u65 Z34 65)⟩,⟨(R Z1049 u29 29),(R (R Z4916 u14 14) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2246,(R Z5451 u100 100),Z2246,Z2246⟩,⟨(R u104 Z2914 104),Z6486,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4330,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5026 u14 14) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2429,(R Z5637 u32 32),Z2429,Z2429⟩,⟨(R (R Z3233 u61 61) u64 64),Z7019,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4654,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1727,(R (R Z5133 u84 84) u100 100),Z1727,Z1727⟩,⟨Z2613,Z5768,Z2613,Z2613⟩,⟨Z3522,Z7167,Z3522,Z3522⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4804 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1995 7),(R (R Z5252 u22 22) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2749,Z5854,Z2749,Z2749⟩,⟨Z3778,Z7412,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4087 u14 14) u107 107),Z7708,(R Z87 u68 68)⟩,⟨Z1115,(R (R Z4935 u14 14) u22 22),Z1115,Z1115⟩,⟨Z2262,Z5481,Z2262,Z2262⟩,⟨(R u121 Z2953 121),Z6622,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4455 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,(R Z5042 u14 14),Z1387,Z1387⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5668 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3339,(R Z7072 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z647,Z4704,Z647,Z647⟩,⟨Z1779,(R (R Z5163 u84 84) u107 107),Z1779,Z1779⟩,⟨Z2657,Z5787,Z2657,Z2657⟩,⟨Z3609,Z7204,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5278 u22 22) u107 107),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6042,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3825,Z7461,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4131 u84 84),(R Z7752 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2321 u61 61),Z5507,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3029 57),Z6886,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R Z4510 u100 100),Z436,Z436⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5063 u22 22) u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z5685 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3385,(R Z7097 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1834 4),(R Z5185 u84 84),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,(R Z5810 u107 107),Z2673,Z2673⟩,⟨Z3661,Z7241,Z3661,Z3661⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4868 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2131 u107 107),(R Z5294 u22 22),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2849,(R Z6134 u95 95),Z2849,Z2849⟩,⟨Z3861,(R Z7512 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u76 76),(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨Z971,(R Z4901 u76 76),Z971,Z971⟩,⟨Z2198,(R Z5435 u32 32),Z2198,Z2198⟩,⟨Z2874,Z6374,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z315 7),(R Z4223 u22 22),Z7827,(R u7 Z315 7)⟩,⟨Z1228,(R Z5013 u14 14),Z1228,Z1228⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z5621 u32 32) u107 107),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3117,Z6939,Z3117,Z3117⟩⟩,⟨⟨(R Z518 u3 3),(R Z4612 u107 107),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u65 Z1694 65),(R (R Z5119 u32 32) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5706 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4771 u22 22) u32 32) u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2715 u84 84) u100 100),Z5839,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3737,Z7291,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4044 u76 76),Z7614,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1056,(R (R Z4920 u14 14) u84 84),Z1056,Z1056⟩,⟨Z2250,Z5468,Z2250,Z2250⟩,⟨(R u104 Z2923 104),Z6526,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z332 71),Z4342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5030 u14 14),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2437,(R Z5642 u32 32),Z2437,Z2437⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7034,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),Z4667,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u102 Z1744 102),(R (R Z5137 u84 84) u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2629,Z5773,Z2629,Z2629⟩,⟨Z3547,Z7171,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),(R Z4809 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5256 u22 22) u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2761,Z5859,Z2761,Z2761⟩,⟨Z3784,Z7419,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4098 u14 14),Z7727,(R u4 Z155 4)⟩,⟨(R Z1126 u94 94),(R Z4956 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5488,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z2961 121),Z6646,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u95 95),(R Z5046 u14 14),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2481,(R (R Z5672 u100 100) u107 107),Z2481,Z2481⟩,⟨Z3353,Z7079,Z3353,Z3353⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨(R Z1790 u3 3),(R Z5170 u84 84),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2661,(R Z5791 u107 107),Z2661,Z2661⟩,⟨Z3613,Z7208,Z3613,Z3613⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4844 u76 76) u100 100),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5282 u22 22) u107 107),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6062 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3829,Z7468,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4150 u84 84),(R Z7764 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z4986 u14 14) u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,(R (R Z5591 u32 32) u100 100),Z2332,Z2332⟩,⟨(R u57 Z3033 57),Z6890,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z454 26),Z4560,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5067 u22 22) u84 84),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u57 Z2518 57),(R Z5689 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3413,Z7104,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4746 u14 14) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1893 u38 38),(R Z5190 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2677,Z5817,Z2677,Z2677⟩,⟨Z3670,(R Z7250 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z922,(R (R Z4874 u76 76) u107 107),Z922,Z922⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5299 u22 22),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2853,(R Z6194 u28 28),Z2853,Z2853⟩,⟨Z3866,(R Z7523 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7539,(R u1 Z6 1)⟩,⟨(R Z940 u3 3),(R Z4882 u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2166,(R Z5305 u22 22),Z2166,Z2166⟩,⟨Z2859,Z6270,Z2859,Z2859⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4167 u84 84),(R Z7772 u95 95),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4992 u14 14) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2345 u125 125),(R (R Z5596 u32 32) u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u121 Z3055 121),Z6895,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,Z4575,Z484,Z484⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5072 u22 22) u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5695 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3427,Z7121,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1902 102),(R Z5212 u22 22),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2682,Z5822,Z2682,Z2682⟩,⟨Z3713,Z7266,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4014 u76 76) u107 107),(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2210,(R Z5442 u32 32),Z2210,Z2210⟩,⟨Z2885,Z6406,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z320 71),(R Z4240 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1233 u84 84),(R Z5018 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2406,(R Z5628 u32 32),Z2406,Z2406⟩,⟨(R u126 Z3204 126),Z6985,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4627,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z5125 u32 32) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,(R Z5759 u107 107),Z2599,Z2599⟩,⟨Z3503,Z7151,Z3503,Z3503⟩⟩,⟨⟨Z798,(R (R Z4778 u22 22) u76 76),Z798,Z798⟩,⟨(R u102 Z1968 102),(R (R Z5244 u22 22) u32 32),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2731,Z5845,Z2731,Z2731⟩,⟨Z3758,Z7400,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u14 14),(R Z7645 u28 28),(R u1 Z45 1)⟩,⟨Z1072,(R (R (R Z4928 u14 14) u22 22) u107 107),Z1072,Z1072⟩,⟨Z2255,(R Z5473 u107 107),Z2255,Z2255⟩,⟨(R u57 Z2945 57),(R Z6562 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4422 u32 32) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5035 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2450 u107 107),(R Z5649 u32 32),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z628 93),Z4683,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1758,(R Z5154 u84 84),Z1758,Z1758⟩,⟨Z2643,Z5779,Z2643,Z2643⟩,⟨Z3568,(R Z7192 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4828 u32 32) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R Z5271 u22 22),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2770 u125 125),Z5869,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3803,(R Z7445 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4115 u14 14),(R Z7744 u28 28),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u7 Z1135 7),(R Z4961 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,Z5497,Z2295,Z2295⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6694,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4492 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5053 u14 14),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2489 104),(R (R Z5677 u100 100) u107 107),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3373,(R Z7086 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R Z699 u94 94),Z4731,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5176 u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2666,(R Z5797 u107 107),Z2666,Z2666⟩,⟨Z3642,Z7216,Z3642,Z3642⟩⟩,⟨⟨Z897,(R (R Z4859 u76 76) u107 107),Z897,Z897⟩,⟨(R u57 Z2093 57),(R Z5287 u22 22),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2832,Z6086,Z2832,Z2832⟩,⟨Z3837,Z7490,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3895 u76 76),Z7550,(R u1 Z14 1)⟩,⟨Z956,(R Z4888 u76 76),Z956,Z956⟩,⟨Z2180,(R Z5309 u22 22),Z2180,Z2180⟩,⟨Z2864,Z6342,Z2864,Z2864⟩⟩,⟨⟨(R u102 Z291 102),(R Z4183 u84 84),Z7800,(R u102 Z291 102)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4996 u14 14) u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5611 u32 32),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6900,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4594 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,(R Z5095 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z5699 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3441,(R Z7130 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4761 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1923,(R Z5216 u22 22),Z1923,Z1923⟩,⟨Z2686,Z5832,Z2686,Z2686⟩,⟨Z3719,Z7272,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u76 76),(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4913 u14 14) u84 84),Z1023,Z1023⟩,⟨Z2243,(R Z5448 u100 100),Z2243,Z2243⟩,⟨Z2908,Z6442,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z325 71),(R Z4251 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5022 u14 14) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2411,(R Z5632 u32 32),Z2411,Z2411⟩,⟨Z3211,Z7012,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z548 4),Z4643,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1714,(R (R Z5130 u84 84) u100 100),Z1714,Z1714⟩,⟨Z2610,Z5765,Z2610,Z2610⟩,⟨Z3517,Z7156,Z3517,Z3517⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4783 u22 22) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1990 7),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5850,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3763,Z7407,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4083 u14 14),(R Z7693 u28 28),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4932 u14 14) u22 22),Z1108,Z1108⟩,⟨Z2259,(R Z5478 u107 107),Z2259,Z2259⟩,⟨(R u121 Z2949 121),Z6606,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4439 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R Z5039 u14 14),Z1376,Z1376⟩,⟨Z2454,(R Z5665 u100 100),Z2454,Z2454⟩,⟨Z3326,Z7051,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z637 93),Z4699,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1770,(R (R Z5159 u84 84) u107 107),Z1770,Z1770⟩,⟨Z2649,Z5784,Z2649,Z2649⟩,⟨Z3579,Z7199,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4835 u32 32) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5275 u22 22),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6030,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3818,(R Z7451 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4123 u22 22) u84 84),(R Z7748 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u7 Z1143 7),(R Z4965 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5503,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3020 57),Z6710,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4502 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5058 u22 22) u84 84),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R u104 Z2498 104),(R Z5681 u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3380,Z7093,Z3380,Z3380⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4738 u14 14) u32 32) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u4 Z1827 4),(R Z5181 u84 84),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R Z5806 u107 107),Z2670,Z2670⟩,⟨Z3649,Z7223,Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R Z4865 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5291 u22 22),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2838,Z6114,Z2838,Z2838⟩,⟨Z3858,Z7499,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z3975 u14 14) u76 76),Z7564,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z967 u84 84),(R Z4892 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2188,(R (R Z5431 u32 32) u100 100),Z2188,Z2188⟩,⟨Z2869,(R Z6362 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4206 u22 22) u100 100),Z7813,(R u7 Z304 7)⟩,⟨Z1222,(R (R Z5000 u14 14) u100 100),Z1222,Z1222⟩,⟨(R u126 Z2390 126),(R Z5616 u32 32),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3105,Z6913,Z3105,Z3105⟩⟩,⟨⟨Z503,(R Z4603 u107 107),Z503,Z503⟩,⟨(R u1 Z1675 1),(R Z5101 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,(R Z5703 u100 100),Z2570,Z2570⟩,⟨Z3469,(R Z7136 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z765,(R (R Z4766 u76 76) u84 84),Z765,Z765⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5221 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2703,Z5836,Z2703,Z2703⟩,⟨Z3729,Z7287,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R Z4039 u76 76),Z7608,Z35⟩,⟨(R u93 Z1051 93),(R (R Z4917 u14 14) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2247,(R Z5453 u100 100),Z2247,Z2247⟩,⟨(R u104 Z2916 104),Z6502,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4334 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5027 u14 14) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2430,(R Z5639 u32 32),Z2430,Z2430⟩,⟨(R (R Z3234 u61 61) u64 64),Z7020,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4655,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1734 u38 38),(R (R Z5134 u84 84) u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2619,Z5770,Z2619,Z2619⟩,⟨Z3524,Z7168,Z3524,Z3524⟩⟩,⟨⟨(R Z810 u76 76),(R Z4806 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1996 7),(R (R Z5253 u22 22) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2755,Z5855,Z2755,Z2755⟩,⟨Z3780,(R Z7413 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4090 u14 14),Z7710,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R (R Z4936 u14 14) u22 22),Z1118,Z1118⟩,⟨Z2264,Z5482,Z2264,Z2264⟩,⟨(R u121 Z2955 121),Z6626,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4459 u32 32),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1389 u95 95),(R Z5043 u14 14),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5669 u100 100),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3341,Z7074,Z3341,Z3341⟩⟩,⟨⟨Z679,Z4707,Z679,Z679⟩,⟨(R Z1787 u3 3),(R Z5165 u84 84),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2658,Z5788,Z2658,Z2658⟩,⟨Z3610,(R Z7205 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4841 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5279 u22 22) u107 107),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u126 Z2813 126),Z6046,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3826,Z7464,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4138 u32 32) u84 84),(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z4983 u14 14) u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2323,(R (R Z5588 u32 32) u100 100),Z2323,Z2323⟩,⟨(R u57 Z3030 57),Z6887,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4511 u100 100),Z440,Z440⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R Z5064 u22 22) u84 84) u107 107),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u57 Z2512 57),(R Z5686 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3386,Z7099,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4743 u14 14) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1838 4),(R Z5187 u84 84),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2674,(R Z5811 u107 107),Z2674,Z2674⟩,⟨Z3663,Z7244,Z3663,Z3663⟩⟩,⟨⟨Z917,(R (R Z4869 u76 76) u107 107),Z917,Z917⟩,⟨Z2136,(R Z5295 u22 22),Z2136,Z2136⟩,⟨Z2850,Z6138,Z2850,Z2850⟩,⟨Z3862,Z7515,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u32 32) u76 76),Z7581,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4902 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2200,(R Z5437 u32 32),Z2200,Z2200⟩,⟨Z2875,Z6378,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z316 7),(R Z4230 u22 22),Z7828,(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z5014 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2401,(R (R Z5622 u32 32) u107 107),Z2401,Z2401⟩,⟨(R Z3118 u128 128),Z6955,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4614 u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1695 65),(R (R Z5120 u32 32) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),(R Z5707 u100 100),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4772 u22 22) u76 76) u100 100),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5239 u22 22) u32 32),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2716 u84 84) u100 100),Z5840,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3738,Z7316,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4046 u76 76),Z7616,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u93 Z1058 93),(R (R Z4922 u14 14) u22 22),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2251,Z5469,Z2251,Z2251⟩,⟨(R Z2926 u128 128),(R (R Z6534 u28 28) u95 95),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4343,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R Z5031 u14 14),Z1341,Z1341⟩,⟨Z2441,(R Z5644 u32 32),Z2441,Z2441⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7038,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨Z1746,(R (R Z5148 u84 84) u107 107),Z1746,Z1746⟩,⟨Z2632,Z5775,Z2632,Z2632⟩,⟨Z3550,Z7180,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R Z4810 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5257 u22 22) u100 100),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2764,Z5860,Z2764,Z2764⟩,⟨Z3786,Z7421,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4099 u14 14),Z7728,(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),(R (R Z4957 u14 14) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5489,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u121 Z2962 121),Z6650,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4478 u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R Z5047 u14 14),Z1427,Z1427⟩,⟨(R u104 Z2482 104),(R (R Z5673 u100 100) u107 107),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3355,Z7080,Z3355,Z3355⟩⟩,⟨⟨Z687,Z4718,Z687,Z687⟩,⟨(R Z1791 u3 3),(R Z5171 u84 84),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2662,(R Z5793 u107 107),Z2662,Z2662⟩,⟨Z3620,Z7211,Z3620,Z3620⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4845 u76 76) u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2083,(R (R Z5283 u22 22) u107 107),Z2083,Z2083⟩,⟨Z2825,(R Z6066 u95 95),Z2825,Z2825⟩,⟨Z3830,Z7470,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7765 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z4987 u14 14) u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,(R (R Z5592 u32 32) u100 100),Z2334,Z2334⟩,⟨(R u57 Z3034 57),(R Z6891 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4564,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1578 u32 32),(R (R Z5068 u22 22) u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2525 57),(R Z5691 u100 100),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3415,Z7105,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4747 u14 14) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u38 38),(R Z5191 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2678,Z5818,Z2678,Z2678⟩,⟨Z3707,(R Z7253 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z924,(R (R Z4875 u76 76) u107 107),Z924,Z924⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5300 u22 22),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2854,Z6202,Z2854,Z2854⟩,⟨Z3868,(R Z7524 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7542,(R u1 Z7 1)⟩,⟨(R Z942 u3 3),(R Z4883 u76 76),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2171,(R Z5306 u22 22),Z2171,Z2171⟩,⟨Z2860,Z6294,Z2860,Z2860⟩⟩,⟨⟨Z287,(R Z4170 u84 84),(R Z7773 u95 95),Z287⟩,⟨(R Z1205 u22 22),(R (R (R Z4993 u14 14) u100 100) u107 107),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2346 u125 125),(R (R Z5597 u32 32) u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u121 Z3057 121),Z6897,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4583,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5089 u32 32) u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2544 121),(R Z5696 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3428,Z7124,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1903 102),(R (R Z5213 u22 22) u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2683,Z5827,Z2683,Z2683⟩,⟨Z3715,Z7268,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4018 u76 76),(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2212,(R Z5444 u100 100),Z2212,Z2212⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6410 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4243 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1234 u84 84),(R Z5019 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2407,(R Z5629 u32 32),Z2407,Z2407⟩,⟨(R u126 Z3205 126),(R Z6994 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4630,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5126 u32 32) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,Z5762,Z2602,Z2602⟩,⟨Z3505,Z7152,Z3505,Z3505⟩⟩,⟨⟨Z800,(R (R Z4780 u22 22) u76 76),Z800,Z800⟩,⟨(R u102 Z1969 102),(R (R Z5245 u22 22) u32 32),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2735,Z5846,Z2735,Z2735⟩,⟨Z3759,(R Z7401 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4071 u14 14) u32 32),(R Z7650 u28 28),(R u65 Z66 65)⟩,⟨Z1103,(R (R Z4929 u14 14) u22 22),Z1103,Z1103⟩,⟨Z2256,(R Z5474 u107 107),Z2256,Z2256⟩,⟨(R u57 Z2946 57),(R Z6570 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4431 u32 32),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1369,(R Z5036 u14 14),Z1369,Z1369⟩,⟨Z2451,(R Z5651 u32 32),Z2451,Z2451⟩,⟨Z3321,Z7046,Z3321,Z3321⟩⟩,⟨⟨Z629,Z4687,Z629,Z629⟩,⟨(R Z1762 u100 100),(R Z5155 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,Z5780,Z2645,Z2645⟩,⟨Z3569,Z7194,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R Z5272 u22 22),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2771 u125 125),Z5870,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3805,(R Z7446 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4116 u14 14),(R Z7745 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1137 7),(R Z4962 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2306,Z5498,Z2306,Z2306⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6698,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4494 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5054 u14 14),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u104 Z2491 104),(R (R Z5678 u100 100) u107 107),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3375,Z7087,Z3375,Z3375⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1817 u107 107),(R Z5178 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2667,(R Z5799 u107 107),Z2667,Z2667⟩,⟨Z3644,(R Z7217 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z909,(R Z4861 u76 76),Z909,Z909⟩,⟨(R u57 Z2095 57),(R Z5288 u22 22),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2833,Z6090,Z2833,Z2833⟩,⟨Z3839,(R Z7491 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3899 u14 14),Z7561,(R u1 Z15 1)⟩,⟨Z958,(R Z4889 u76 76),Z958,Z958⟩,⟨Z2183,(R Z5310 u22 22),Z2183,Z2183⟩,⟨Z2865,Z6350,Z2865,Z2865⟩⟩,⟨⟨(R u102 Z292 102),(R Z4187 u84 84),Z7801,(R u102 Z292 102)⟩,⟨Z1210,(R (R Z4997 u14 14) u100 100),Z1210,Z1210⟩,⟨(R u126 Z2384 126),(R Z5613 u32 32),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6907 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4595 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z5097 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z5700 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3443,(R Z7133 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4762 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5218 u22 22),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2693,Z5833,Z2693,Z2693⟩,⟨Z3722,Z7274,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R Z7595 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4914 u14 14) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2244,(R Z5449 u100 100),Z2244,Z2244⟩,⟨(R u104 Z2910 104),Z6446,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4319 u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5023 u14 14) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,(R Z5634 u32 32),Z2413,Z2413⟩,⟨Z3231,Z7016,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z551 4),Z4646,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1720,(R (R Z5131 u84 84) u100 100),Z1720,Z1720⟩,⟨Z2611,Z5766,Z2611,Z2611⟩,⟨Z3519,Z7157,Z3519,Z3519⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4800 u32 32) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1992 7),(R (R Z5250 u22 22) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5851,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3775,Z7409,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u14 14),(R Z7695 u28 28),(R u65 Z70 65)⟩,⟨Z1109,(R (R Z4933 u14 14) u22 22),Z1109,Z1109⟩,⟨Z2260,(R Z5479 u107 107),Z2260,Z2260⟩,⟨(R u121 Z2951 121),Z6614,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4443 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R Z5040 u14 14),Z1377,Z1377⟩,⟨Z2461,(R Z5666 u100 100),Z2461,Z2461⟩,⟨Z3335,Z7060,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z641 93),Z4702,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1771,(R (R Z5160 u84 84) u107 107),Z1771,Z1771⟩,⟨Z2652,Z5785,Z2652,Z2652⟩,⟨Z3606,Z7200,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4836 u32 32) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5276 u22 22),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u126 Z2807 126),Z6034,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,(R Z7454 u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4124 u22 22) u84 84),(R Z7750 u28 28),Z194⟩,⟨(R u7 Z1145 7),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5505,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3021 57),Z6884,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4506 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R Z2503 u128 128),(R Z5682 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3382,Z7094,Z3382,Z3382⟩⟩,⟨⟨Z705,(R (R (R Z4739 u14 14) u76 76) u100 100),Z705,Z705⟩,⟨(R u4 Z1828 4),(R Z5182 u84 84),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R Z5808 u107 107),Z2671,Z2671⟩,⟨Z3651,Z7224,Z3651,Z3651⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4866 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z5292 u22 22),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2842,Z6118,Z2842,Z2842⟩,⟨Z3859,Z7500,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u14 14) u76 76),Z7566,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z4893 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2194,(R Z5433 u32 32),Z2194,Z2194⟩,⟨Z2872,(R Z6366 u95 95),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z305 7),(R Z4214 u22 22),Z7814,(R u7 Z305 7)⟩,⟨Z1223,(R (R Z5001 u14 14) u100 100),Z1223,Z1223⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z5617 u32 32) u107 107),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3106,Z6920,Z3106,Z3106⟩⟩,⟨⟨(R Z514 u3 3),(R Z4610 u107 107),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u65 Z1689 65),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z5704 u100 100),Z2576,Z2576⟩,⟨Z3470,(R Z7138 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z776,(R (R Z4767 u76 76) u84 84),Z776,Z776⟩,⟨(R u102 Z1959 102),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2713 u100 100),Z5837,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3733,Z7288,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4042 u76 76),Z7609,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1053,(R (R Z4918 u14 14) u84 84),Z1053,Z1053⟩,⟨Z2248,(R Z5464 u107 107),Z2248,Z2248⟩,⟨Z2917,Z6506,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z330 71),(R Z4335 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5028 u14 14) u107 107),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2431,(R Z5640 u32 32),Z2431,Z2431⟩,⟨Z3254,Z7031,Z3254,Z3254⟩⟩,⟨⟨(R u4 Z561 4),Z4659,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1735 u38 38),(R (R Z5135 u84 84) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2620,Z5771,Z2620,Z2620⟩,⟨Z3545,Z7169,Z3545,Z3545⟩⟩,⟨⟨Z811,(R Z4807 u76 76),Z811,Z811⟩,⟨(R u7 Z1997 7),(R (R Z5254 u22 22) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2757,Z5857,Z2757,Z2757⟩,⟨Z3782,Z7415,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4091 u14 14),Z7714,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4953 u14 14) u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2280,Z5484,Z2280,Z2280⟩,⟨(R u121 Z2956 121),Z6638,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4463 u32 32),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1390 u95 95),(R Z5044 u14 14),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5670 u100 100),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3351,Z7075,Z3351,Z3351⟩⟩,⟨⟨Z680,Z4711,Z680,Z680⟩,⟨(R Z1788 u3 3),(R Z5168 u84 84),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2659,(R Z5789 u107 107),Z2659,Z2659⟩,⟨Z3611,(R Z7206 u95 95),Z3611,Z3611⟩⟩,⟨⟨Z859,(R (R Z4842 u76 76) u100 100),Z859,Z859⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5280 u22 22) u107 107),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6050,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3827,Z7465,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4139 u32 32) u84 84),(R Z7755 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4984 u14 14) u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2325,(R (R (R Z5589 u32 32) u100 100) u107 107),Z2325,Z2325⟩,⟨(R u57 Z3031 57),Z6888,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4554 u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5065 u22 22) u84 84),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2515 57),(R Z5687 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3388,Z7100,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4744 u14 14) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1839 u40 40),(R Z5188 u84 84),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2675,(R Z5815 u107 107),Z2675,Z2675⟩,⟨Z3665,Z7245,Z3665,Z3665⟩⟩,⟨⟨Z919,(R (R Z4870 u76 76) u107 107),Z919,Z919⟩,⟨Z2145,(R Z5296 u22 22),Z2145,Z2145⟩,⟨Z2851,Z6142,Z2851,Z2851⟩,⟨Z3863,Z7518,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u76 76) u100 100),Z7584,(R u65 Z23 65)⟩,⟨Z974,(R Z4903 u76 76),Z974,Z974⟩,⟨Z2204,(R Z5438 u32 32),Z2204,Z2204⟩,⟨Z2876,Z6390,Z2876,Z2876⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4231 u22 22),Z7829,(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1230 u84 84),(R Z5015 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2402,(R (R Z5623 u32 32) u107 107),Z2402,Z2402⟩,⟨(R Z3119 u128 128),Z6958,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z531,(R Z4618 u107 107),Z531,Z531⟩,⟨(R u65 Z1698 65),(R (R Z5121 u32 32) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5754 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3498,Z7148,Z3498,Z3498⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4774 u22 22) u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5240 u22 22) u32 32),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5841,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3739,(R Z7322 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4050 u14 14) u84 84),Z7627,(R u1 Z40 1)⟩,⟨(R u93 Z1060 93),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2252,Z5470,Z2252,Z2252⟩,⟨(R u57 Z2939 57),(R Z6538 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4347,Z334,Z334⟩,⟨Z1358,(R Z5032 u14 14),Z1358,Z1358⟩,⟨Z2443,(R Z5645 u32 32),Z2443,Z2443⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7039,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4671,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u102 Z1755 102),(R Z5149 u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2635,Z5776,Z2635,Z2635⟩,⟨Z3563,Z7181,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R Z4811 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5268 u22 22) u107 107),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2766 u125 125),Z5864,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3787,Z7427,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4103 u14 14),(R (R Z7737 u28 28) u95 95),(R u4 Z159 4)⟩,⟨(R Z1128 u94 94),(R Z4958 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5491,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z2963 121),Z6658,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4480 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5049 u14 14),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2484,(R (R Z5674 u100 100) u107 107),Z2484,Z2484⟩,⟨Z3357,Z7082,Z3357,Z3357⟩⟩,⟨⟨Z689,Z4719,Z689,Z689⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5172 u84 84),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2663,(R Z5794 u107 107),Z2663,Z2663⟩,⟨Z3633,Z7212,Z3633,Z3633⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4846 u76 76) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2086 57),(R (R Z5284 u22 22) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2826,Z6070,Z2826,Z2826⟩,⟨Z3831,Z7471,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4158 u84 84),(R Z7766 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4988 u14 14) u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,(R (R Z5593 u32 32) u100 100),Z2336,Z2336⟩,⟨(R u121 Z3045 121),(R Z6892 u95 95),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4567,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1579 u29 29),(R (R Z5069 u22 22) u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2535 121),(R Z5692 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3422,Z7106,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4748 u14 14) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,(R Z5192 u84 84),Z1897,Z1897⟩,⟨Z2679,Z5819,Z2679,Z2679⟩,⟨Z3708,(R Z7254 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z926,(R Z4876 u76 76),Z926,Z926⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5301 u22 22),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2855,Z6206,Z2855,Z2855⟩,⟨Z3875,(R Z7528 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33564 ok33564)
