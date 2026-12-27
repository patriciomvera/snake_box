import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s37795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 15906463885) (lf 7305658327697637818380) (lf 15906463885) (lf 15906463885)) (node (lf 9076870067985174806694) (lf 7969876238833885413418) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 9060286475) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 128657088397396) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7231916391796985692180) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485263) (lf 8191291226307494019142) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 16643981323) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 9371972926716181774420) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275482) (lf 936849887629803542) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 206716307161176)) (node (node (lf 88521223397517) (lf 15301640216) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1103512761998884906) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 1044953871543894048) (lf 123709890961617) (lf 123709890961617)) (lf 3162395))) (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 954857684640268332) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 8191246158425383026700) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545429098538) (lf 1044942877501194288) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253969) (lf 128651921014808) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 8781532965983954173972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107185)) (node (node (lf 85771907383428) (lf 123151745351691) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 1103473178103300116) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 7969930271034297679894) (lf 14832853205) (lf 14832853205)) (lf 1720444884563640414)) (node (node (lf 6375612447) (lf 10469310492) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 1103500669115629636) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 936849888569327652) (lf 15369789603) (lf 15369789603)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 7231817312605183361044) (lf 14966972615) (lf 14966972615)) (node (lf 15906726117) (lf 999907981276201030) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 116557292929064) (lf 1302663) (lf 1302663)) (node (lf 26941189365801) (lf 864791188845625398) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577716423) (lf 1044957169273520148) (lf 16577716423) (lf 16577716423)) (lf 1666396739890462770)) (node (node (lf 12282224791) (lf 1117015861950873696) (lf 12282224791) (lf 12282224791)) (node (lf 1581231) (lf 134705744887830) (lf 1581231) (lf 1581231)) (node (lf 12913288357932669026334) (lf 7305649331493499338784) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3350935)) (node (node (lf 35736342732825) (lf 11543085096) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 134705745477726) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132901) (lf 882806693175001126) (lf 130307766132901) (lf 130307766132901)) (lf 3350935))) (node (node (node (lf 4899151877) (lf 3449251) (lf 4899151877) (lf 4899151877)) (node (lf 129204227498147) (lf 131954281152576) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 6125057704176870785044) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324303) (lf 7969885260326791331908) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 1105992) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 1144030862041055304) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865689) (lf 7674584207470803320854) (lf 66526426865689) (lf 66526426865689)) (lf 8523817079)) (node (node (lf 10671595675) (lf 4832165912) (lf 10671595675) (lf 10671595675)) (node (lf 4362477601) (lf 134705745002532) (lf 4362477601) (lf 4362477601)) (node (lf 9371954918371161129118) (lf 936849888300892192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326221)) (node (node (lf 1008894837821505680) (lf 16107044904) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893198019) (lf 1044916486805815308) (lf 13893198019) (lf 13893198019)) (node (lf 135805726957799) (lf 8191246172719034187814) (lf 135805726957799) (lf 135805726957799)) (lf 3162443)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832771213) (lf 7305703363693911605260) (lf 14832771213) (lf 14832771213)) (node (lf 136905372803301) (lf 882806693846089776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887580933094851559428) (lf 94567060045848) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125901) (lf 123159932829786) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522516036) (lf 7969786154746709934100) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372026984762366017710) (lf 1044953874094030918) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 17046790270) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 9150666044325327929434) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 7305793441184017317910) (lf 122610379350171) (lf 122610379350171)) (lf 136905775456473)) (node (node (lf 88521223348365) (lf 16643981336) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 1103496269726875696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 7969741127546529169444) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326235))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 1116987273641525292) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 1044953870201716748) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245347) (lf 1044943977012838448) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385055) (lf 85770966990876) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (node (lf 14967054547) (lf 8191246162823429537812) (lf 14967054547) (lf 14967054547)) (lf 132507057856721)) (node (node (lf 954848892909928580) (lf 131950455947336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1103490770289606676) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 7305631313796454940698) (lf 1843421) (lf 1843421)) (lf 140204310388959)) (node (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1103496271203270726) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7969876235535350530084) (lf 15772442819) (lf 15772442819)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 126456051843126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 8191048004439824875540) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974509) (lf 972888582535184458) (lf 1974509) (lf 1974509))) (node (node (lf 1695903) (lf 126453166161960) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 1080963973643829302) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621060294) (lf 7674539171474529533974) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2007219)) (node (node (lf 48929945346069) (lf 1080989262411497483) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114341559) (lf 1103475377931894816) (lf 17114341559) (lf 17114341559)) (node (lf 140202833862875) (lf 7231871362397781671968) (lf 140202833862875) (lf 140202833862875)) (lf 3383707)) (node (node (lf 87045020344130017658339344) (lf 1035922479140667432) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436416071) (lf 5903624713299868942348) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 972878685722574886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821))) (node (node (node (lf 1188972293469110276) (lf 3187075) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 15771984035) (lf 14630469704) (lf 15771984035) (lf 15771984035)) (node (lf 1080987069898670224) (lf 7674584206371291693076) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361578709332299202606) (lf 7969903274725300846660) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 14228217940) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564880044) (lf 1117012562409111624) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426767385) (lf 7305658333195195957270) (lf 66526426767385) (lf 66526426767385)) (lf 8523800631)) (node (node (lf 14698111123) (lf 94562832187416) (lf 14698111123) (lf 14698111123)) (node (lf 12953460897) (lf 134702523793446) (lf 12953460897) (lf 12953460897)) (node (lf 53332689952801) (lf 1071957877122252832) (lf 53332689952801) (lf 53332689952801)) (lf 3260687)) (node (node (lf 1008911880453062800) (lf 981890277923356712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772246211) (lf 6493929530858903093260) (lf 15772246211) (lf 15772246211)) (node (lf 135805324288167) (lf 1044953871946547238) (lf 135805324288167) (lf 135805324288167)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 55528088969221) (lf 131952938975276) (lf 55528088969221) (lf 55528088969221)) (node (lf 1062970472298791108) (lf 127555697999884) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136355080093924) (lf 972878686393663536) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 105562176487448) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 131956025983066) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 999900282278887444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372022478413690945710) (lf 1044953874765119568) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 1080963975187660854) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 9150639026026098540640) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 8191237156723686408214) (lf 122610245001371) (lf 122610245001371)) (lf 1121531563521933528)) (node (node (lf 720662262378037388) (lf 123151745351704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 134703463465030) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 828759099465662500) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 9371900847131911159852) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449862223) (lf 828744804740546580) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 891820490707484740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 954848891969896476) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 16577716441) (lf 8191264177221939052564) (lf 16577716441) (lf 16577716441)) (lf 1085498367919587536)) (node (node (lf 30238650343447) (lf 1008922873824018516) (lf 30238650343447) (lf 30238650343447)) (node (lf 1400987) (lf 1103512760522489876) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 7305703371390492999706) (lf 1810589) (lf 1810589)) (lf 3162371)) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 1468216364308684866) (lf 1103512763877933126) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 195719848542276) (lf 7969930278730879074340) (lf 195719848542276) (lf 195719848542276)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 139650191573046) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632502259728) (lf 828750302298767380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941677) (lf 127557308973136) (lf 1941677) (lf 1941677))) (node (node (lf 139277) (lf 136348770959400) (lf 139277) (lf 139277)) (node (lf 91880723694654925561987088) (lf 9371981917422762115126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568620961942) (lf 7674566193072293806102) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1859795)) (node (node (lf 2214797333) (lf 1080992562489983082) (lf 2214797333) (lf 2214797333)) (node (lf 1499295) (lf 1103496268653133856) (lf 1499295) (lf 1499295)) (node (lf 15101321375) (lf 1044926383752790048) (lf 15101321375) (lf 15101321375)) (lf 3260681)) (node (node (lf 106113677910173) (lf 12885426216) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973286981) (lf 6493920523659648335884) (lf 5973286981) (lf 5973286981)) (node (lf 61029808136231) (lf 7305793449980110340134) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 1188989886728962064) (lf 3383707) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3288703019) (lf 15704342600) (lf 3288703019) (lf 3288703019)) (node (lf 6107586579) (lf 828753600833699860) (lf 6107586579) (lf 6107586579)) (node (lf 132507192090831) (lf 8191327254005001420868) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936845490254913676) (lf 15301959780) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1080969475564863632) (lf 1053968763756265544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 6494019608349008805910) (lf 16711885013) (lf 16711885013)) (lf 2040055)) (node (node (lf 18143888236557) (lf 1116987273641295896) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 134705745018918) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 8191237162221244547104) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227925)) (node (node (lf 2886000675) (lf 123151745351720) (lf 2886000675) (lf 2886000675)) (node (lf 14027415749) (lf 7674521151578461880332) (lf 14027415749) (lf 14027415749)) (node (lf 135805726941383) (lf 828759099868315690) (lf 135805726941383) (lf 135805726941383)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 864785691287486508) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970471896088716) (lf 1044942875085275148) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 61030076801099) (lf 7305793455477668479024) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10537246853) (lf 119856096296984) (lf 10537246853) (lf 10537246853)) (node (lf 1062944631225090188) (lf 126458870415456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 7674728321559367811092) (lf 121510599237829) (lf 121510599237829)) (lf 202317723713584)) (node (node (lf 10182728842672787832836) (lf 1008911878707740736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282290327) (lf 134702523580428) (lf 12282290327) (lf 12282290327)) (node (lf 999920078253801626) (lf 7969885235038023893014) (lf 999920078253801626) (lf 999920078253801626)) (lf 2007261)) (node (node (lf 990879889489035404) (lf 1008922871206674456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115941660810297348) (lf 16443572408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181492323) (lf 7969786163542802956324) (lf 7181492323) (lf 7181492323)) (lf 3211559))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 10847144907794660253730) (lf 9371972904725949218860) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 16040730831) (lf 7969669061156398088212) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458493610) (lf 1071964475802632260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 327691) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 139653681234026) (lf 1433767) (lf 1433767)) (node (lf 16577667223) (lf 8781587009179482718228) (lf 16577667223) (lf 16577667223)) (lf 1085497268139327664)) (node (node (lf 1252030385236410391) (lf 1144030862041055243) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 532509) (lf 1103489670912180246) (lf 532509) (lf 532509)) (node (lf 53332690034719) (lf 7674737332057157451802) (lf 53332690034719) (lf 53332690034719)) (lf 3252619)) (node (node (lf 14966579351) (lf 131951865233436) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850871362) (lf 1103500669920936016) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108474425541) (lf 7305703377987562766374) (lf 128108474425541) (lf 128108474425541)) (lf 3424567))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 123158187999296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078722576) (lf 7969714097152671875092) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574823) (lf 127558248497246) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 270353) (lf 12214255627) (lf 270353) (lf 270353)) (node (lf 106114751783085) (lf 9371972915721065496640) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 6493992586751244533782) (lf 66526963769429) (lf 66526963769429)) (lf 2040053)) (node (node (lf 1269787) (lf 10469212184) (lf 1269787) (lf 1269787)) (node (lf 17114259631) (lf 134702523777060) (lf 17114259631) (lf 17114259631)) (node (lf 17114587355) (lf 7969786161343779700768) (lf 17114587355) (lf 17114587355)) (lf 3195149)) (node (node (lf 123705863938193) (lf 15033172008) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979607107) (lf 7453151215494289850380) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208400238163494748198) (lf 1044942876830105638) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293511))) (node (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 7674593213570546450452) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 1071984267817238596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422724115) (lf 15704612970) (lf 3422724115) (lf 3422724115)) (node (lf 1499315) (lf 1117024657037197384) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 7674638250666331865110) (lf 1794139) (lf 1794139)) (lf 2023655)) (node (node (lf 18143888187405) (lf 589848) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1103492970789290026) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 7674737335355692335136) (lf 123710025212065) (lf 123710025212065)) (lf 3227927)) (node (node (lf 11476967587) (lf 1026943867054456872) (lf 11476967587) (lf 11476967587)) (node (lf 14832722117) (lf 7969714092754625363980) (lf 14832722117) (lf 14832722117)) (node (lf 9076870068535266394278) (lf 891813892698193962) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 11543314476) (lf 15235080355) (lf 15235080355)) (node (lf 14832771269) (lf 7674593209172499939340) (lf 14832771269) (lf 14832771269)) (node (lf 132506789404901) (lf 7674737340853250474026) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1663115) (lf 123154362793995) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 131955623329876) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7305703368091958116372) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 1044949476047454278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 16644137080) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9371981933915436531796) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 972878684648833046) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 25233924214)) (node (node (lf 121506840682651) (lf 15435874328) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 1103489672657010736) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961569) (lf 828753601907441700) (lf 123709890961569) (lf 123709890961569)) (lf 3195163))) (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 981879282807144492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1044943974596919308) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545428901930) (lf 7674737344151785357360) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385041) (lf 131950455947288) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 7453376399873705295892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192074449)) (node (node (lf 954848892909928580) (lf 125353386082376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1103478675661520916) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 1044949472826228758) (lf 1810651) (lf 1810651)) (lf 210015244697710)) (node (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 134705745264708) (lf 15369674949) (lf 15369674949)) (node (lf 15772475619) (lf 127555698196516) (lf 15772475619) (lf 15772475619)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 119858981978166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 7305604288900155785236) (lf 16040714439) (lf 16040714439)) (node (lf 1941739) (lf 127556637884486) (lf 1941739) (lf 1941739))) (node (node (lf 1433735) (lf 123154362794024) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 1008906378532159542) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966907031) (lf 8781650059574266019860) (lf 14966907031) (lf 14966907031)) (lf 2023669)) (node (node (lf 819742003734659206) (lf 1144037459715145824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581215) (lf 1103512760656707606) (lf 1581215) (lf 1581215)) (node (lf 12913288357932668928030) (lf 7969732118148251156512) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3482023)) (node (node (lf 53328528777241) (lf 94562832187432) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964805) (lf 134706148212846) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474179749) (lf 891813892429758502) (lf 128108474179749) (lf 128108474179749)) (lf 3440961))) (node (node (node (lf 4899151889) (lf 3473785) (lf 4899151889) (lf 4899151889)) (node (lf 15772000427) (lf 136352327729216) (lf 15772000427) (lf 15772000427)) (node (lf 15101206673) (lf 6493992585651732906004) (lf 15101206673) (lf 15101206673)) (node (lf 69826438291503) (lf 8191246189211708604484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219409) (lf 1138760) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1035947767908483144) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 7969732112650693017622) (lf 66526963769417) (lf 66526963769417)) (lf 8121147495)) (node (node (lf 10537361555) (lf 131948911853592) (lf 10537361555) (lf 10537361555)) (node (lf 175926222913568) (lf 1103512761596231716) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 972878685319921696) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 1008911880453079196) (lf 16643981352) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14698537163) (lf 8781316788803793485836) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777095) (lf 1044943976341749798) (lf 131407277777095) (lf 131407277777095)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 15906513037) (lf 7969786150348663422988) (lf 15906513037) (lf 15906513037)) (node (lf 1117024664621465828) (lf 891813893100847152) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652990688889487364) (lf 1105944) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 125358956118106) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 882806691967041556) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8855513644349823500462) (lf 8781623065464292442182) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 100064618414134) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9372063002007264231514) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 7453367393773962166294) (lf 121510733373595) (lf 121510733373595)) (lf 136905775456441)) (node (node (lf 121506840682645) (lf 17046683672) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1103500667773452336) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 1044926384021225508) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1144008871808401452) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 5903633724897170210836) (lf 7449731147) (lf 7449731147)) (node (lf 130307900334251) (lf 7969930285327948841008) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 647199) (lf 10470088732) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (node (lf 14564352199) (lf 1044943975133790228) (lf 14564352199) (lf 14564352199)) (lf 132507057856689)) (node (node (lf 116558702747780) (lf 136348502523976) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 1103496267847827476) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 7969714100451206758426) (lf 15101304989) (lf 15101304989)) (lf 17114783983)) (node (node (lf 10805829783) (lf 10469572636) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 1103500669249847366) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 7674737337554715590692) (lf 15772442787) (lf 15772442787)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 128655075131446) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 6051252713483388846100) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 127556906319946) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 128652189450280) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 1144014369366540342) (lf 62125695672361) (lf 62125695672361)) (node (lf 999917878626533526) (lf 828750302432985110) (lf 999917878626533526) (lf 999917878626533526)) (lf 2023651)) (node (node (lf 2214797335) (lf 1144039658134208523) (lf 2214797335) (lf 2214797335)) (node (lf 17114341551) (lf 1103478676466827296) (lf 17114341551) (lf 17114341551)) (node (lf 123710025195679) (lf 7305658338692754096160) (lf 123710025195679) (lf 123710025195679)) (lf 3178761)) (node (node (lf 87046200935750735069642768) (lf 1080958476085461032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973286983) (lf 6051198665889813790732) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041038983332) (lf 999900283486847014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205))) (node (node (node (lf 1188989885655154692) (lf 3219847) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 8633859947400709554314) (lf 15033172040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 7969732111551181389844) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 7969930296323065118788) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1144034160575987784) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691792317210304249880) (lf 7674593214670058078230) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 7986798647)) (node (node (lf 8043492070650799079562) (lf 954857684640038936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 1103489671985922086) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 7305793446681575456800) (lf 53332287299617) (lf 53332287299617)) (lf 3293455)) (node (node (lf 1335331) (lf 1026926274868150312) (lf 1335331) (lf 1335331)) (node (lf 15772377291) (lf 828744804203675660) (lf 15772377291) (lf 15772377291)) (node (lf 128108608413863) (lf 8781623047872106397734) (lf 128108608413863) (lf 128108608413863)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 136350985551916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 990906280788394124) (lf 7305793435686459179020) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136355549880550) (lf 999900284157935664) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10537279629) (lf 9060286488) (lf 10537279629) (lf 10537279629)) (node (lf 792728653582860428) (lf 136354072559706) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 127555698065428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 8781623070961850581072) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 9372026976508780085344) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 1044942875756363798) (lf 120410684874907) (lf 120410684874907)) (lf 1121531563521933496)) (node (node (lf 990879889489084564) (lf 125351037042712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 134704134553680) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 7231916400593078714404) (lf 1859683) (lf 1859683)) (lf 3326241))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 8855419034664868462636) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 7231799298206673846292) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 936856486981271620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 1026906486007955484) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (node (lf 14967054487) (lf 7969930269934786052116) (lf 14967054487) (lf 14967054487)) (lf 1085498367919587504)) (node (node (lf 10256632915856673923090) (lf 1026937269984591883) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12013887643) (lf 1103473178237517846) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 1071957876719599642) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 1302683) (lf 125354795368476) (lf 1302683) (lf 1302683)) (node (lf 12027736546106405347394) (lf 1103496271471706186) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 195719848542244) (lf 1044949473765752868) (lf 195719848542244) (lf 195719848542244)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 12885491776) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 7231844334202947633172) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 11543830572) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 9371999931821271629878) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568218308758) (lf 7969714098252183502870) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1859763)) (node (node (lf 48930482233365) (lf 1117021359777448042) (lf 48930482233365) (lf 48930482233365)) (node (lf 2089143) (lf 134705744969760) (lf 2089143) (lf 2089143)) (node (lf 140202833862863) (lf 7305676353091263610912) (lf 140202833862863) (lf 140202833862863)) (lf 3293449)) (node (node (lf 123705863954589) (lf 589864) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973352521) (lf 828743704692031500) (lf 5973352521) (lf 5973352521)) (node (lf 65427854647335) (lf 7674728331454972461094) (lf 65427854647335) (lf 65427854647335)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 16107044936) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 7231871355800711905300) (lf 1745107) (lf 1745107)) (node (lf 132507192090799) (lf 1044953873959813188) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1144040757645852744) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 828759098526138390) (lf 16711950553) (lf 16711950553)) (lf 16712130743)) (node (node (lf 2214830107) (lf 1144008871808172056) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 1103512761730449446) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 1044942876427452448) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277077)) (node (node (lf 3422871587) (lf 136347495497768) (lf 3422871587) (lf 3422871587)) (node (lf 14832771275) (lf 7305604284502109274124) (lf 14832771275) (lf 14832771275)) (node (lf 131407143297191) (lf 7305703380186586021930) (lf 131407143297191) (lf 131407143297191)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 7822284272944942678060) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472298741900) (lf 7453376395475658784780) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 61030076604459) (lf 7674728336952530599984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11610988677) (lf 123154362794008) (lf 11610988677) (lf 11610988677)) (node (lf 1062946280693858444) (lf 128657893703776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 7969876226739257507860) (lf 121510599237781) (lf 121510599237781)) (lf 1657386792661942320)) (node (node (lf 83418980732527781374738436) (lf 1026926277485690944) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577388695) (lf 1103490769752735756) (lf 16577388695) (lf 16577388695)) (node (lf 990912328639266970) (lf 8191246163922941165590) (lf 990912328639266970) (lf 990912328639266970)) (lf 1941725)) (node (node (lf 1302559) (lf 1144030862041055256) (lf 1302559) (lf 1302559)) (node (lf 11953940565910847266820) (lf 134706147819630) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15504023779) (lf 1044931881579446308) (lf 15504023779) (lf 15504023779)) (lf 3227943))) (node (node (node (lf 303109) (lf 3506539) (lf 303109) (lf 303109)) (node (lf 10847144912193109426215) (lf 9372026947921477763116) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13893198023) (lf 8191029990041315360788) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 909835988728627270) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302667) (lf 105562176487464) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 14967005383) (lf 8191327227616722354196) (lf 14967005383) (lf 14967005383)) (lf 974947)) (node (node (lf 1252030385236402194) (lf 1026940568519524363) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 368669) (lf 1103490770423824406) (lf 368669) (lf 368669)) (node (lf 69825498701855) (lf 7969885237237047148570) (lf 69825498701855) (lf 69825498701855)) (lf 3260675)) (node (node (lf 1826975) (lf 136349911810076) (lf 1826975) (lf 1826975)) (node (lf 15503777987) (lf 134705745363024) (lf 15503777987) (lf 15503777987)) (node (lf 128108474425509) (lf 7674638259462424887334) (lf 128108474425509) (lf 128108474425509)) (lf 3473719))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 125357211287616) (lf 11745468587) (lf 11745468587)) (node (lf 15101206735) (lf 8191075026037589147668) (lf 15101206735) (lf 15101206735)) (node (lf 62129856897071) (lf 130857454469230) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 401425) (lf 12886007872) (lf 401425) (lf 401425)) (node (lf 132503030849709) (lf 9372026958916594040896) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332377) (lf 828752501456273430) (lf 53332287332377) (lf 53332287332377)) (lf 2007269)) (node (node (lf 10404098780955983101962) (lf 94560953106456) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114259615) (lf 1103490771363348516) (lf 17114259615) (lf 17114259615)) (node (lf 14967070879) (lf 1044931881311010848) (lf 14967070879) (lf 14967070879)) (lf 3244301)) (node (node (lf 123708011454621) (lf 15301640232) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175256455500754599946) (lf 7674512144379207122956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777123) (lf 8781532975879558823974) (lf 131407277777123) (lf 131407277777123)) (lf 3342663))) (node (node (node (lf 614411) (lf 9059893259) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 7969741118750436147220) (lf 1794259) (lf 1794259)) (node (lf 140203773485287) (lf 7969903275824812474438) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 16107044875) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1144050653250650184) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 7969786155846221561878) (lf 52232909905995) (lf 52232909905995)) (lf 16577781943)) (node (node (lf 2214830101) (lf 14227767320) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 1103496269324222506) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7969885240535582031904) (lf 123710025179345) (lf 123710025179345)) (lf 3277079)) (node (node (lf 12013838499) (lf 1035953265466703912) (lf 12013838499) (lf 12013838499)) (node (lf 15906463941) (lf 7674584201973245181964) (lf 15906463941) (lf 15906463941)) (node (lf 8781695141208057757862) (lf 936849888971980842) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 15906513093) (lf 7969759128750899150860) (lf 15906513093) (lf 15906513093)) (node (lf 136904835916005) (lf 7969885246033140170794) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 85770966892568) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7453277320681902964756) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 8781587036667273412678) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 17046757502) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362289702) (lf 9150639019429028773972) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1558295504352788506) (lf 999900282413105174) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 206716307161176)) (node (node (lf 86322065875085) (lf 15704342552) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1103490772168654896) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 7305658340891777351716) (lf 123709890896033) (lf 123709890896033)) (lf 3244315))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 1008900880974020652) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 1044949472155140108) (lf 7449747535) (lf 7449747535)) (node (lf 1630361895557480490) (lf 7969885249331675054128) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 136348502523928) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 7674737328758622568468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192074417)) (node (node (lf 116558702747794) (lf 126452897726536) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 134702523645972) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 1044953870872805398) (lf 14832853149) (lf 14832853149)) (lf 210015244697694)) (node (node (lf 6375596059) (lf 774704902646890524) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 1103512763743715396) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 7305793448880598712356) (lf 15504007363) (lf 15504007363)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 7674539170375017906196) (lf 16040845519) (lf 16040845519)) (node (lf 15906726061) (lf 1071965575314260038) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 125353386082344) (lf 1695879) (lf 1695879)) (node (lf 62125695688745) (lf 1035927976699035702) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577716375) (lf 7231817313704694988822) (lf 16577716375) (lf 16577716375)) (lf 2007267)) (node (node (lf 18143619768341) (lf 1053967664244621323) (lf 18143619768341) (lf 18143619768341)) (node (lf 2089153) (lf 134702523695130) (lf 2089153) (lf 2089153)) (node (lf 15101321435) (lf 6494001599448057430048) (lf 15101321435) (lf 15101321435)) (lf 3514795)) (node (node (lf 53330676293661) (lf 954857684640038952) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528773) (lf 5534689831825006821388) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 909828290939273254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522881))) (node (node (node (lf 4899282961) (lf 3506553) (lf 4899282961) (lf 4899282961)) (node (lf 11745452195) (lf 139650862661696) (lf 11745452195) (lf 11745452195)) (node (lf 16174948497) (lf 828752501322055700) (lf 16174948497) (lf 16174948497)) (node (lf 110620845065368920025317422) (lf 1044943978355015748) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 14228185172) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 1053962166686400584) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 828753600967917590) (lf 53332287234073) (lf 53332287234073)) (lf 8121147447)) (node (node (lf 14698127515) (lf 11543085080) (lf 14698127515) (lf 14698127515)) (node (lf 12953526449) (lf 1103475378334548006) (lf 12953526449) (lf 12953526449)) (node (lf 53332690018385) (lf 999900283084193824) (lf 53332690018385) (lf 53332690018385)) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 17046683688) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15772278987) (lf 6051207673089068548108) (lf 15772278987) (lf 15772278987)) (node (lf 131407277777063) (lf 7969930279830390702118) (lf 131407277777063) (lf 131407277777063)) (lf 3244363)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 55528088969251) (lf 126455380754476) (lf 55528088969251) (lf 55528088969251)) (node (lf 14832672909) (lf 891813890684928012) (lf 14832672909) (lf 14832672909)) (node (lf 1117024664621465828) (lf 909828291610361904) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652997286160605194) (lf 1138712) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130304007577765) (lf 126458467762266) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544182333624451366932) (lf 891813891221798932) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9372026984762365821102) (lf 1044957172628963398) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 12416639143) (lf 8855473106447699329120) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066955) (lf 7674728322658879438870) (lf 122610245066955) (lf 122610245066955)) (lf 136905775325369)) (node (node (lf 121506840682637) (lf 1080969471201902616) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734143692867) (lf 134705745100848) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976714698912) (lf 7305676355290286866468) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 8855392013067104190508) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 6124994653782087483412) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 1044949474571059248) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 10469212171) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (node (lf 14564352151) (lf 8781541973183208931348) (lf 14564352151) (lf 14564352151)) (lf 132507057660081)) (node (node (lf 1237015) (lf 139647037456456) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1103500665894404116) (lf 1466539) (lf 1466539)) (node (lf 1810645) (lf 7305649328194964455450) (lf 1810645) (lf 1810645)) (lf 17114718431)) (node (node (lf 1319071) (lf 116558702215196) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1103503967784779846) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7969885242734605287460) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 131953610063926) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 6125039689778361270292) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941733) (lf 972891881070067792) (lf 1941733) (lf 1941733))) (node (node (lf 7600842271574581133446) (lf 131950455947304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 9150566945342316298294) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621060246) (lf 7231844335302459260950) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2023635)) (node (node (lf 48930482233367) (lf 1080990363466727526) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114341535) (lf 134702523744288) (lf 17114341535) (lf 17114341535)) (node (lf 15101321423) (lf 7674593220167616217120) (lf 15101321423) (lf 15101321423)) (lf 3211529)) (node (node (lf 87046201075363972919787536) (lf 1144008871808172072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852101) (lf 6124985642184786214924) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 127555698212902) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1188989886728896516) (lf 3416479) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1417261) (lf 15301640264) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8191093040436098662420) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090855) (lf 8191291225207982391364) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027071633) (lf 14630871130) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 1053965465221333064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691900403601361141784) (lf 7969741119849947774998) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 17114800375)) (node (node (lf 1286173) (lf 1053936877918584856) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 1103490771497566246) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457315920) (lf 7674728328156437577760) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326223)) (node (node (lf 2617548835) (lf 1144019866924613672) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 7231799293808627335180) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526599) (lf 1044957170481479718) (lf 131407143526599) (lf 131407143526599)) (lf 3211601)))) (node (node (node (node (lf 9518817198302440800260) (lf 3342687) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062963874826322060) (lf 7674728317161321299980) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136355549880548) (lf 127555698294832) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11611021453) (lf 116557292929048) (lf 11611021453) (lf 11611021453)) (node (lf 1062946280693907620) (lf 139652607492186) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 7305793440084505690132) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 8781650092559614853200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1144014369366392843) (lf 1220629) (lf 1220629)) (node (lf 12282388631) (lf 9372063005305799114848) (lf 12282388631) (lf 12282388631)) (node (lf 999920078253867210) (lf 7453376400973216923670) (lf 999920078253867210) (lf 999920078253867210)) (lf 1121531563521802424)) (node (node (lf 990879889489084556) (lf 128649974579224) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868501719538221060) (lf 134704671424600) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040483) (lf 7305703376888051138596) (lf 6913040483) (lf 6913040483)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 9371927868729675431980) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 7305586274501646270484) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 972885284000301124) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302673) (lf 1116978478555529244) (lf 1302673) (lf 1302673)) (node (lf 1433771) (lf 131957099724906) (lf 1433771) (lf 1433771)) (node (lf 16577667271) (lf 8191291198819703324692) (lf 16577667271) (lf 16577667271)) (lf 1085498367919390896)) (node (node (lf 1252017190694215698) (lf 1080980466318344203) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11946770586) (lf 1103478675795738646) (lf 11946770586) (lf 11946770586)) (node (lf 53332690034767) (lf 7305793443383040573466) (lf 53332690034767) (lf 53332690034767)) (lf 3195139)) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558448218178) (lf 1103500669518282826) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1603336999258325028) (lf 828755801064947750) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337))) (node (node (node (lf 882795696851353733) (lf 3424627) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10994466657705893576714) (lf 116561118134336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 7305631310497920057364) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 127557845844056) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 11543085067) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 8634103152771341254720) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 1044923084546768918) (lf 1777753) (lf 1777753)) (lf 1728691)) (node (node (lf 5972893717) (lf 1117024658043895920) (lf 5972893717) (lf 5972893717)) (node (lf 2089135) (lf 1103473179177041956) (lf 2089135) (lf 2089135)) (node (lf 140202833862815) (lf 7231916398394055458848) (lf 140202833862815) (lf 140202833862815)) (lf 3326217)) (node (node (lf 123708011454623) (lf 14227767336) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101460473106039095364) (lf 7231790286609372577804) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13208400242012121219142) (lf 7969876236634862157862) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 3020251173) (lf 16643981384) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 7305658332095684329492) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735783) (lf 8781623064364780814404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 15704580202) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 1117021358502264904) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930389) (lf 7231916392896497319958) (lf 136904298930389) (lf 136904298930389)) (lf 17114783975)) (node (node (lf 15944730714125) (lf 12214255640) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1103478677137915946) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 8781532972581023940640) (lf 123710025212121) (lf 123710025212121)) (lf 3162391)) (node (node (lf 6644097059) (lf 1144030862041055272) (lf 6644097059) (lf 6644097059)) (node (lf 15906513099) (lf 7969687071156861091852) (lf 15906513099) (lf 15906513099)) (node (lf 135805189808295) (lf 7969786166841337839658) (lf 135805189808295) (lf 135805189808295)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 8043645201829859950636) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 7674737324360576057356) (lf 1695823) (lf 1695823)) (node (lf 58830516477995) (lf 7969876242132420296752) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11611119757) (lf 125353386082328) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 8191237155624174780436) (lf 119311307415701) (lf 119311307415701)) (lf 202317723467824)) (node (node (lf 117108525670547) (lf 116557292929096) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1103500665357533196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 1044943975268007958) (lf 999919527894007962) (lf 999919527894007962)) (lf 16376496348)) (node (node (lf 2214846491) (lf 1144034160575987736) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1103490773510832196) (lf 14295802051) (lf 14295802051)) (node (lf 15772459235) (lf 882806693040783396) (lf 15772459235) (lf 15772459235)) (lf 3260711))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 10847144912193109418018) (lf 105565330604086) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966972619) (lf 1044917586854330388) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 936857586492899398) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 9060286504) (lf 1433739) (lf 1433739)) (node (lf 1958063) (lf 139654083887216) (lf 1958063) (lf 1958063)) (node (lf 14967005335) (lf 1044953870738587668) (lf 14967005335) (lf 14967005335)) (lf 974931)) (node (node (lf 10671546515) (lf 1080983764853276683) (lf 10671546515) (lf 10671546515)) (node (lf 173727132516380) (lf 1103496267982045206) (lf 173727132516380) (lf 173727132516380)) (node (lf 69825364451359) (lf 6125057710773940551712) (lf 69825364451359) (lf 69825364451359)) (lf 3293443)) (node (node (lf 1318945) (lf 139648446742556) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 134705745428568) (lf 15503843527) (lf 15503843527)) (node (lf 125909316706469) (lf 7969786164642314584102) (lf 125909316706469) (lf 125909316706469)) (lf 3522871))) (node (node (node (lf 2751602693) (lf 3408249) (lf 2751602693) (lf 2751602693)) (node (lf 129204361732267) (lf 126456722931776) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 1044923084412551188) (lf 16174948559) (lf 16174948559)) (node (lf 69826438324327) (lf 7453376426261984362564) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 663569) (lf 12885426187) (lf 663569) (lf 663569)) (node (lf 132504104607919) (lf 1008922871206674504) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426865737) (lf 7231862349700968775702) (lf 66526426865737) (lf 66526426865737)) (lf 2007253)) (node (node (lf 85232590831888008332066826) (lf 327704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019870683611294) (lf 1103496268921569316) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 140202699612367) (lf 882806692772347936) (lf 140202699612367) (lf 140202699612367)) (lf 3260685)) (node (node (lf 123708011454609) (lf 15435874344) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175328513094792527882) (lf 7969660049559096819724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108608643271) (lf 7674737338654227218470) (lf 128108608643271) (lf 128108608643271)) (lf 3408201))) (node (node (node (lf 1155211) (lf 85770966892555) (lf 1155211) (lf 1155211)) (node (lf 3288702989) (lf 125358553464916) (lf 3288702989) (lf 3288702989)) (node (lf 1728707) (lf 8191102047635353419796) (lf 1728707) (lf 1728707)) (node (lf 131407411994831) (lf 1044946177512521798) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422740499) (lf 16107266160) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 8634085149367948017748) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 882806692101259286) (lf 52232909840411) (lf 52232909840411)) (lf 2023607)) (node (node (lf 1946329101) (lf 14630469656) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 1103500667370799146) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 1044943975939096608) (lf 123710025179297) (lf 123710025179297)) (lf 3293463)) (node (node (lf 15235063971) (lf 1144046255204073512) (lf 15235063971) (lf 15235063971)) (node (lf 13624713357) (lf 7969732107153134878732) (lf 13624713357) (lf 13624713357)) (node (lf 9076843046387410583718) (lf 127555698245674) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 14027366541) (lf 7231916387398939181068) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803303) (lf 1044953872214982698) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 9060024344) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 139652204838996) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 7674638249566820237332) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017742) (lf 8191327255104513048646) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161191059) (lf 17046683659) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289686) (lf 9372062998708729348180) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610379350219) (lf 127555698081814) (lf 122610379350219) (lf 122610379350219)) (lf 25233924184)) (node (node (lf 121506572230805) (lf 16107044888) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 1103492971191943216) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 7674593222366639472676) (lf 123709622460577) (lf 123709622460577)) (lf 3277083))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1053936877918814252) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 8781587004781436207116) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164155175485482) (lf 8191246178216592326704) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385035) (lf 139647037456408) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 131956697071716) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 7969885233938512265236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507191877809)) (node (node (lf 116558232961156) (lf 128652189450312) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 1103489670777962516) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 1044957169407737878) (lf 15101305045) (lf 15101305045)) (lf 210015244632158)) (node (node (lf 6375596055) (lf 100066027552796) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 1103492972668338246) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 7674728330355460833316) (lf 15504007331) (lf 15504007331)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 125356540198966) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 7969687075554907602964) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 936859785516154954) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 1053942375476953142) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577519767) (lf 7305604289999667413014) (lf 16577519767) (lf 16577519767)) (lf 2007251)) (node (node (lf 1677910037) (lf 1080989263955099748) (lf 1677910037) (lf 1677910037)) (node (lf 12953510063) (lf 1103490770692259866) (lf 12953510063) (lf 12953510063)) (node (lf 123710025195727) (lf 828753601639006240) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)) (node (node (lf 53330676293657) (lf 1026915279751708712) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852103) (lf 5682263784414951669772) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074085041039229092) (lf 936849888703545382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567))) (node (node (node (lf 4899282969) (lf 3539321) (lf 4899282969) (lf 4899282969)) (node (lf 15772016811) (lf 14227767368) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 7305649324896429572116) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332567638062) (lf 8781541999571487998020) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 14227767307) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1080983764853276744) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 7231871356900223533078) (lf 66526963769369) (lf 66526963769369)) (lf 8523800679)) (node (node (lf 14698143899) (lf 864785690750451736) (lf 14698143899) (lf 14698143899)) (node (lf 12953526433) (lf 1103478676869480486) (lf 12953526433) (lf 12953526433)) (node (lf 53332690018337) (lf 127555698163744) (lf 53332690018337) (lf 53332690018337)) (lf 3244303)) (node (node (lf 1008911880453079184) (lf 954868679756480552) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14698504387) (lf 6272568601973985820684) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288199) (lf 1044949473899970598) (lf 135805324288199) (lf 135805324288199)) (lf 3293515)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 128654404042796) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906414733) (lf 936849886958714892) (lf 15906414733) (lf 15906414733)) (node (lf 131957033582820) (lf 936849889374634032) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731940485) (lf 100064618266648) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577741) (lf 128657491050586) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 936849887495585812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762097385646) (lf 1044953874362466378) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013756563) (lf 1026920777309929483) (lf 12013756563) (lf 12013756563)) (node (lf 12416639127) (lf 9371981940512506298464) (lf 12416639127) (lf 12416639127)) (node (lf 122610245066907) (lf 7969876227838769135638) (lf 122610245066907) (lf 122610245066907)) (lf 136904835801273)) (node (node (lf 121506572181645) (lf 116553870278680) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 134703329247300) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976446263456) (lf 7969759141945038684196) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 6493929535256949604372) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 1044957171152568368) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9961593105864873607178) (lf 10470121500) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450159) (lf 131956831289446) (lf 1450159) (lf 1450159)) (node (lf 14967054535) (lf 7674755343157132083220) (lf 14967054535) (lf 14967054535)) (lf 132506789224625)) (node (node (lf 30238247673875) (lf 139646433034251) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466523) (lf 134705744871444) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 828753601236353050) (lf 14832803997) (lf 14832803997)) (lf 140204243271902)) (node (node (lf 14966595743) (lf 119857237147676) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 134705745281094) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 1044943976207532068) (lf 1876069) (lf 1876069)) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 136351656640566) (lf 3288670247) (lf 3288670247)) (node (lf 53331750363153) (lf 6493974571253223391252) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 999913478834339920) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 136348502523944) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 9371972910223507357750) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108004269683425430) (lf 7305631311597431685142) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2023603)) (node (node (lf 5972893719) (lf 1117019160485757030) (lf 5972893719) (lf 5972893719)) (node (lf 1499311) (lf 1103490771094913056) (lf 1499311) (lf 1499311)) (node (lf 17114603743) (lf 7969741125347505913888) (lf 17114603743) (lf 17114603743)) (lf 3227913)) (node (node (lf 87046201075363972785569808) (lf 12214255656) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5436416069) (lf 6272559594774731063308) (lf 5436416069) (lf 5436416069)) (node (lf 56631493189671) (lf 1071957877524906022) (lf 56631493189671) (lf 56631493189671)) (lf 3342661))) (node (node (node (lf 1188989886728962052) (lf 3359103) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 26941055131685) (lf 15435874376) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 6494001592850987663380) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735787) (lf 1044949475913236548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202705) (lf 15301640203) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 1144037459110920264) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 8191102048734865047574) (lf 15101272277) (lf 15101272277)) (lf 16712130791)) (node (node (lf 18143888236565) (lf 1080958476085461016) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1103500667102363686) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 7969876233336327274528) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195157)) (node (node (lf 2885984291) (lf 119852807815208) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 7305586270103599759372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 127008828350631) (lf 1071984265803972646) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 819749695013699628) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472298791052) (lf 7969876222341210996748) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1925227) (lf 1071957878195994672) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 119855827861528) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 125359358771296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 7453367392674450538516) (lf 117112149942421) (lf 117112149942421)) (node (lf 202317723713616) (lf 1044957173836922968) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46731190542357) (lf 105562176553024) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 1103463281961631756) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 7674737329858134196246) (lf 999920078253867162) (lf 999920078253867162)) (lf 2007277)) (node (node (lf 990878240020267148) (lf 139646433034264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 134705074077790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181475939) (lf 7674638258362913259556) (lf 7181475939) (lf 7181475939)) (lf 3162407))) (node (node (node (lf 106501) (lf 3441003) (lf 106501) (lf 106501)) (node (lf 10846928735012546469922) (lf 8486529189186280128556) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14966989007) (lf 7674521155976508391444) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690218) (lf 127556503666756) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 1105960) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (node (lf 14564253847) (lf 1044949472692011028) (lf 14564253847) (lf 14564253847)) (lf 1085498367650955440)) (node (node (lf 1252030384833749010) (lf 1117009264881107028) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 532525) (lf 134702523662358) (lf 532525) (lf 532525)) (node (lf 69825498701915) (lf 7674728324857902694426) (lf 69825498701915) (lf 69825498701915)) (lf 3227907)) (node (node (lf 1302679) (lf 128653330300956) (lf 1302679) (lf 1302679)) (node (lf 1468229558850879559) (lf 134705745313866) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 195719848296484) (lf 828759099599880230) (lf 195719848296484) (lf 195719848296484)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 119859653066816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 7674566191972782178324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826572574827) (lf 1071975470918910040) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 8855464081656258527296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287332425) (lf 6272631657866327261206) (lf 53332287332425) (lf 53332287332425)) (lf 1108019663920054450)) (node (node (lf 5972959257) (lf 1144046255204073483) (lf 5972959257) (lf 5972959257)) (node (lf 2089119) (lf 1103478676735262756) (lf 2089119) (lf 2089119)) (node (lf 14967070927) (lf 7305703374689027883040) (lf 14967070927) (lf 14967070927)) (lf 3178765)) (node (node (lf 106113677893777) (lf 14630469672) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 7305577262904345001996) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 8191237165519779430438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743))) (node (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 17046683720) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 7453232284685629177876) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735759) (lf 1044957172494745668) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812111379) (lf 15704342539) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 1144042956669141064) (lf 3691405331) (lf 3691405331)) (node (lf 136354476007636) (lf 7305703369191469744150) (lf 136354476007636) (lf 136354476007636)) (lf 2089207)) (node (node (lf 1946378261) (lf 12885426200) (lf 1946378261) (lf 1946378261)) (node (lf 13356277955) (lf 1103490771766001706) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 7453376406470775062560) (lf 123710025212113) (lf 123710025212113)) (lf 3211543)) (node (node (lf 11208532131) (lf 1144034160575987752) (lf 11208532131) (lf 11208532131)) (node (lf 14027415693) (lf 7305631306099873546252) (lf 14027415693) (lf 14027415693)) (node (lf 9076870068535266394310) (lf 882806693443436586) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 9371810775139363586092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 7969885229540465754124) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545429098570) (lf 8191237171017337569328) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 126452897726488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 136354475212896) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1044942875622146068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107241)) (node (node (lf 117108525670533) (lf 123154362794056) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 134705744805900) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 7674755344256643710998) (lf 15101305051) (lf 15101305051)) (lf 2089087)) (node (node (lf 2214846487) (lf 1117021358502264856) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 1103496271069052996) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 891813892295540772) (lf 15369789635) (lf 15369789635)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 12214403126) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 6125012668180596998164) (lf 16040714443) (lf 16040714443)) (node (lf 16175177963) (lf 972886383511928902) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 9328721960) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 8781623037976501747732) (lf 14161600663) (lf 14161600663)) (lf 811091)) (node (node (lf 12282159251) (lf 1035951068658057312) (lf 12282159251) (lf 12282159251)) (node (lf 1581239) (lf 1103500666028621846) (lf 1581239) (lf 1581239)) (node (lf 12913153249393756454942) (lf 6493992592248802672672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3318163)) (node (node (lf 35736342749213) (lf 864776895194464284) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035941177349128326) (lf 1103512765085892696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307766132933) (lf 1044931881713664038) (lf 130307766132933) (lf 130307766132933)) (lf 3309885))) (node (node (node (lf 2751668229) (lf 3424633) (lf 2751668229) (lf 2751668229)) (node (lf 11611234467) (lf 128655746220096) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353743) (lf 8781370836397368541204) (lf 132506252353743) (lf 132506252353743)) (node (lf 61030076833839) (lf 7674737355146901635140) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 12886040640) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1053958868151468104) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972287513) (lf 7305649325995941199894) (lf 48933972287513) (lf 48933972287513)) (lf 2023543)) (node (node (lf 10404368998033136959498) (lf 105557411561496) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 1103500666968145956) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 891813892027105312) (lf 17114587343) (lf 17114587343)) (lf 3293453)) (node (node (lf 864779649745649808) (lf 15704342568) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 8191020978444014092300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643239) (lf 7969885243834116915238) (lf 128108608643239) (lf 128108608643239)) (lf 3457353))) (node (node (node (lf 1269899) (lf 9060024331) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 126458065109076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728659) (lf 7231889370199221420052) (lf 1728659) (lf 1728659)) (node (lf 131407411994799) (lf 7969930297422576746566) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570224147) (lf 16644104312) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 9371954912317672259668) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275530) (lf 891813891356016662) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2039929)) (node (node (lf 88521223397525) (lf 15033171992) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 134705745051690) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 7969930276531855818784) (lf 123710025113761) (lf 123710025113761)) (lf 3326231)) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 14832722061) (lf 828753600296828940) (lf 14832722061) (lf 14832722061)) (node (lf 9076870068535266164902) (lf 7305793452179133595690) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p37795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ae24d812aa0531584813c47b0a35409632282968fd31f043f4478190d21e02811c07501aa09ec0208086a04303d40a28132a03f01fc0da9016a03b06ac066501b83ee08823b4c2b70d2102be3b480aea03303bc21a80cca02f03bc80ac43701991e5e3cb808a8ee721043b950138792404634a8452a01f1f443a5500d80f61d047fa500b8f061f4a7bdcf7b015d3d5e1528f56a01303bc80250078fa61f8e43587e2a00b020415580cc933b019c4ce4763815e1d8c434874b00da00141124f7d85c603323eac0af1efa04d23b3c0af0ec61d9c43488590e961f54801c06b2003001c1d843ef81060fba7ffc059055a03327fec3cf08a13fbe7f783ee9ff716bc10f4ff9806e022a7fbc74f0f4d3fd620f83751fe70f241d94feb9fd602ba7f8c7eb08a53fbe01280cc9fdb11940664feb8ece3fa63a7806c8edb1db40574fe7893a13da7f2c14b02691b362b486cc9fc71d3c3f74fe18ec602ba112c22504713eee387832490a721b442986c08f3f3eec3cf4fdf8d5e0bba7eec24d007601a27edc74f0f693d960a580d9049e0a847b24f858ad2115a7b2cf8510261e7c11b800f000a3d927c2c7530efa3e127bdcf7b04753f6635782ea9faf09b41734fd58ef21e127b5c015015e3dac39a47a990261ea27e9c2b10d211f3642c87cc9fa307e414b4fcf82023d623edc7c10fb53f360c48eec8f2f1e5c0574fcb80960a147e4c1f904351d963b280ae8d9b02bc22b86cd0ec53f1e15886b09ee307dc7b84fa9809e3ea27e2c0d1010e01ac7e1c74f0eb53d2e02c8f4a9f8311b4244425580f209527dfc7790f1d3ef63fa87c10ec13eee409875e9f2f01f4073828b1f2d1f0e42f87c28e7f1cfc3fa4fb9930a2a0408b89b69f6f0ab4120486f88da138443747458e8a1ffa7a5c2ad1e953ed637087029f6721cc403c86d100d3ec62b78eff0e09217e430885e8ed71dac05747f990da1fe27d7c4610d693d3e0728f4e8edf1dbc435874c9f5b10e40664fab888a15827d4c1f704353d6602b81b71eb11e8e43487a29f4f07c42e8823c8f3721643cd4fa58f1e1d3e42c874e9f3b093c7ce4fa3829607227d0c0af1efa04ea7cfc0ed0b0e079a7cec03900d11d6643587589f373d4c1694f999d3a208a7cbc04b013d3e5603c81f11f12095c3cc8f9390d61e927bdcf7b0f353e460ed836c9eef06740b880af01121e5e3b188690ead1d063ed873f815e1d043b647338f2e1e7c399873f0e961f647bb4f8f8ece02ba39cc0af0ec61d9c39987390e961f547bbcf7700d93e3642c87d49f171e7c40987d89f1307c411c4f8786ea0ee27c2c069000604ca7c1c08705a21d647c0c86b0f653dfe041843301993de67bc80ae8ef321643bc4f7d8ef23dee42c87669ef31da477281328f6f1cfc3db4f77800e0eca7bac65d14193d3e03e81891e9d1dd643487749ee700ec06c814b1ea301a40578f510e953dc615c8059061a09023c3c8410f0d3d867b087969edf068c0994f6d90d21e5a3c1c86b0f051f4643487d09ed721ac3b24f698f16072a7b3c10102851dee3bd88410f393d9609980691ec71dd47b0c8690e953d7e435876e9db7020c76d4f5d8e7e1e7a7adc873106b21b441a4f59861e050a112c79f015e1cfc3b5421d843a00741124f5783e208da7aac2d11ea702bc3d88f5190d21d8a7a7c049013d3d3602c82b91e9707dc1204f49893a049a426c8770d321d0e3a1884c9e8f1b843a487229e8b007c018821a9e87133426784411d713d0627489729d431b8475047bd89c6113478147478e8e1ef279fc6dd09e21c5279ec20104061b5a788c5311e2121be24587ff0e0a1d163a288648e931d244374f3b838615ba79cc09308353cde37187009e6b1b8439247498e92216c3824f338de61b6418f87149e371b6478d4f318dc21c12797cedd00653cb63fd848a9e571ba43924f298ada3c9e3fc886d10313c96236848a9e47148c38e485590aa1b02790c4650d691fee43087fa9e3f1fdc402c87110093c76402887110b53c6e30387109e3303ac1734f1783b6164216ec2e505ba033278ac69f0e393c4e298809303b20652788c1d701260652787c6c51d5d3c36159826a9e1714b432683a308213c26321852307d61042783c7210d2e3c164378871108d3c0e3808f018ada3bfe42f886110353bf637483049df7305c13d8e1c9df307ec0fc83349def0cd404081f9056a09aa77ac4c30976044a779c529035a0782778c10502413bbe041843b06fe0fba776c10102413bae05c80c903c13ba602d86f9077d3b9e3eb8ee590821dea771c3bf1dc317742f386d69dbf02fc06280329dbb07ec0fe86d69db710f41f74ed98de21c4276bc70f09ed3b5622280cc9da714a420b4ed18d961b442664ecf883e1152766c1ab03c1203e434880e83d314a420d41e383d202d40f14ecb8ca21c72764c57f1d8f10dc2344ec5818e0792761c0eb06d60bba366c8690fd51346158868e8997134436684ca9d83161438e4ebf8aee1c722bcc1af03c215e438e4ebd899a132c37c8ebb886a3ae602d8377077d3ade21a84689d6b10dc2b04eb38dca139c3824eb18d8e3abe298871c9d5b1c0c2d98eab90ba209643688249d531b1c753c6511d4b14a438e4ea38dc218043298ea18e061c8c74fc85b1d3b21c44374e9b822205aa74cc6e50e0911e623b8479006509260ff82b30491) (ReplayFast.packedGroup 6 0xfac86f516790ba3cc28b2c7f9104a16c435f8488a2c711d425251618db61c728afc3a30949457637e84d2a2b711cc2515159906618928abc473094145561d185c8a2a7098c19a51518cae188a8a7c59d0c694536364871ca297148c1f58514a29313647985147903215b28a2c5a10065140e29b85029e5b01dc03d911108da3cb440451438dc2216c74e8724a283148c89fc6db206d44f6292913b82ca145a89cc11f094944de2d0859f006544d6223856ca26713642458489022a0e2c0cc841b037a111c2b9513188ea14527bec2db1ef944be397912d8d861c72895c6790cee033489384670b1944a633c80cca24f07640e980cca24b098c31b51238b3a171a890c2e10d69447e0fc826aa23b01ec03c9112a2371c0488cc85f106d445e42f8704a22b10dc23380cca227165c312511188da1412887c7d91f1a3d747c7800b0471443603d842b103d442e03e80e50199442600d821aa20f148c28d41e987de0de40f45105809e0882852c0ed2149440e3ac87d2a2030ecc807806ca02b06bc0769014a1ff21ac773813aa1fb1dd43ab50fb82f2021a87cc6db044143de2d18634a1b7035486d50f581aa010c3cb50f38a560662878c03d078a0ecc877d00f00d543b670e8e2507a2386270ec3c507963872875c2af06ca3f7a874c1092069439e03f85530a920334010816aa1cb155c23d8514a1c7194420c450f8a1e3a6a870c1b10285437e23d851f0a8a145286ec0d721b7010c04550858c82421286cc1ab06d2079a86bc5830e3943562c0871ca07716ac81d45f18bda17c436b50d39e9e0624024828f0256434629690cf8dba1c72866c52f0e390e061c183810dad432e3ed83b0a19310d41df50c78cee1cba862c2af01d60da41734f6183da3f747b082369fbf03bc7ef50c38e964306211881ea17f015c0db80cca17b15fc0f350bb806e0f3c85cc06b216f3f0c04450b58eaa1fd422b50b38372050a858c6430c753da63ba8f68a15f16742e250ad8c7e42ae3378638a03b015c80e50a98d5a1c72853c2a71f1d42962bf81e4a147192438e50a18b0e3b5a84fc35d213b0be419a509b8686033284cc2af0376405a84bc6491d5d3b560dd8ed4a12b1a3c34690938b4618ea848c3710761423e33880cca08706dc02b9042a11b17341df508b83961e3604487590f1942261bd83aaa0fb111483e508786360c5436b4ed5857a3b52842c59d0c75420e3b8875aa10318fc31d507f9fc6114283ec72d20c541ee3bc8134a0f31a4c30750778a5a128283ac56b039541ce09a8ee50e753e1683880e51f0941c6354871ca0df170438e506b903e1db43a587db20d541b61e98070a0d740040365069881e1c72833c6d90e393efe2b381cb1f7e04d2832c81f1ed13fc640f8ff0a0c70af43475061890e046a82fc1351faa057282ec8110ccd416e011821aa0b307c43d1825885230a4438e50578a5a1c7282acedd0445414e2218eb89fe7036c1e98ff2a0a30c0c190504f86ce0c82826c6f70e5d412e3f58450a093190c38e50478e5a0af41ae50398b860eaa810c4090e39406607d819d0eae1e040ad501386ee0eaa806c0ed03c13ff60c6871c86fb14a40f2437b86fa0dec36b4ff9834a207a7b7c0691ec63dba7f9c695084a114a7f2c6f70a9e1cba7f0c2a104963dda7e2c1270a5e06527bbc0d5008209ec7bb4f9582963dba7c3c70f0c253e1681c84689f073e2c1d94f7780ea3e0a3cbc0750f2d3dce0698f769dc7016c7714f6581c6404a779c42720193b660cf8f7290e303747fe486d88463e12435c4291f0d21a603a8fc490c31b6476c48598a623bca42bc19f2041215602d901890a3067c7f2484f833e3d92422c4211fe5210e03a8ff890830a947ca483f809e086a0adc07702b5022e03a808a84af01e412b415d80ee05720afc07702bd021e03a808687bb01ec1ee43db80f60f6a044c0750111023603a808c84b301e412c43df80f60f7a41cc86110a920be430882e8f7321843dc482790c2209a3d6c86d0f591cde42c87368ee321643b8481f90d23f82398c8690e611f86434883e8f8f21a43f047c58f8e1f123d7c7c70f5d207640f881c901b207c40647ff903e1ffa419c84f107120c642788308fbf213c3ef4829909e20a239ec8710e79205643888328f831f0442248138f8220523fac7c10fe91f3e3e087ce867b204c19e48119026210a401c84110211f2e42088028f2321043c8473590d61cd23dfc86b0f951e5643587948d83215c360473d90a21b0219ec7bf0679005639e80148e771cec00a47378e6e005239ac73500291cc639880149edf03ec7b7503d833a40f27dbc0591f6d3cfe3788f3e9e1b02047865045809e3bc2764c0ed1d91171e36d85c684830164120424580b20912121c0590485091e02c824684d7020413547118db21c42250c6dd09410efe02d83be8287015c0a1409f80fa027a2e2c6db0b89172e36d85ca8b931b6c2e444a78dba129a251c6dd0945127e36e849e894b1b7425247138db21c4a38ac6d90e293a6e03f8e9a82d701fc0b54f1b8dde3c6a124c0590491410e15e8faca083055c0e5503f83563d9e02b8f66a07b01dc07b816f02b540ee2d480329f3b036c7ce503988163b0281bc64d0e3940d602b81ab02853e0632882948f4b3e043d250338ca21042818c021005e0efa817c58708d140b60d7857d03c1)) (q (ReplayFast.packedGroup 6 0x4b760e392dc9043425c2344571818202cc0f388210ae2354648b80671121208696e889a8ae315c441087c51aa14b76033891e9aa301646a8824f06c537b61278dec9ab701646ad52db85020b9a472c8e511154b66292871c9b6701646f3824d1b65231679f88c49c1f016c02b8cff0296357a462c8c50dda1c4c02d8059004a005c0118609075608847078e3d1b8e38cc6d083c5049a22f2707c6ed0e26182430383450d5e496405980170046088406081e71b22016402b8d7519ca351c0a5888a9b23030405981e71176221a6bac24f049a3642463c90b045e2492462c0c5016611a41a280591b8e030c06080b303ce0bbc96b8e0f1183093c44348bb804a005c1d5805b00b2230c45e88c1118a231c45d8391038e35d46a485d11ad54b5e02b8d010296358296ac893113622748a38894a5a7016c02c92d18b3617f2967c05b049e382a966c0172597008c1105147a4ee451a964c6090441496606280b324b14b1e35786ed06ca1c4a801c7510fae0f2480152c58542443a961c2a104491cce3998238a5831b4436a8208a57f043c0828192a57b0dc41e183b0a57707b495cc2a904714ade09381210a5e127a95ac4511fd33fa43f752b38f9a1f92958cedf077d4abe22183bea55b17ac9044d5b9ab6093c6a852ab819202e40f352a9817202dc3968690a54f0a8c06a8f8ea54b3cf412052a387ba199440887e6a5433abc04f529f89fa057a94ec1a301f604ea94dc1a70ed54a660728181013d494e23e83870dad488605980b106f2014401950e58a460f8c872505f834603ec0b7814520bd07760ee84630b1917b62a78fe509de48fc91092530b1240fc18a84730dba132424f8ebb0bda1b5a94bc463252b449c93e52939066202a948c1e91da52396455811711c94a3e02c824300520332946c85d104a16c2945c67525131bd4397528788e64a1637e86d6a5071bcc3078710a5030e4493fc5970b6149f6295858ca4f711ec28a917f09a549e60d691b8a32b14dc8ca86bf0d7a187c7ad8720a32b14dc8ca926ea4ef135c93ac39122c949ce1f58418a4e31bf426451778cae165c8bb861ea4df14dc27f526d8b2e208c40a861ea4d719542cc861ea4d3194404e8296a127020c0409092a4cf0afc34c52659c720f1472252639b820f146e152619b6a371430d8dcea4bf209c425525d841e16da92dc6ef0e2549663518468a4af00a4120525589e6486291ec5292479494e239854f0dee1332928ce9d0e4549160418081210a01f401580190c864912855c63f21551b06360924f8ffe1222926c07d004e006403f924b824e065a924c531082d491e3298722a473147c91c523d8c9248f2922c3ab0831490e03e8019010200a41108298a48301f404082970526193c911522780fa02041709226a46f01f403f9236a47f149c2779156a47b020c03e8461082d48ee2cb85b2a473020c03f85490a3148de29581db032948d626d8f24a467020c03f8521246523a6457888d022e23a27e2c07d004e006403f8fc5032148ce23a851aa4631c6c0ca522f803200a410d522d806e01a2915c6090e2148a62ed86d6a44f192c14b52258532488e00c8029044142ae041808121550c1e37283068e8f0a341754307860e1c143a38866a443153c2c5521f88d2105a90ec5370a01409e041807f204d486e01b806b1f86210a90cc6f10e29485e33786b497f305d45fc52158e820ec2909c2b303fe090a908c2ad2411081610282070dad483e36b82070669483640c856ea41701e414f876aa41307dc121473183da1cc2903c42b06ea17441dc52058ba20eda901c0fb0fa948061f78523025547fe03d8429103d47f62b28542a3f747ec2b2856b1ae147ee73885691add47e630b826aa3ef1b9c39151f581d647ce0d680cca3e314a41fd871ca3df1abc1b582e8a3db03ac8f5c1af019947a671a83cf1c993fee3e4875721ba0e5c1368ffaa3cf11b428051e59d561c0a8e9c05723a544ee23d913aa3c746e4066807f0669475e8eb8328a3c31a648efc74310c5475e37881ad23ad43be87783b0a3bb2f740a78bc4a3af475c0f351db828e055467d51d98de2475e27991d586421c528e9c05b0995474607680e517b5473e1b39050a39b09bc12a51cb806e02228e4c3c9076d471e27e83da8f571f043d551b181ee051c8d851c5809e049a8e1c0b703cd47060d180fb02b546fe15782e6a37b3f8c22950a581a200dc852816d011146ee06e841f0fa941860229060a373020415a80cca36f190c31b51b587e22f623b7c3d1090e1dbc03551b381ea03ec5e3476f8ede046a8d8c1a302b63f5409a4ff79fee09528d7c273235b07c412a51ab80a646a62e18220a34f014c01951a58b4a468e37d86d6a34302e405b872d0d19467e16f8651233b025414b47a5853e0b443d28254a3370a7c0f7826f04ad466634a82d6a2ff10ec8bf5197987230ec2578c34a32b203443c880b1066195c30f82f18d761c82174c2f1016e0ba28c9c531013a06628c8ce9d0e41463e0de856ea31b16542d9518b8a4e127a8c4c6e110dd04ae23d8516824b04ac00d8124a30f195c3915185856a0d728c1c475093d460631f871ca2ff0dfc1df517d8c96183a8bdc64f0e3945e636c8ecaa2ef16c48bac827106d45ce32386b8a2e3191438e516f88021c72891c609224545b629b856ea2d7148423a84a0a2d3) (q (ReplayFast.packedGroup 6 0x38143298675114e176637087208b6b1b8c2ca85d90b6a38b612688869c0b016c02c86f90c02164c2d84dbb87d618d2462c3cf07a6017c45288c50e0e21743fc81150922434444a4d8780ae016c68c80591bbe170c6d6824d1fba1d2c3ba8851001203ec76c8d3b054a0cc47024d5989c613944524d438ca2027420d4cf38b9a184a494c36703cd245e37a92dc9217401c1ed48cd86ea0f6a449c1a32405223e06080211d5e05aa445c6f725a92206290871c8e8321940de881d0add1c2604490830235017e2b8888f00be224c38787090e8213c406180b300b6016401280170792370c6bf83ab0c12233417792ce8e831c3c06080b303ce226c1e48e0e8e13222c44788930e121c3c02c80570e820be418e47418182017c05981e7111e224c387857100b6016402b8881122e242c6af8d471996359421080dd0262411c6b482a90e824812449c05f0ae2224c06080b303ce24a4470495180260014880492980b6015c1e48d1d029635f2472c6490c862542449c88f0ae2224c02f8447018202cc44d81e71a86231435c84f11122030c05982e70042005c09391930042005c093888511ca071462e49258dda1c4a02fc05f1115248e32385c4923f0b841b6491d879e3422462c6491a85017e19f805e916f016c1e483cf1929017e44784f10ae223146ac88b7111e1c3c26a8025002e0eac6c3891f123a248c485888101ba030c059805b00ae005c01188bd045e08ac114805f049e093449286071252112c6dd838f025e33fc6798cdb076e0bac3e8828b1ff62faa097c131025e3daa6ddccfd22ca052c9064d8780b635fe1e483cf1c6122de45b88cd1185356644788c50e1e016402b8021002e33940a3812718e1338e3a587d1076124468818088921b009400b85bf07550c7e379831f0e252316447857111c24b941e4805b00ae019c4628d1c911f21846ac89111e66223c48685711126486467188b706ce38b2671cd591222243402c8017004648641108ce31c5a36241b582511b79338e126824f19c60dac6cc4d59911e22f2488c91106424862488c88f121a1bcc45e87111126030405981e70186005c0118e2d049a093c67182210c12245c1778d58911f24342b892190de21c444888f3306ce223a488c0c10166016c02c80170046079c1e48d5b1bbe221c6a1824d0c122442447c05b00b20f246ad8ddf1a863c6c4474d5b80b6015c1e48d19029635ea6a1c89b089a228a466c609117a1134466494d9fba1d2c11a881e922308846d6490d8de2393a45bc6050c1222dc486844d122208bc4a6493186e243c2463c05b00b236141288db8917701646c382511b7522de30288c68ae3222c06088bb0166079c2b888b71262015c0a7815719a2356c66a4931926235fc6ad8d809263015c0a58d211ab6349245bc8bb018202cc0f386f10ae2005c011822125ae24c4671824d116d338e02b8ce30296350a975c24f02aa318a498c93125d31bc496a52d7802e008471692e925ad38b602c805719da052c6a748bb8de215c402c80570042005c45d8e2d19da222c0a38c7b25d34b540934d5b818a02cc6ad4e2d8042005c96a81271c5a4b5e02c8057029e055461648bb8ae21bc445d8e4f9c9e4b5602d805708e6133a727c9311c5b226c44a84d7112524c649884df09b6247a498c93109ca2472486c90d045e24fa6adc60908d122ee45d831f0ae2016c02b8021002e356c69086f1099e1c4423981271966051c447860525a9356e45d85711ab60c7c06280b300b6015c01080170de2133c2398127187238b44478f1b08d138b602b815119a60dac8ed824f116d356e18f80c5018202cc02d80570042005c67784691e36223c0a3814b0de2133c2398eb1024e078462c4c518f7e0e52447c8871c5a223a45dd2190ae315c44458d5b117530c6628814b02a230c2628cc51028e332a6d9c23d0ef604ea6c8c021002e049a6adc0c50182158427884b10db2393c96b870f1e4636cc291871d018a030c02d80590c92190c34685ff01861924059865105da193402b8021002e049c6c892df1ab53c8e6778f22a5af1b6406280b30e264b5c234852320e1393e06280c10ac213c425886d90166008400b81e703c2149438e8cef1b66393c0938c8e9c9f015c709c1471a0136ce387831f1b6622da45dc4f11175341624d871c99df0314059864908d122ee36c86f11a0a1c4c45d8e4f10b302cc062846910b241c245dc88b0de23414389805700b6134c02c86d119de031405992d724b211a435786010c120db445d824f1c253416445870f1a09349e0a3814b18b534160108017024e34140a38cc09a0b015c6934c919a0a051c6484cef80b2015c010801719de051c0938c7ca5cf464440b52e58de21c4a971c71d25c3005c011864d0ca2088a48bc91f1126071c48b52df8296054461b52dd80b6016433a85fe8ae315c445b4d518ff21242462c8870e1e008400b814b028e13c4093836718b915c646284d50e1e15c418f8d5100ce2382963c53103c136ce00b80231b660884969805900ce242c492822f1bcd35463768059002e008c4478d511b6608849698de71c5b08bc44f4d5191261b6406280b300b6016423492c70c921acc33a889f045e378c1e28dd91043100c38e45718db2031405988b70ae2354496e889b038a221441080c3016601646d98de7049e38b4173828d1d5d) (ReplayFast.packedGroup 6 0x7d45eb45ff919e1cf42ff805b00b231d406280b308d21abc4618c828e7b0f241e283cb164e1cf465e8cb7193e33042bd91028e7b0f14467873d188a2c9c62048c3849e230a622c3c50792311464c4c499136019c4614c45988a23946344c4580b231e461dc24d11851cf61e283cb07921cf2486c0c1004205ac20390f28e7b2c9c02c8057247e1cf465d8cb518fa30ec64e858717e6243462d8d2707e231b406c8fdd10f6437c658803b03da1d344478375189203ec39a473da47e2c9c02c80570a8a1cf461b8c79193232cc5f9890d0afa31a44478c57188a036496f80fb1fba3f9e7b188508e7b2c9c02b857b0afe326c61c8c59121a052c203888f17ba064462381f582e222120f9c1f503e61cf27bbc7010e7a216a467c563119d35663eb8f8d1dca3e3c004813499271c1c4524c818b36171a4a7c6d10d96133a49bc49b20e1245e239849e8b9f03fc38e412f8c2a184c2cd85c881ff030c05986ab0c2a193c17540fd85421d943b592c30e6a3d742e985cf01fa03fc11b873d025e216c38088a4919f112402f805900ae324c48b8937119e3f9c27b849b129e35641e28f77232e374c6408d0ca32f1b74837c0c5016640e27bbc05f09ee126c36e8fe71eee41c460ac0c1016601646b68dd3194207841b58c149eef031406180c1016601642348d6d1ba63b0c65081e1182b06241268e1b06be05b47bb8c149ab3017c27b849b018a030c06080b300b601646ac906f08d237746bc824d1d8632840f081891c460d7c0b68c1d1eef0a847bb506f80be13dc24d86dd2145356636e906f20e2016c02c80571ab141be06280b300b6016402b84691ab3377468b8c81849a052c443494f922e233c02f84f709361b7449b84490046253c1e28c8120de4412640c05f09ee126c36e80c50166016c81c8daa929f245c467805f09ee126c7f389370892253c48b88cf00be324c27b86dd126e008c88285bb064e0be4943494f8dba031405990391b4d233e2248c81079631fc64083cb078a24dc48b844900be031405980590046253c2348de51cd648346d8824d119d253e64083cb078a24dc48b844900be01640119203129e356473a9197241b170c8824e759cd6496473a520380b2008c3019105232f233c82bd057049a09446f286af1b79415e6c48db1049e1abc6cc4d5987960f1402c85d116de37948818dd49903017c6ac89370892017c06280b300b6016473f8ddf08d21abc6408e249d2f1be496a490b818a02cc1e283cb1ce63a4474b846907e2242c7474e5799de1c7249bc917089224dc02f8d5900b63a0c6778baf00be3a2464bcd0509ed24de224805f078a0f2c49b8e73174639bc677905709ed24de1e5805f122e3f9c2248e91080633bc5de871c922f112449b8c97078a2c9c65b9103193d242e1ba8427018a03042e689170ac213e448583b8992f24dc2ffc05b195517ee2ff86cb0bf524de224805f018a02cc02d8c97194a11a472b84d509c6135c49b915f8a5a455a791c3f717ad395e02c805b18ea32943578c831903093c6404c9788920f141e58b271882326464b8e57259a31a272bc05918f2093402f8c809943030405981e6992f016463c805f0b8631a41268c81919e31fe7808706964f009400b86dd0db60eac5934c41818a02cc23486af24b201648418c731942320406d824f1882395c64b4c4180b231cc2e882a9085e015c61980c5016611a43498cef01860304010802300f60dd495186170c3631fc135826d1f361c7479181a30a6205ac6204e5787e641c2649c449018a02cc02d8e57191e32345928469078a322c6499083880641c272bc4491cae420c224805b22be2e5471f8e4d078a33bc4108e34a2bf016c22483cb07a238f45c88e31220733bc41051019caa0f2c721508380be016c27b849d0dba356c42c8e369caf017c02b8e5709ca383c1e2908309ee127467e90f182963572841cd030296358a72bc44900be0314059805b00b2015c84188a509c638fc6818dc91c9a358c1e2819f08d2036471a8e550d461abc1f88e571c22392421785d1049e0dd496283b8a107112402f80c50166016c27b86dd093a126c6ad8e37207341c42344e379c6e0f147214ffb80b6016402b83c5007a370c67f8d5f1c160aa406c819f00d21d2c3a68753221a1d643db8e3b05ae0fdc0e280891819356e71e8d29878a38ca5f9c025002e40e24aad2c5001a0ee24a3c05b00b2370c96786af1c8523962e192cc8e1305e438448c5918a34a40ba8bf6918b05e40b78bf2916f1c7489f88e488930f3c1e983c9089a017c02d8057089222dc4628d5b1fce34240a58d6a918b017c06080b303c2062c89f88c50dba251a45bc449079e0f4c1e4844d00be0304059805b00ae3dac70281e1116e051c59d8d191a3a255468448b78792112402b83d31ed6381406080b303c20f3c226805f00b622dc6558b29194e255627b89550a5e16fc38e4f6b82a2052c8cb4e0580b6015c667814718a9255636e805f018202cc0f0852f128f1c74472c64911ca25544a38597251a1c1a462c05b004a005c27b83ab1cc1112646284489b0f103438e45b58a46223a227c87f103d11261e783d307921124227844d00be016c452870710ba218c42d8865104a20c474e881d0ade16d444e8e051c9e13dc6c38e609c9f11cc296915e9c0b3a2473283a309ed16d645185b5113e)))) (q (q (ReplayFast.packedGroup 6 0x93c4aa8e8a988310b461b48b783223a5c03083c5079221ac0d3842d116e3104230823384663262620c649164e46446208e6f0e1e325a620c87b00b6016449b8dd91d16388435385fb25e639e249bd1910e1e24dc27b4b27964e32646208c9e916f064474b8061078a0f24435842d018a02cc61b8469193201841e283c9018a02cc0c88e97085a21ac61b84691cde14cc45b8f86986f069c26a856309e613bc45288950e0e21743fc848d08de11b409a853f10261dfa45bc05b00ae1be426984951b2121ae06280b300b2015c010801719fa2ce46868c3319ce344c43584690ac614a42c38ccd01b20684090816d03961e3c3a7871d1fba4b8466e486b8e1e015c59c846109ee126c83743af8296161c6ae4233993a3a5a030ce970042005c7a492dd195208cc294806125ae32da030ce97188a1c3c0c888b7195208cc61b81a70a5210b496e84d500b2173c1d7886b080e0ff463c8c87195e01ec1ba806090d701645ed8bcd17a20fc42c38bd9179201ec0a58e8a875f4b742168529186e069c38785cf18d20fc4230858701a200dc03a81a7085a016430a86130b8617344358c4f00ce052c62683af1895313e02c8e8b18c20944443486b80b231bc6278c8518c6052c435900f1fb931a66348c86986f14a496e805725ae30da119cca9032222dc2168c4525ba0e2c74b805725de310461b81a725fe2f6c07ec40d20d10186150824f01b63a2c7c780611f1a03f41dc800f04663e8297fd2dd071631043878c69190e03fc38e84991dad31a6068803700b231e400b8023049e0a841d7879718d209b497ec5c3043d4bbe96e92f9196d32a61e488b698cf1cfc22a48b7988a4b741c58e9709aa064402d8e7319523294655870f18ce158c2268ed7093222da633c05b19564bd43878057186a069c21180dd00b231d49778f8f0eda1e6c3fa8c6708aa1a4c30a4c678b86319c12681ed1db208dc62a830325f70d9c19252f580b2016c63a82a10552320c65683650d4a4b12977c05b00ea01ec5eb83fd194532a66548e96a59b19642ea520d8cb247da739c4031ce53116622920d1ce5311674b805b188a127464683c9191d3116622920d9d2e016c24c920d1b223232906c0171d2e1264298840300420f240948c8ea20b1b3c26950e787960f4471847458e8a12227b0c0c10166062c0f04e9783223a4629991d29d17036c12782a11d0f207c3ea874b000601a273dd2dd0e3939ce96e92d69cd30f246594e5d80b6393672e83cb0792393272ece3f07a638f2716ce6507a23a22700cbab07a22e726bdc3c5079639ca6b7cba91aa30f3c5ce48cf8c924b12176c3cb07923a420fac65105d9064606181f51aa206441e483c5079634ec29488cf1ade39342c890a31d8535be1e283cb0a5234ec96b8d3b018602cc73986af1ccd233e0c881f51aa2233a60bc1f10449233e1e283cb1a76305c4674d3ba5ba2e8260bc3cb078a030c02c805700461c742028e711a1e375470e857f07ea036c1508d6f1cd2067c32886430816109c1358c171d0e3802467c3cb078a0f247488bb91cd61c7432485bf1d2e349a0c8c19103ea354402d80570046233c2ff873d1a760f441e98e5f1a2e48340a78e2d1b5534ee02d85ff1cfe2eac1e792f51cc1233e6a8805b1cba233c7444bad854a3e22467cd5100ae016c72e8d1903ea06445d6857f1af6052c06c8bab00b2377c2bb88cf004634ec7ee8dad107e45ec8824d3b80ae016c68c857f1af6067c0a580d900b2377c06180c101661d2c3a88791039607340b6835f1fbe3894150884f06060d7482390e71d1634ec88681711cf60fdc60f4e5d87a207d46a88bad0aee016c72e8e65175e4b5a740c24d1ec139761e881f51aa22eb42bb8e5d00b63a045ce90709d034b748384e5d87a207d46a88bad0afe15dc46780c30166016c7408d6b173a39748768e679d960baa72ec05b00ae34240cf814b01b22e7402c8dd1109e093c1818e5d06be073438e878f08161d3c9168c129cbb016c02c8dd105422e7406180c10046411c733871d07ea1944321840b1cba09ac609842b1bfe3a1e01b92cc9d0307d46a892ef1759361673180db00b601646c28c01007609ec4218fc300d1398e15f824f118d2eb602d8e87175a0f441e98e631d024be620192d6a5eb14a497a52f7a2863ed297acd910e3a19242df8e96a5e7174444f52f18c961c721d7c2a103da09ec3cb808b075e1d6c3cd8238a5df101496e8ebea5db1bb43884e979d2e4ba430552dd804a005c36e86db07554b5e202871ca59b09cc3cb52c5818602cc17752039a4e1c728c8c021002e46428cbc021002e433c09351918dba049a881c70f0c9a192430a4e1f87ea1c726a8c191193a07d2693c025002e19341d54cc19ad60f246b64cb19cda161c6b84ca9893a364264ec4ef1b2131b68758e1e9893193430a4c45804a005c4a1d13f0755174e02f89410ba61744380888b10b646444a14c3b987636c2621c3c50792031405980591ce639ac6ea84690d5e230c70e490d8a5a245a39ec05b00b2377c1e98ddc8bff3a0c1e98e88832306440fac8cf1891064639e805b032232941e983cf00b6015c61a8ca9194e15f462a814b1956323438788a5247e22542a788a71f6a354442e419180b61cf465485ff0af6329c1e88c9500b6015c61a857b194e053c2bf8c550a8a24342038c430322) (ReplayFast.packedGroup 6 0x30041e987090aee01840a880d9110a067c1b281cb0f1e1de482888569803158c625488580b6015c59d8d191a3a1c3c29885ce90fb1c240c8806100b638f41b28115018602cc8c982e68e1315dc0308151110915de0c8806102a20364059805b00b2005c0b6817902de15dc6ee8c1d1a72027c13687091f2e0a0c6d58e031fba07b41528ff68e13016c02c8ddd1c461c247ce874b0f460cc48d68e028aef01840bc816d02a2036402d80b300b2015c00b83cf07a615dc43e8b3b19fe33a45f78d091a32347404f840d0e1e0ff413685cf1a2a33dc384807b083e3e74127874b0ea6207c3db81bf05a121f6010816d018201841e7857702d605e402d805910fa30046e8840f00b601642918b6d0e3921f603080f5018205b401083cf0aee05ac1e9817902a2016c43e8c0d18462c6c60f870f0a46173c6048c139fce3e72454c523082d21f60c8887d0166005c04f8651018200840b5852300b60ff46b7871c90fb02cc00b809f0ca20304010816b0a4639ec208470980b60a8415285b5866237ca2bbc16f00b62d1c46280fd1a6908a60c8806102a2016c71e8c4b11350646114819f00ae016c0d08d1b033a331c59d806102a204542da8ebf0aee06442058199110916d602b805b167603140598cef08d234742da9070845301840a880d90072031406080b300b600846278cef08d2314c63487090e3a14b42988523080605ac462887d1162304c1c682290eb6310461186af1812093c454422982a2036401c805b00ae1d3c0348f9d045234743578cf684531de407a885704521cda609c05b00ae304c6848d3520323102459cfc31f391c2608a805b00ae1b6c38c92dd16762e7458d819901ea05e43848391116531a606280b308d233bc0a8805b00ae0fdc204871d16762e9c03d8baf0d5e1a8c5c28bb108563a2a629c0c5016611a402d806100b22db46298c01081241c46f14c5380ae016c02c8ce901ea00e4620875b0ef22142463ce6300b6231c1268d94989f0184629878f18d21d3c0a8805b00b2015c6278ce9190703d483d4c4f989e054406c81151f3a3f7464186ad110a030c059805b2326118420382eb21d91ab62c086ac9907016c00b802321f22d6a634c06102a2045487981911109315600b905a98a7158c030815101b2072c0c8c0c102da008402d8061189e23140b5851f02f23034629840518260f4460f8c230af61c3c0c84c5380b62c6c38e4c4f82de05b402d80c1004214a42038c4f02d6314c5ce86ac98a70fdc294805b07a2314c3638bab0af61452629c5290d59313e02d8b470d59312e2b48448988305e46204c498166005c142809e988b01e40f887349883034c04445078a0e428a61bc52903c130d629490a2986705e48454c15807e034c38449558da2129249bc4f7110714b43efc47309491e5e20490708e8f1aac76146ad88161c72119c05b00b21be42fe41918e3630542c64123a3be1a5a030ce9700b6016411987df079e01846e18c751bba2db46f1870f0246305438e406184663a5c356879700c2160402d919716521c72030c7970d5a08cc0308e9700b606443a38883175e32ac4aa8d7c9107016c441893718a9220e05980c103c23b5c49b8eb10a6212923a3c23300c2016c71b8b9110b2357a0c8c0c50f2e02cc23486930d5a1f7c01e823300c23a5c0c8805b037a03640d087471c6e251c70792590d5e01a47228ffb0e9610c41548883103d1d1e0d080d9018a02cc234805b00ae1d1c61a8cab02964bd492c86af195a320c218824f00d21d2c8ff881f194601d47914747a3221d1a3cbc6ad0fbe0f3c11980611d2e016c6528d6f0e8d048e01080170936048c29584f68e8f008400b8d05024d1ab635687df007a0f3c11980611d2e064406180b300b6015c0118d5b1c6e33fc35483f5107e069c71d8d5f0ca2190c205842901b209ac6068df9054a1e5c13982eb1c151ab63ef83cf04663a5c02d805718663474741883f1afa052c06180b300b6221c127824d1c5236bc35687469867440c74b4c158d52312245bc27b011520fe2c38cee8fbf08cc0308e970322016c02b8e31192a2e7468481a70fbe397c06e84231cca1c3c45b8c151ad6160c38e883f00b601646e880ff1c32093c1508c330c9233cc11c483f80b601646e8802303e207b46ff8da5050e20fa619c05b00b23744150879b1eba3e3c90580751bfe304c1448f4e982b016c72f842300ae34240a58c36916f016c72f80571a1222dc66085690296226a45bc0c1016624a23efc05b00c208cc7188e97192a1f7c49b8e6490d7166c2e247df80c208cc02d80571a123a5c2c38d6b0296111c71884d51cca0f5438787df114a0ebe43187068467018474b805b00ae0f141e4886b116e08cc6ad83af19f908ce45b83c9078a018411988b710d60f140308e9700ae161c60a8c330296314a60ace97116e118429483c500c2464460a871d1d2e0f1403088b70b0e21ac0a58d730e1e11846244c1580ae344c3878c49232d2c9e1508f72916f21ac1e483c500c23a5c02b88b7164e30540a58d0d126e344a60ad191188230546b68da71ec24b8a620d19119de24dc6b989559ec21c7249bc0c5016624dc23448b780b6015c6ad8b8f1c6e33f442c90f090d70f241e28191085a018474b80c50166016c02c886b034e22dc6ad8e371b82310423492590d5e499470485d101b6)) (q (ReplayFast.packedGroup 6 0x38cc3a987b70e961f847b680c5018602cc02d802308d2496434986af24ca382421785d10546093c1698f890cca09b48fc8df680c7018406280b300b6016402b80f900c62e446e18cff028e08a40e78d7f1c6e38f42c3846924b21a4c4a386af1c8a382c15180db1f3a1d4c3db82d706be085483841cf80b6018c721822900c2015c02d806319fe051c02c8dc301f200e400b8023039e38f406e838d0e963f748d48d9e871b018c030805700b633fc0a3803901f208a40e78e3d01ba0e342be8e41034e108c2c18b910892382c1b488cf0e39112602d80591b86093c150844e871b018c02d8061007203e402b8cff028e08a40e78e3d01ba01646e1838d1c82069c21184491c161c241508f9d089e1d2a224c06300c2015c02d8cff028e03d407c838d1c82069c06080b306d207940b6813500c6016c030803901f2015c67f81470452073c71e80dd01ea01646e187771dca3d7c3a8811b1fba12145f98d9e871b018c02d8061007203e402b8cff028e08a40e78e3d09aa14cc02f844912820e3402d8e0b037a0da448c83630f861c1a1c6c06100ae016c0318cff028e00e407c8229039e38f4299844900b2230c6e141cf80ae016c67f80c5018202cc2c381cf08d2496460683f10d26251c3578e4500ea034471d80691c160a8c215874b0e9a1d4c40f87590f6e069c16b8e4106be4292114c05b00c62e4407c8e4d2202064643e885880c703e4030805b00ae08a40c88063071a476c71283d31c4638a402d81cf1812034402c8db90aee1d347ee88e51b2915de068805b00721d64044808b11ca05d46ca8d3104ee16d21c6c06303224b7407c806101fa0e340a380db0182016c02c873d0bfe308c1f88de31cfa0a847ce874b0e9a1d641b390a50aee3a3239ec38d028e036c114803900b61f7c39e8f9d0e9a1d644728891183a0f4c60f47df8fbe239446347df88060fc40a380db25ba00e4034874b0e9a1d644728d85054222443ef90711d91224602d8089011605d445b82731a5a0cc46c647df80b6308460d8577834e47fa1c6c0db0072016c02c8057002e008c6748d19049e0f4c0aa8d1700d234743a68759039e2fbc045826d04f64bf466f41cfa5ba03142048f8480c7064496e806101f208a401c805b00ae20fc1c688e5118e15dc0a3806319ee015c02d805919d2239466f81ed05421c3c96e80c101660d9c97d81df060605b411b87990eb21f7c5f7840f039d1f7e13d80868aef018407c822900b6064496e883f071a2394463870f0072015c2bb80dd00d21d2c3ba87df118233dc07a836719424bec2be83031c4e069c09947df80b64b7441f838d11ca1c3c114803900b2015c67480f501ba231c034874b0eea015c02d805919d20d9c97d8ca1060615f409981a71bc115de07c805b03224b7441f822900b237744608e22871b08a41c6814710f60d9c650857d028e016c02c8de31d0638a474682a101ba3e740d390c2871b016c02b8d1c832303e402d838d032238b441f837c871b03e40308115018202cc02d838d060e15dc76b81e10a5e1f7a2bbc05b01f20e341838d6f0b061c7407c836701f2016c030838d060e1c3c2bb8147114a135408a8891114248fc44a48a18e0e217441288a1066e2222450c64f0c8a227494088a08aef016c02b891d1a2d0e3602d8577107e0e3443ec57f23a50e3602d857719de0e3241fc0c1016620fc2c38eaf03c115de36e90a11c010e3606080b30e3a3b0496342298186016c1b5838d04524b740c88fdf1add0e361b588ce86fb39941e78e8283eb19240fa4307860e0f4c1e88e5e860f39841e78e7e84530dac38e8215818202cc298837c839f435c650419180b62eba07cc06100b603e46af81911aae073c114828f00b62d3c38e8409081a0852114c05b169e030c0598017013e14c46be871d0d560baa0e7c05b00722fdc06881cf04521d6c0444229839e016c5fb80d100ae333c07a80591a96045470280390e9e1dc47ee811b1a8212146be8bf321d608566b583cf1af1073e02d8bf7118a030c059805b06ca0cc46a98fd700b2016c6a581f1054a034412a87a90ebe210a0c8c06100b603e402c8d4b022a38147ce82a10e961e8c0c881cf17ee231419891af1aa5073e03080f900b606440b681151c0a01646a58f9d0ea61edc150824f01b602cc00b809f04da0ce4168419180b6015c66780f5022a381402c8d4b1f3a1d2c3a687951ebe1d6406d8039023612140c88d79039e35ac1c68089188a2fdc6a98fcb1a821cc403d83f71aed073e02d840701122fda0c8c05900b6352c12780db0166009400b8447079e33046be8bf3075635042d781ed011208545fb826d04de103404f8d530662064a07cc0610072016c02c805701b205440c88577045221f405480ab033e33fc6748d1719ee0f3c1e98c011f3a093c6848d191a3a1d2c3a687510eaa1c3c7b68f5f0f2a1e443fa81cf1826121408d800f01f208dc18388a49827015c02d805919d2009400b8bf30756337c2d781ed08aa0b3410a487d80c2054402d805900ae21f46ee8d171c46221607a8c1290fb01840a880d90072016c02c8057079e30040e5878f0e9e1dc403488c7110a3e746748dd110fa378a442c05b00ae38647148cf710fb2fcc07a848502351c2602d8059259e370a114c06100b60454384887d110a2e441148d7f0a5641a4879488590fa) (q (ReplayFast.packedGroup 6 0x21ec03183c503e6064407a80f9022a031405980590e1211a444184f70e1e017c6b98dd9034e10b406c88850faa388415486a71cf11c26030814710f6018c1e281f3032203d407c80c300b2158c2bd85810e1a067c06c85d31bae221439a87088ba7158c030814700c60f140c884d501ea04542168229247e1dfc2798895102622942e9853e8e1b01646b88d491ae6069c21687451d16355234dc0c501861a7c34645778a5a129224cc64d089f1b6c75241f3832203e424c870f00c207cc0a2888b09aa016c02b844f113613dc649849310ca20742b683270a664572227c56303e60364030819101f212643878145033e03d409a87790f1e07341af832a83e7064407c84990e1e222c26a806100b6016401280170aee07cc0a388a5089e0eac5f9859b0c061be4300888711461c1c32988630e861a6c12782511a79113e0308115247e018407c8191111612640a3870f09aa113a0f9c57701f2064424c870f11164b7426a8061107e23940a381f31122113e2b88eff192507ce1c580c3004a005c1d58603110e3b0c0f9844f117515de2bb814700c115de07c819125ba1264387888b09aa018408a88a5113e1b8c3808865103a15c4294923f240515c626a8573113512660308147032215c427880f9032215c4386849911160e2c26a805b00ae2254279889b00be14cc269846b09121fe440c85728ae315c40c892dd09ee349c75245718932222c0c884d5112e226c649857110c912661c5819109aa018407a8115028a067c2bb8563114213dc649849910ba04d44128ee50ea2393c44e803901b201a492e88890ca2433a450c061028a4b740c884f11a4e1c7420185fe8aef01840a28191113613cc03081451136067c1c5819109aa03d40318025002e229444b83ab112a04d43bf8813114e2284382842d0aee14fa453c6df0dc64b4c44f48a1832201840a288a5112e22541c584d50e0a217442d87f91d3a228439288a6916303643ea48a180b6015c37b854f09a611ac244489780c2224608a923e8e931d24390488b8792018a43ec70f0c291cc63ab83750e612166288816a90af1b1c3efc6c309a508c60cf82308f87086c2e4474784aa1ea49054745818a02cc38786af01fe11a430a873d8b024582384c19f01ea1c243bc878f039607340bc835f18323f7c60347358ac6067c06c80c30166005c20387090ef23b943c78751039607347ee816d06be027c23082ef17060a446c94709845231b473b45ff80c60f240c8806101ea17fc24c840d10a2036401c80590eee3b943ac8751188201a46018c25049a2fcc5fd45ff80c60f241e2819109aa03e403080c1004239bc38785310a4614b40b58d3720be05bc45a88b10ba71c1c2bbc46d0e89113e1268d9685db4b745cf41f3857e01641278de711762fcc6e941cf8186073a0c8c19100c60f241e583c503e614a41768d3b00c203e40618591089e073c715444f80b237940a388c083e70644030814700c60f1401c83cb01ea045402c844f10f63a442bb923f0a9e151444a88a7112e11b424487f7100a13fc280842706ea068c09a87770efe1e0c39a87db07721b9c0f9903d1a9d16d60bc816f17e915de03183cb078a34ec73884051d49113e43e81919d220644030814700be22920c8c06307960f1469d80c50166113c23481911886100c838806303223a4422783cb1886100c1e48059004a005c6f4890b127e174c4a14191889e018c1e58061028e0f2402c870710ca20742bb8d7b1bd20fc42038e8f1852109c1ba81910ae515de06280b3089e11a43498061028e018c1e483c5079603d402c86af0aee38746ea8e751f3a0a8421785d10e961dd43f0822925ee19a22bbc06307960314059844f08d201840a383c9022a100c8ab805917e6415c443444f80c2018c1e483c50796045402d805705da39ac2658533089e31fc2bb444f80ae016c26580c50182113a2bbc0591bca2fcc61d4571903a15ca227d16b111615821fdc5290b2108c606f87d4839f1d1c38e40f980c203e40318057039e2cdc1e283c919fa4be470941cf80c2051c07c4191807e01d407a819f1882034c3ad87570ef21cdc40f8231026503e607c8065110d03e603183c900b6016407c81911ab6371c7288fdd11ca36820c8c06101f2018c1e283cb018a030c059805b00b239cc71b8e35171e37047ee8f9d1b3a38247ec86af051a435423440f980c60f2403080390186016c02c805700461d2c3a687c70eb203e471b8dcd1a0e394407a83f1080e392c608842706ea0f740458c450c2e09b41358dfc81f303e40c881cf25ba0fec10ac3f90e39073e03080630792015c68080f500b2371c72e874d1ebe1d2c01c8e4700f60dd43988c451b4237ec5f984850932046c0b68c4925c2105a0c8c0f9039e4b7406280b30322161c8418468839f1d2c3ba874d00c200e403183cb00b2015c43d844f042a358c6818dc907e2215c0cf80f51c92109c1ba81ce889f018402b874b0eea018c1e48d611a0211260cf838d81ea04d20e7c1cf0e690856030805725ba1d343ac8063079200e41e5840521aa226c203838d042a14cc2b88f0119250e366658c4117d50856030874b0eea03d410a8d650453069c09a421580c203d47f341cf8462207a07cc74b0eea018c1e483c50796018402b8e351c6633f407a80f90b0e21446ae40f980c60f1402c8dc10792) (ReplayFast.packedGroup 6 0x189466288371a3f209c9404d1d822e21ba68dc01f0441346661889809a23344452a4d1788c207a268ad1111a273c743814d1194ae296c8888d0f8b2e45644054d0d84b6020c1708d0b07de00941c2838706f23434687871907e61ad435c832d068a1b5c2f087689a1f106c232909a9a1b0b846858083012a426a685c45d087e1ad2684c2b5252e46e2683ceff0e0d33fe8ba862499fb450c38246278b3219743134cf98cae1d2267bc3310a4633d628b8cf38d8e1c72677c6571e8d33ae029841a99d326e419c8a6099cf20cc43b872299c330c44c24cdf937a0ce45324cdd874e08642e44cd190be3ed2667c1a903bd33360d480cc999326c419c8a5891c301844704cc7906e209c2d94cc593560ce45294cc185560bba65dc7f9106a122435f8624996b296c19c89b29963088414d4caf935a0ce452a4cad936e0ce452f4cab838e2562654c6b50d720adc3018690994b06a40f24ca383f20882650cc59196615a465d4c9f856e1a3264ec9b922a226f262bc4d518ae15942b591fb090e316a62bcc571cda159c6b64c998dc21b945284c979e623a645284c9586462e52649ca6314be296c5328f310b2e44643124c57890e32d42b38c56990f136426d8988990b06a40f048ab91560ce446d4c7f82ae3daa636c0dd256931a621592a298a706847df4745887e1d12627c6e72599312e06e9002989301d49534c4381c64662620c0d9208130ee21191fc9867069c87f4c29884a3d92612c0dd1de50df6223837c83e719140f94c2381d6436245bc041116d308632b9194983f069494f4c1d8a4649ca60dc6dd250d306621792049827035c0444c11855e47d2606c0ef1fb1302601f90fa980f035c85d486d81c221b2601c2a71f4d21a601b886892a314944a844758a4211d2444c053111121ee20f887a8d1306d43444c01836a21625fdc03f18812fe62988d4297ef14a492245ed8dee17b25fac1bb208d2fce292913a97e304248704bef8c8e448a421c0d110852fb6320914e839f177c0e74beb89e24ba2287c1b50a1d2c9e2cc862495e31744399495182ca14624a3c1651287145c36a83349283111415b80cc923b217c38148f783b649f223ac16508e920f60fb82408f5f192447d87af0ca2235416588b88f5f01d403c891d11f6192c31f864711aa23dc477911d107a1ebc13f820f117124764a0891d0ca223524a0c64311ed247645c807500f2247449f883d0f5e09fc107864d11dd24fe03d807922a20d14483491d866e237248cc20f2319242e156824691cb00b400d82208ecf1d9c000800d21dd233e080801b005e231e8af83aa918b07dc12248c3801a0ec2460c59d0c82171a45dc69d23be1c1a45ac0db0e6522ce1b391d6914f0dc41da48a5887e0adc318868a8e67254439948a3888a06ec39685609143013c094489f9c96396c30d8dfc913b0cec50945b58b6a2fe4695489b81de03ac2c7437d87920df244bc89715e6195457b48978cb2195c57848958df6166c2fb4891866a0a0477b488f8dfa130c18e488ba4be1a62444c2810b86221e0fc821e88eb11d428b48858dae0dec441c5a700651d26370874890f70dcc1ed479f8bc64aba3a2c63124011cc62a691268e1307fc78642878b86014c10f828710411a2621e85110ac11a1e0848f588bff26844d1820f1365174e07581df03ce0b9c17785cf8a564bc22c0c01f06f24ada2b8c1b706b90f3634380cb0d1107ce1318294839f1b2c36286d11e7a0ab412141919faa057a07fc04d013d03e61e6804301ae10841b892bd0fa63e343df87ef072a136c22840c18dc61654946870280c7174495c406180ae018c07f806107960f141e48d0f1ce63482030c0ff01f2018c0e78061078a07cc1e48057018a02cc0608581078a0f2406085710321030606080b300ae14c42e781e119a1173e0f98057107e100c6664191878a07cc02b80c5016606442c0c469107e41c466a4191878a07cc1e48057018202cc02c819119d633446918bf111ca32840f0870f0b9e33841af816d1fc233e2030c1cf00ae03fc07c806300c2016401c83c5079205440f985810ba6395c6758d2317e21c3c2e78c41116633e22e9c1f300ae016438d8523111e174c20183f319ce344c5f68cc51a161d1403a8427164e33d22e9c52d00b2015c0c88ceb1a462fc466483f917e601d462080f71a3e1cc467045818b02103420481908b030f140f98057018a02cc2c08469080e41c46894581878a15c60f9906903210bb62988198839f03fc0318061039e0f140f980390b0215ec2c3856300ae1c743568405199a34445f680d902a2068461941f380ae4b7459c41cf80c603fc0c8852900ae03e4030811500720f24691870f039e334496f80ff00c6015c1e48d2303224b740f985cf19f107ce07f805700c60f2402c88c119d5073e387805700b233ac29492dd11ca338412681ed039e33e406d82a10e3a19242df860b081e17345f882390f3e22da0c8c057078a0f2468640ff80c6016c0c881f3078a0f24384857101fe33042be8cb1034e174a07fc571032203e403183c5079207cc3848e6f0e1e0bb402c8dd300c2051c0cf88850ba6386c73680ff0aea1c722b8c19101f2018c1e283c903e61c24737870f00c2051c26a811509ee324c2398865094a20742ff85708e130644384883f0e6b161c36e870d8db213da384c061028e))))) (q (q (q (ReplayFast.packedGroup 6 0x344c5484d49836204240b54d4195721b845478ab5153614dc3de8a70984f03b42344aad984e0d1435e8caf0db63a941a2825f04b63bbc12983d719d235044d884d90dee3bbc12983d71a920d4c4d38e9910ba20d49358625155a26d26a4c6db04a60f5c329843f114a188c1f7859b106e0e1442f86d71d320be44d34d418672296452b84d91a6e49ac311862514ba194c556c593155934de236883710761fec4068d40955b1bd43008353048105de18c805519ee3bbc1eb8aad02ed327637087228d7b26ec19c8a6282ef094c35e85290e3a1b0c35e8ea91a9205dc5438a831a722a120bbcea91a9605dc4dd89bd1a6e32720bbcea902ee34e465c417795262afc236817722a1352e54889b9154e11b42cb862502ef20dc41d87fb101a44440bb8d2b0915352655c8ab7151e26dc54086e108da34ac6a1c70110ba1fe44038d409a57135426446bd9a561af453c8ce199c22a1a35ec6bd15422a7c54e8d39a2a234de370891d923a20da35ecd391a7613646a186bd1a6e26f26a1ca8b18422aaa35ec5970c4a20dc41d885f0ff620347988701152a1af46a0d11102ee122a69dca9318422afa69cca91157a2a9c687cd0f1a6134d626c8e9898af494c1f74aad984e41341ab834504a60f5c329843f0e56188c1f78aad19d220d41c2838706f202544248c570e32106c64fc4470d2d309e1a28cac955b0fbc01291b890d718142cd870a891b3c7c247431999ee05cc36c805507ae1c742948319091916de302886a891b309c65643198db21c742948319087e33dc0b9805504be096c77783d70b6e327c2468aac9a474a4c6984d19906a33264248696891b094c6918d191a1a33245358a99153a26c454485990c4e11b441b883b106a1fec417880d1092313c2828697078e05dc1e0848c999334346649151184220d453488491a67113434b4cc9952233245574d23957a2a544de8aa1150e2acc236865524d620dc41d88350ff62034424850509fe1a5c0bb856509152ab654d8ab515722a045478aad0a6e34c47d98cc2993f181464f4cc38dce196439045b78db21c74294817304a60f5c66185b6993f0c7c64f4d1994f233865418c2114f5332669892930c4d330e65c8d391a46330c6108a8b195229a2661ca7319522a9a65ccaab150e32a453b480ba31a1a6412585d68b6f0f5c0b986d90e3a14a41ff8aa515362ad455c8a81151e11b493788091016209c3a185b6993f09042fd45b7993e0afc14d820b0b6e32c61c88a70993f1a742268a7098bf03bc1774c279992337c6748d3718420ce452b431999ee015436c871d0a520ffc1f983188e171bbc2fb431999c20fbc00f8379070e097c12d8eef06321714110829b1a320bba18cc3ef070e0e1400f8173193e097c77783190c0a34d4658431999c20fbc7778d19063233241f7801f004a00bc0948387070a05cc64f8eef07ae309c6868d3724f21b643858c5f19720ccc37886d6997335a40b78d328e171c2c38784c8863305cc64f831898bf317c6618569197134e65358a97195229ea69bc9af184226e269ac6d90dde180436b82f91f6d2c3632b865d1619348e53c8c211505346605a8385005e1b6437884d324a60be40a14d0d8cae19745574c27957a26f45598a770caa1134613817d197133861f7802f070e0e1477783430de21b6436b82f918b7050c2694319956a2ae45568a8f153629c432c8537089a3a520b9c6d90dda1cbc21f83ef070a0e1c62d405599ee3bbc12983d71a1a05cc22e83e1087e0c6438c852907fe0fe435a86b10502015468c8d2b1a46172436886cb19c1348e6968caf1a4634d45458aab1a262aa269ac5970c4a337c19c883b135e2034698c46d24dd34b652b8a5514b2298c6898a649a572a04690ca8f15362adc55c8d1388da49bc3708d129a331bdc86340558502031412f80830c0e18242d686f1024a0154688c033060233fe23f86d6863310fc1f0845d019203143ef83189953165c67f928086331ad4654831899c313dc2644ca98506106c8b0801b07550c66141841b1a1a097c777808300660e9c12d90670e3a1ac436386c30d8a1844300835d063245723efd12d218d1da623f813f22b907168b2885c82e733dc686808307de00941c38379038a0a0c17182811efa345c2e487df0e320fcc3b483ef005e007c0948379004a094c1eb835706a249e40b9476987de0e141c38c5b06f20a042e482e3005e007c094802504b6094c04183d7195e0cb485f86d70dde1da4358870b24f2338262dc6ed18ad1f7e1f783790506020c171838504b63bbc20d90a9217e1f7a0e2ccf707de0de41c38385038a1b6c2e285c9050a316c1f986b519521cac62b4c5ba0e2106a0e2c25f19ee0fbc00f82210389315e19686d6838b0f5c67b8eef1a1a0fbc0128385070e0de4017801f0252097c68c829b07ee0ffc041825b012a033469081c482e732b40b98d23067226bc4dd89bd134e26b462b846d1d323c74937417394ae26a452c8a651a2214dc0b9817718b5348693c858c838b0a6c04a9279036e0cb41ab83510646071236fc0e31fe1071665782531a4234ac3ef86d70dbe348c62b81c50b2e189419c8837222e26ea0e2ca8b155607144d94d2b951e2a6c55b8ab91a4f14dc97b41c5838a14dc6b24d23867226c2690ca5918ae324a68cd06707fe0fcc14d92c90d7133866708d190b2e) (ReplayFast.packedGroup 6 0xf5c19d8a0b142a1b6c38e85291c8228246d388089c83281c6988a08928f19244a34e3b940a0cec4d64d9d9b3a20aa719c351237137de19d89b49af70cec4d949478a464584291894719ea0d146bd8df7195a148c897865319ea4a2c1eb89b3134626d42cb861f106e209c48c89a09bef37dc4a34e2b8b2a1b8c7564a498dc629224a3ce2b128e148c67a89ac9c63172c2e383a7228938b610789d49c5735ec4a38dae9c533f1c35c4e279fa61ae2712c6fb0639388e378922a928f148c8b089469c4311ec93845138a261b5a70ec0c703bd386e6ee861f136a36e632986070d61251e4a38db90a4633d429190671375251e6dc8523128e33d44db4d85866e297a4a3cdb90a4635ec70e84610b1213546c28e1b07ae251a70ec52319ea386c1eb89b109b2251e2cb89470bfe16ca70dcd851365386619b8a029c270cdc5054947904620a440a88632226094c4a38f311379383e049924a9b7335ec6dc4e0588c216326dccda51b72165c29183e307ae0cec3e1871d0d8e145c0b38e050c3e20dc41392811405381604188d305ba194c35a84651c070d040664e01957e19745584dff88c21ac26fecf75142937ee376872e9bf3268c19b89a89bef35ec1a287c29be71cbc329861e9bcf1b8c3814de3888e194c35a49478a4a251a6f0c6090d6122563018d930bf61adc44a8f4a870f00c400f83869b3f032c05c8d9e9bbb166432e861e9bb3419c44e4dd781de0b9a6dcc33b14151f0e19c87c29b5f0cec5024da790be45226d2c33b141d368619b8a0e9b3f0b9c68547c3867628021c3c38706f21f0a6cec7ff092136568b291669b27166c30185c69b1b147c38e470b8c0e1c2a6c2c52519eb059467a4d7b8a4601544a389429af310fc348494380aa250c7778d7901920fbc1c28d929af301544a18d851b2a36341f983ff0532086410b86db004a020c6bd8d7907c21ac401985bb06020cd474d8d6d1b3935e6041843f057a35e26ceceef005e1da41f780cb06b9365602a89431b0a00940418d8d07fe0fcc14b829905b623946ca8d97019206cc1f78ef91a35365e0b5909e9b2b0d5c6bd816b218e1b3c19a4d8d9286363406483ef070a01547778d93836606dc88283349b1b01546c68d91a29a0cd26c6c05512863614777816b005e0fbc06587df0ed20d726c2c2e1052a0a5c68583ff05220fbc364802f066a35f60d9816a9287148c8b089429af73df46be8d789287020c02a83e30a46250c6bd816711563df46bc829707ee35f615e86b49af7148c1f180830e3a0b848cf86c7052a0a5c28b809b02ce0d0496580cc9af33df48ce80cc9aef0fcc38e4d7387fe1c726b8c59b1adf1be436b4cf7816a33da6b6c6f70dad35a637c86009acb020c23c849f09420de408e80329ac3262c7598a509ab70fbc219841a9327138c27389929a7703241ae4cf782d602e401783ee997714b41d2913892570184495412f825e172a577c46d013a32ea0b9cf371565015602a8cf702e5031626c84dd15dd009601280c49a2b11842c44ce188da35a265dc4d91ab61c1a654c56f091606f408a919294970cac5ac41739a86094c1eb8ca902e6292c68a8d3b106a33844248a7d150632ec5434d3b8c4a165c5559151154d34565458a91152a454465d8815108d343e298906699c311b404e853107ae20dc41d87fb101a44440ac8197022a123c1c58bf9086635b265dc65722ee1a5c1c5844717f132e637487229497027429883d7151e2a0455c9067156e1b8452581591a29292e0cb8115231226120b9c25307ae05cc5258cb906a6343c6708d3b14fa2a1465d8a409a77027469d846d1aca291c6b08a969acb14c42cb8625106e20ec42f87fb103a44cc5228d4b8dca1c0a69dc46d013a14c455485970c4a20dc41d87fb101a44440ac8197022a123c1c88a749a1f2a2c5498a431977165c372891d0c4932e604e8531087e35ba525cca902e602745478a81156e11b465c835314961b943818d5b1a7532e6547846d156a02742988eef07ae194c21f88a507de1bd41c283791a562fe422386971aca2122654c09d0a62094c1eb90671ae2277c6548a7d14f22a1c54285970c4a20dc419882710ee32e453d846117f20e2c93f4cb98a6e3cd2654c53120ce0f5c687846117f216241c584d5197632e442e8f31155232a453a4d0f8a62419c04e83d71ae611b46878d4b1a822a5c2cb8625107620348888159032e04548c4897e9a9714c45558aa10b2e189441b883b0ff6352a687caa9157e343c54f4d738a62419c1eb8a8b15262a2454a859709b21b8488d86249ae31f7c6b7c3311adb0fbc0cb8d6b805e007c0934d698e0a21746b2c7f9100e122c888811502b2065a062c0c507dd358626c8e991ab714c442e88650ff2352e40e91329a8714c48b04d4188da14c46988809100e1fec40c913293bf2614538806713bd34ee54d8ce19d4a1b0c3974aad8a52419a18cc6f1099105de1f7838706f2171202accf704a60f5c02a831902ee1b6c5568d3b1d4a29e46708a809a77352c36d8d3b1a823a946a14d57936a0ce452e4d439a864544370883710be355c6108a6b09ba1c026abd1491511350e54a89bd154211b426c8d370c4a1aec6a14d418db63a946a04d3b956e34ec7528a9e9a971b6c55d8ea51a9535566618cd199a221d26a9c4d909ba2bb26a7c6d10d9613226a5cabd153a)) (q (ReplayFast.packedGroup 6 0x1b943718ad09e73139c79bc4e312f13c8e55c8537151d3c7e4bf8f1d89d229aa786c43d087e37ea780c33713fd3bfe19b8a529df3195c3748f069de7274419b89c09daf284419b8a609cfb39f40d681929d6311cc6b64e97816202ec0f38fc49d2b3a3c0198e9182c6367a747c2ff060200ca746c07b237539fe06580b905d539f60c9819701ca079a6adcd5b083139ee20c80e908d139e6155826a9cef0f9c0194e758db60bfc2d086d68247048c7984e738cba47da738c4e709c62652736c64720cd39968f08fb49cc711cc278849e9cc3196434b4e5f8c8e458272bc6571d4139360ac85049c8f1b6c3268eae9c8300cc17f8884863311cc18c4ad38dc21b945694e1b8c9a43426fcc049013d36963249066936f36944db431989e20c626fbce4714c5378637d85a70dad37766fb8a0c9b5f285419d89bc9b4f0cdc50a4d9f866a0ad41354d9789c6251c2d94025804a361632490d09af30be460d4a3791ca365a44ec89d137526b610789e4928f3aac38049438c8e166c30185c4912b083c4ec48818dba192c44040558a6e21d479a4025804a015454043878c8e0e1a02ac64900aa1b647578025135a250c6d741dd8c8e37820b9c6d905f21bcc36b4055804a251c1eb8055068a077436d86470e3a28dc294889514f22a1c53d817314fd35de1a0909a83bb192402a8345004a251c1eb8a85150e29f46bb81dd140a29ec53384e31c9935de3248da69953192c8904a378c8e1b6c6bb48958c8e3bbc2cd8603112a171421f839f07dd05ce29b8172923b1b8448e8ddc8c4f479493f4055804a295402a80250c4e348a02acca9004a015453e844f8c8e113a02ac025150a2a1c3708947195211842cb86490a5216346bc8055146d35e632486e1019602e4685805505cd32a60128a8507ae32a49458a7f0b32379c42e88350c3e3506329904c9953251c0128a7914f63bbc1eb8a870a6e35043238ca9070e0fbc22e843f112a05cc53f4d41804a2a1c54286e114aa29f42cb80551a470cdc50240558c96250c02a809d0532082c75641739bba3d6c695402582e6189c0128d21868a34266c28a0e804b05cc1a28947004a11840b986490a52189c6904ce199c249fa67bc39125023386927882a8fbf05ac19a402582e6251c01283450c4e191c6bc402582e619243138345004a1b6475787c38f8637e2012c173068a251c0b98ce10b2e189c324928b004a020c1eb87df07de0de467b86530cf2187c3e1883710be0d5c06684651a461af44d884d91a11348e2988f389a131af479b8d5699ef251c1f7803102e6189c324802501061cbc1aa83570d9e1b0c066826b1d5e33dc19a47df82e6189c3248d9e8c4f19244a380250106189c6a083570fbe3df2670c35325160f5c54b8aa91546291c26c85990dee1cbc3298e9910ba20d430f4c9385060cd20b9c64902e520ee120860082e705cc64986d910763abc4db4c93907605cc6498ce108c23422690c58d1b3e28da684c9b7141e23dc6c24ce1928e05cc6498ab9151e2adc23083d70dc214a44a1858909aa02746704c9382e6251c1eb8d2082e705cc41d89471926348c5568d089a470e1c1f7845d087e3782684c6d91d5e34241f990669a130f5c4d98597136226f44d78d231c35324e0b986d90e3a189e298894283bb118447b81dc82e705cc2278e4102e620ec4a38eef07ae14a4230858d0b12135451b80cb017210fc68586271376076c17346279cae189c72f4a37804a020c1f781e9003e03949509299013e1b2419a81d31a11189e37086b51e62217438e8807106a189c36486c30d8a44440ac833504a61c241b48c932226180419b8a369cbf281c4d781db1cbb0cdc52b4e57942a26f40ed8db89c930de46ca4e4182e6118402a894317f202741bc82991b2b014c1d541739076251c1eb81730db61c7429889bd135e26ec68989b08c4f16642368807106a214c8888d950c4d350e12983349a5b390452c4d2b8cba1b9c3904ca99a86250a0b9c83b128e32a40b98d2c901b1c1442e88252502288a0b9c17307ae34ac5498a9f1a6214dc406833f10f23cac5274d2b9dde0f5c7248e571a2626c45048eb10a621c743618d2b1c99395e5448a0709b239362cb8f3110ba209441a85b31c9709d48894e4987ae2a2c6898a969ad3083c7564173937a2aac55f8aa11e1e14c438e86c902e62024413928114ed05ce26c8a95004a3bbc1eb911102b23c4419a82530e120d0c8dc9113087e20dc6b4885f02e534b6654894707ae37647148d2d1c82344c723c3371425390619b8a089c53295c19b8a069bb328546dcc33714c9369e1708d41928601549344ca99b4e251c1eb89431a822a4c54f846d1a6214dc40488070ff620646438ca89a831b844a383d71286015404e8299041637646a08db9152d37665458db98b2e3ab26d3c83b128e26f454a8abf15de2a8241dcda7107636926d3c16d128536561298e469af30e1c6cf83ee83bb14a423081dd0b1a0da46854d3781ca027a68ac117131507761f7801f0a52345c0ee809e907705b44a383d71a2a250c69b85970676376444e8a1507e620ec6ee861f1b72283269bcd1502da250c19d8dd9113a282c1f983f90c1237842db8e291af134560b689431b4e0cec50a8a03072213746ca483b8676281c41d8d37101a135472085291a29391e0ac82f30669369e0b689471286) (q (ReplayFast.packedGroup 6 0x294a1d7c3af0b6523fe47f87090a06281c547897d09ce275c1078c20941f361454848ff91fe283c23986fd0dba445c0b28e28941f23fc71489ad961a05945f985251b3e156c2ab834f003a008c70791e2920746946f08e9491ff23fc38f8e291073059441c8bf291ff1f1447f8e288a0700541c989030ee60cfc281453593c614e44d645038dba11cc1a28abf0a6e2adc52786e9141e056429a872510e621dc40387430a06186c84b8abb1a6629d229ac5370a69283e55b8335222e094c37c8e01223114d655b8a4f0b2e14d44d6cd851575240e00a890315261c2646d870892070e4c36e8015120611cc37e911702ca2a4a481c393002a2a4c47fc47502ca156441cc55b1fc11f161c982f50f8a2ae450a84d9135a30823e2c2f5150d0e4e1c980150f8a2a7a384c165066a3bdc6cf870902ca0cd4103834317e6155c7888f488f8b1dcc74882f50f8a0be436482f30daa005455f8015156e293c2cb86e911fe2a4c236883910ea44bc84b8aba91ff00540b2913d0376155c47f89031c051f163b98e91002a0bd43e2833f002a2afc00a8a4f152614dc79588730ff2321c433d0f114e91f1655f8ab70b2e059419a87091b3e3bdc46d8165067e293c19a820704a60d0c2928f111e920f8c28d89510d8e14cc84b853515751dce00a8a6314251286292816505ea1b5417c8301227a156c1ae80b709411cee324841a8a73195c8a245358cae3f547ad862085eb0d1417a8e471416391c17a833714b50e4e00a83639c8e2aa217ac34505ea34b217bcfbd08a10bd67c4816d20a2440c663834506a6046626c8a07141e235450089ff08da165c3728e9910ba219443388250ff2214c40e87c525023f0424582f505ee0e3c1c987370e761fbc3b98119038e0d8c2b785730a7214d40718453058e3e3a663c33722060d4c1a28a3d0dca297c663820f13a1298e19b801514c5440e00a8a13002a0cdc1a28a62a1ff19d494586b321321ac284dc7c70ead0ebe41483aea0a30d147b9427184e221244128835247609d456c4c2198421c1a3a3c29f0e8d3fbe071869505463e6a755c89519753a4600a8a84998f165c6cb8a5299771c04610ceab24750cf637786070e2500567238015067a2a5a589d251108d0cf600a833d15352c3e05788030a7d0cf600a85311b4a0cf45048a9d1542195c8a289d8867b0d1419e488b859e222c91d4b0d805a3a4255ac09905d923f60418fee8943079c83d4471864224921eccb0d161e2c4a19ec0151a5908460ac8192802b331c19f90511c8e44d400a8aab151614dc5528a472266195c7ea88770e8634cc536420d89ae43fa00ad139226a391c66390510a6236948a3805f002a261447c85311b4a1bc436c820d04222a02106cab509b643fc53840158a6236948a386d91d5e1ebc19f835f02da00548a7820d0cae45648a289ce841b14c46d286f10db223f41068a83042311cc2788e6319761284388839d023a440a106c46d213629ca00ac597140e0cf44ff8a1113821ba46108fd50e420f64439820d0422005423882f710a5456632b8fd510ee1d0c138514f94862a448a4c9d70dd2083c39051478a6e3c8c5038a910cae275c8a2c20f2476497c1385139a0a244e289dc4f122ad44e64c589e500ce29da89accc702ca14948138bf30a66155c2ad805f1c073c447015133a2362a9a390c6570e423e667cc923aa25b26b450a511b8a62369288ccad91eb61c9a178c2f10c413f662978e62998f14c46d28cc714c214c46d283371421331e8968a0f2236446429b8cc70cae3f6470c512f8a6e195c3935119a232281c896c337198d448e16786989fb33f646994cc7a232446c52b853714be195c7ec8d3314a509c62cb869904e209e46638ad899f7051c67d5121a5ce15ba88dd0511bb1339e6738ad98b2e188251ccad9066e28e288cc52502ca414436c86f1204e2fcc23d855b0a66441c02f83e7222e0be4747809906ba470c0ca5117a41e367a882c401032941461a29050a20739043075101841e2572878c3911f81414636c8eaf0c9214c472390f11dae44047099101066e283c501905112c944065298a5f14b629844bb9051889a1394828927f0716398a828c82b104a20744249050a1e33e2472390f11a460cdc5078a07140611b484d8a0aa1ff11348a350fba4ee3322878ca5314be295c52d8a5521db135c870c39108da338286cc5990dd6195486bc22f0bad15762ae83e30a31430e7fb91e6a177391c85050a59c32294a850ce1314b5426e26b8cf693d3287410789e8a0a31a5c828856ca0f7064c0ca906f8092049a82fc2bb2549416e2e280530435415e26f8a6aa0a3194c2998dfaa09b0b3c45d49e7859a0b2c4f35047903a44d2820c47d0dad399632b8e64a0330f5c801c38b08213fee40285009fef20243fd8fc09fcf195c65c4fe1a30a0cd2587c655161d3f664238e9d0e4d3f5632b86e90e413f4e43188310bad3f1e19b8a3c9f7f111c299856c9f67194c397425583de1cdc3d382549b27191c6c94fa78db6166c8d14f9d88da48727c4c55917e53e1626c84dd09c2264257fcaff09ce266a7bac2cb1cc93af681f8ebc9ee728147b5c33714a93d967b28a75153e135c5424f659eca321c2718a669ecb29ac26e8a7a9ec301f404180b1017e487a7a4c0230412099406648db80fe00a46cf48d391a60cdc46d4ad18dc2) (ReplayFast.packedGroup 6 0x102c93e471382ca441428d46c186421c4a23ac9df002a0be429a84f30c321b2484b852b20ce0c043fd81db08ea16442c58159088e102c29990f3022a206c3608a951522281c8a48a4290372a0c5208ef9150d1fee7b98e2908da1f1467083911dfd14d62a785348f8b33dc50146198a8a2fca2aec55d0c322adc6fb87090aba005454287c508c21fec2368cf7102f2bec5148af90a7227ca3fdc33f0c391f1600a870903b62c3429588f70a6641ec0ac8a9308da140440487fb10cd18765858b09159a195c30e844715d24a043a0c8251991187647b85331faa2ba443988252501186658688db002a14ac83384f30c32076c2c585910a9a118c20582ed024e005c6bb461990723dcc3b98d09002a495410e852b1b4a0ba437884f320ce1b643e2840b080a18742c5819505da14cc0ac81150c32281c2368740900b28748708a188c331b0452b880507221862402cefb1b5118665758ae70c3227ba360c46d0d81187600a857f0c391f1600a852b0b2216240ec81d30a9a315c3e2818108260e2c93f882b0ffe3f0471447c591b6367c19a830d040e3d223b9d1d900291d06670848b07221fdc7fd8a228d83338424583910fee20142808a688c3b00540e984f30a56236c2c491d3069e09e230cc657041e222a2aec0150a9e0d141a98df70a6b14ac27992550b16076445945039c5a281227dc649002a059427d80231b3d13ee295816519ea0cd478985470a9646e2250c7e30fd911d600a81db0a5641ea1c9c8db002a05946cf8f13004603341f1854712a10bd623082f10aa60334049929085e314ac895872e84f3118c22d80cc8233005446d852b02ca367c1ab835500463c4c2ae80cc802b046400a8e47152d00567238119154a005408c8e4713260bc4723801502322a2c250834504f10bc6178852f1c8e13ec17f86cf0daa005408c816517e63e2428d8533135a047c3608a8f15550bc672384fb05e6005408c82f5155611d41c98a8b14fa14dc23682f088eb391c00a81190726391c08c801505ea13ec23a8aaa85e31b843828d1310ba216c41a88531d3a187430c82f089f7391c00a81191326391c08c801504f21c24545834509433084555439389b229f213cc119217500567238119002a2aa208cc11915360e4c13c81191e3d0e4e1c98279023228245598aa0872704641a28d2c84f3005454f8119802a046413c8e71133e139457a42798232005455b84a1157209e47918a8e84f309e408c88f511f20e4c297830105fe1b540b2851b135a047c73b44a1823234821c9c1190726128426c8a80894309e417c839302320bd455c84a11e461dca250c27902320e4c17a8ab908eb1b540b28525227a14cc180907b0e823cc208cc5351e7209e417c853508ea04642508a07142a14dc3b944a18232128423a853504f20be417984fb151e140a3b9d143192d13ee27d85030a6e283a27dc5970c42325c54a8a5110ba1b9441a8853197613ec7254119868a0462250c53505ea1dcc26c84a114091dce17a84750a6a09e417c86c905e61dcc5038a150a6e33e43e247738b2e140c3708d3313ae2754236885322cd140e52886e519fa279223ac53504f2140c23a46c189aa4b546b245038daa2fcc0b285250a3626b408f85331f120c0417f8f39151e149481389051ced0db616e836c88eb09e45f985331f1214d417c8475142a28144ff91431a6911d67c4853508ea1364250ca870dc223fa23ac27906020be429a81650a4a3e245f9853320f6463c40d881710be3a7479a8d60823314d413c847502323ce42508e290a06308450a45039b721b84699833713a112862cb82f90d9e0bcc2508a01140e27fc4b28e990dca071c42e8865106a214c40e85030add128671482f91f8e165c17c82f30dca0cdc4bb8eb310ba20d44298c870b2e1b3c281411984f211d429a82f902da128408c8a04894309e423a82f50a6a0bcc72e8cc70b2e3764370833714aa11b4360839114a511d623a84a08a6b0054509877307260d1429a8abe88eb3a5c29782f906020bfc36a847502ca146c7c4855b1cfa0d7408f80c31ced26b629784a507fa065a441c6f90dae16962d2888284f309e44d68a9a95671b8475549ad84f228245598d970dc233f44ec4839935a20e26cbc2791b2e0d145504d9784f234b26b4c39d09492ace13c8015153d221637c88848a0714cc27d8df284f3140c79c827891ff33f44ea46218cae09c213cc8ff0a0630843108279068a2ae213cc27911fe140c6108621068a28523e2d097142109e63e288ff0a0609e4370853719f234cc6c289e084f3165c281827906a6279410783ae84f31f143108503068a29446b086e510ba218c41a874304f2361455e427988e614bc36e859704e219541d78627156609d413c838b0df2444c34e84a5222e0f5c2238185082534ce1078cba99fb165c6b446218a06188427389650a061884273833712ed331e26c8f6a8c43342447f85030f8a18845008965038e331c1a98a150dc214dc7d84cc7940225940e386dd13fe3a64432881d0ae6280c22690971dad188647f85031842188202ac85f00a918863e285030c420d4c6ec46219b7218842998337190f1b7451e86e5212e294c3de8ed68c430cdc37b859712ee28f45298eb30dca365c42e8275106a3ecc31047c591fe140c3e28c218a6e2a3e3708cfc94c729544128a4fa502)))) (q (q (ReplayFast.packedGroup 6 0x2f484f4b0d8f061d32585c1db21e52c2637d85fc960f168410b85c695ff06640ca810323892bee23e838895f31bf48204ae994f63f045444ae7835a3f8256ecff71a612b4e3398a5f0d692b363398636957f1514095488588e6221255cc64709192ade1d0847709492ace3368636954b1be467f4aa180fe020419a4a278106289a54fc1bb0ac12a6e54d8df5181609dc6cc4a9b953609bc13d8c0495372ff41398d8e9503236c538c47b2509298e8148518946b032c51a4a5f85560ac431b49698b3a171c4b48a5180a6171251ac0b905cd28ce0218c1294571b4c0fd905a945300b48844a2786f200ca510ca2118b2052c61c4a2385c20a6a510c14702a2334a50ec33f064d285630d8256941f38441278dc893e70ae412149ef857a1a424d6c441077d12c607384b0933f11fc08949938df6236c36b4985807201aa4b9c0f5033e1f523b9c7731aea360a258c8fd0d6912a625484b11db925b62988e5e92d71bf467f49698b3a18ec7e485c691b70bec46d491781920efa482c4b9120712b436b48fd816e02e4348477384a21dca46dc2fd006522f603088bc91a70aec121488b9116263c2738adc9117138426c899090cf385440dc24f1b99205e37e847f05fa1b5a404c53307c1031640480c515fd203604e924890132bec58384d716291dce6ba8db68e63014409347098a56419a310c105020e1b5a30ec60524b5157629890e289f708bc77e448d8db6008a22dc2b105dd0f8666885d883a71cac36b41618db64b62011c52b0e39005e011833f02321354011880d002e058453884dd1501058600a852b09aa076c2c5854f0a6616442308447101a058426e881a82c3005429584d503b6162c2a781bb0a66164491b834125ee24b413c40178232008c00b84d5101a29c454084df1309005e00a852b0232135401181db0b16153c30c859108c206ec299845b08c6203400b81610d922a14757861d081611b40ca90f3102e056408a8391091a14020b0c0150c32157454281590c3a11b440b85011a3e202200bc0150a5613540ed858b03761644406923720ce102c0ca90f302c6049c00b834104f1008e08c84d5002a14ac0e982f911b60f840b0864908c216442c4870903020cd46cf826500461cc20b0c11909aa074c27d86dd05f2236c00a852b247e11cc37e911725aa058227dcd09023213ec7b9896509be280a27dc1d306a60cdc53289d10a7229821f0c2f9002a05941f08f13066a367c22d80231c650f860b283351b3e234c132839283b30f8476941d38232135400a852b0c42192423090970b22162436481d309f607647f081810e13105c1f0c1e907c23b6a0ecc015212e1b2427d81d303b2118432483550aa623f42ae81811da5188608c80150ee61c2443386211206222c51384e912d9222e37084d50a56222c31349039e8228aa47fca7709d2262a433c77302321c243108d0910ce13844b98e5712dd188608c8d090e1237643108ed691f325ec47bc4e914cd23d647a84dd09c225a247aca2109d225aa384c0150a5617b426a80150a56153c8e9835706aa493438447738ee637da469c0150376074c2c7455d9b3e157419a42718df217e208cc015023209c4277880d802a14ac36e871d03b6164420289168e27133c85984c882c305840bf834f0e2509c600a811904e220342958d090e0e2174412927f11170e2c48b48538c2a3952406c11909de0052402c253100909c608c86dd212e09c23e2c1650a3509c61388df68e2709e42c8455d804646e2138c2710aba1b3c17c91d48abb09c408c855d002a1b7491f847317d6047c3e292828abb0054295906704e21c4c08c86dd0aba48fc731817f080a1642402c3d70c491fee05b80b506b91f1646d89028abb00542958fe10376074c2ae4713802a14ac2f681188e1314ac13c85890b22154c89344758b2e187a17ac43f11f909c600a811909ea37da08cc119067e09c423a82f515022b4c380885d19624592138c2710d92425c00a852b023209c4364871d05e61b540ed84750e260d14402888b08da165c46986e11eed09c608c84750e1209c41a2833f0f8a28543708a05101a27fc00a852b08c21fec74c47c5868a1c243e288f511ee1b8400a852b08c2214a47bc709068a1f1446988f5952a1b8469989d68f8b2a1c3708d3313a909c608c870908ea0bd440288f50f8a09c247ac709067e201444588f514a2188452648f58dca234c310870510ba20949408a7291a711b467b8a7691172a446778a94900b2014433ca2d1cae2852402c80515050bd61a2811884e328cc6778a34823334247b9811905f20bcc23a82f510ce165c19b8a0713fe11b413848678c32005217acf7302320be41798475002a186452b846d0b2e28f4138c6e51eed0466684811904e211d47b982f5002a13ec503852b08c2376437088538e0a1fee324885d22861fe42998fc1004a400a17ac33708ea04646ec86e10e0a298c42e411984e20d5c08c88db002a234c84b86490d860d5417a42719dae09c423a87fb1b420cdc6778a14900b188454347fb94be28043108a6484e33b5c3fd82711a46342419b8a070f8b11b43e242718ff6295452f8805002a09c43298fe48ff711d408c87fb1dad20e637d85f88ff720e43fd8da09073297c3fdccef1bb115763fd819488eb157423a80150c322a1455b8a9321c229d23fdc52b0e3a) (q (ReplayFast.packedGroup 6 0x2cd467785eb0e962ccc7b6824d2575325636c8c94a4a70b848a792518db20cac592524f81ba0f4c22b8fe300d549360d98112a4970cac5b452459f7a114a921c6d9243948ae90992110531487e36c82e1243b0cac5cc520f8db248161918b98a407118427b51fd974647ee02690f0a3f31c6436d86dd00a6105c1bc83aaa3eb1b7409281df06562d340a88b249c5b1bbc3368e2ca3cf1f546ac91e580220ec28d1cda3049a373284cc1b30669345668a89bca0b7218431f86d91d7e1c74291905b11461aca82dc63f20b6218436c871d11c2148c8d19098a3bf1b4c3178334a3b7082c0f951d98ac2298c0664861a3b221824d2c337067226928ecd1d90aea47528ecc63f0d62228c31f91d78a46419a111c3ab0062088a8eac63f20cd416e31f92ed215619bc82d8dfb0d6214cc2bd805e9adf11cc6b751d38c96490a8e1c0bd016201f404082ef052d46ee0418081210146be32691ae988f11b408b848a8b6b16d462351af8a5a0e8c60947a581c61e92531c0bf0176020c03f8a62a35b1bbc38850938c8a424a2fbc6cf0da617da84ad0950c714276040807f213946a60b881caa34b12741d551a3817e02ec6638560a017402c60f4e318c9a38c27bac6571ee9467632685c492ab14b41d1895519fd251e4a3927ea333194475751778836105c1c583d722ed465e0408083210946562d0821719fd45ee36d917a86670ccc36b51558db645525c1c6db0dba2e0c8098b84a2eb45d45dd518f887e418a8c4cfc3108544d61e483cf226946161f28634a3071b6c36c8614a26b44d45d7517587922eba8b5c0f504512cd659a8b3b16720374498516786ce2fd28aec0dd01b62e2259acb3d0d5e2cd28acc9d9152e083c5045155851608728a7c155229e1b644c4514f8dba45264bd914789ba25e28a2c71903b6064a8a1c3d1131d44f68078df4a273076c2c551359746014c878513387a20f4c5cf512f83da44ae1508238a253025414d47c98fa21f22892c0d7223324446fa511781ba33ba884c1f9144d2b363628717159944163648aa0a207315c7f250fb8abe431a878c6db0dba404a224c0e308913e667cc9186a1df19142d18636a1af1bac86b505b8c7e19bc82d86b0a1c3182432381dd20b7416c35950cf857e20ca286c6dd21990e161c2850d07dd0816102826a9b570f2c6d550bb8c9e0a6a6dfc64f0b8d32c629683a3093d25ae4b580328ceb19d4301864719621ac21a6c4450699366e33d8dfa92a30fac4a84d8b888a10f487b4a2d945a093c1268d9a945b362c1288dbe938b27141678a2ca0eb036c14f80aea0b742646fd45d98a6e176282cc37307ba4acc1cb505188e6455c24f8eed80a23bb2820d28109ba251a813d23f0a4e13bc028849e8a27144c19a4ab38b462aca801c6a511493fee3cc879504253fde32685ca9fdf19b487b4c8781020adc6434fdb8e32064a578c42f15e13f56068806c9a6713d43884c4797ba311c0b88c5887870f0c1b881f1085e33d2554c20f15511a76699869c924f186c4934fc7a4ae03327a4c03b1e913ece01d806a9a07055c0a58d029f6328a40904fa5849e1e727c5c02d024103ee07d81349f0718840904f778a4e433a7b5c75901113d6e02881209ea73f6c1684f4984a201a27a0c03700d511261518f5308911e960f7826f0f493cae324864323413c8e212827b1fdd3c7e03c829f04de3d52789c1ed04713c463e787609dff193c2e24eb58c8a1c220dcc1b91d693bf607090749df7166c30285c69df307fc15982409def443c1d98eb3801a004c1124eab88e613326dcc6411b713a5632582949d230fac8834e778576091a738c41f08a5088e02982229cdf045c2484e5d8a4a419a725c64320cd390e32b8741247538ce34b925f0b6138b62d185f89a43342c33886349a3311fc26748338b2e20a44198d210b65187e68c861e944f014c5134e298ba2390a45ac2a11169389e80a84350991384607190109c1f06140b54e038bd63ae2700c081056603326fac42706ea0ec20aec0f7033a05726f9c567034231023b7c0390edd37860d3813a9b73167431b4da98cde1aca6d0c66f0c6d365e22690fa9b1f036c0364d758b46344a6b2c3d70c6935862e887489aa703640e48fa500d534d61e28e6e9a67477c3814d23904a20d48c68d2195b2082c12982949a3f19bc5f64d178c960b84359480b8b2a21cc43a8877104a20bc3a1880a9a2719148924d098c92345a625c5f311a5310e2108c4a88930a8c6214145828a1122663c6f1198d2ace31f8ab28abb02742ae47c58a4a1f1266ec65119b933fe3269154916f035445b4c1d8c863072604c0d318112afe28f8abe960f193c5834cfd8a42460a2f6c5270bd916061c2858099f30a9482c4415849a4baa209c4150e36104a67bc5d1240e3e2c11d4cf58ba23e0c0314cef879e00f4035479d8f3a1d4403480050471334e0a58c4b07923b944288011000643ba668c07711250b7e011801485b30b7c16c80cc99931bb415e872e998f13cc3884cb1a51619d430190990d65325e2aa858c990f03b47d64c578cee44a21a6c2b123d90d2e1a6834b01992bf671386b095bf15146a98adf09c62bf261cc5371e55304e03e80830831146e03f80830a35302e8bf90c90821301609f84cf17fb26b42664bf3827e0c725f5c42909fa23324b5c8db12d52c5603f80810176) (ReplayFast.packedGroup 6 0x2f6c5eb8bdf17b212bc5ee80c50b4646da062c4af1dde457c2a285591d8e3c6c062866115be2bd458884d71609030e5e281a717be068c5e385cd055e2f4415e8be30df2032c06180bd162e133c1dd82b318562f6430d8c4b17963b74019810f1e273b8c5f042b38b9a094c58b86170cfe43bc6258db920aa2f2a149c5cd17ba0a740298bcb23ba03741e98fb30e963db41498bcf05662f341268f1285272f2c2e6825324ae2f341568bd1052609bc92dc2511385496692781cca4af07bc152824d0471494e0778bdb0842108c5cd8bd69d0303ac5e480ef17b6033c05b8e81179a495c9298242a4af033c0778bdb01d62f247408bcd016e49645eb9257048549660758bc901de2f6c0678cd2a4af00c405c83bea4a72c5c210842317ae2b3c5ef4e8180f2052c152824d1d023b641818423084a2f4c5ef8be306ca2fd2927c14b2497050c5e251cd853e4732874c1a7034a06845e28bc721d22f22914cd51049248962f28be08d9b108c366520797a63dc45e54b43a40e2d0c90fcc4517b1486e0078238a4070f241e58bdb0af62f72804c2a1054a2f448048bcea3f309348facbd306222f328d3c37b234d46c65e983111789440e7c68df4a0372f4412880e305461a5490982d304de2f3a7f4c36517a53f6e0d685d29f4703740364f8586222f4a73ec3c91ce310bc1db47ab907a2f2a12bc2a704ae1eac332438585560bbc1738263004a10f41c24e6b9df235461868bd2982f01e460b4cf589662f1266cc5d1085e3e343cd83b30026018a667c0e30552093c665c3c915e1312e125826f108131161f88bd4985714447774c0380f201dc5f4cbcf17cb0cc45e34bb1854208943b58f9b03d607c4408826d179e19941988617065a367a5cdc4c317bd2e5e58b871c970309445e54b6b89660f2c5ee4b45968a2f2481a8109178e06945ef836711661fec2a781e30a6239f25a2c19d17e22f1a02ec42f0ba207c403c82a919ea0ecc12787d30fb23e345e88f5d18060c0c02e8b451f1d017606c805d179231140799034968b2fc45e3819d179203ac4594b438ba20dc421783b89667178491449f9878a0f24735488b911626667c284e909c6266244ac89513f12c6625a84ab0dad2b3e25d84c11e7928166b1814f1995268e74c8ace90d3053c0aa815718551f8606c8fa284ef1f8413b826f17d11f865f2827319b105060a086fd099919a64b289a3022e281222cc5310821115606e8fe91ce10bc636d901a836b1b64170832b03690a2e2a990c6836b1f84141807d05160bc436e82e305b60b840da845924a219a459b845503c605b40c091b116891156349886908c2158c0a3803b0e322e4c06e8455172a162492791ed0842016c5c848698ac6051c01d8693083a117c5c980dd249e11545ca466980fa015c80e81ab2556077c0c09103213d11562b1857d172e108c33487eb08a919a65cb81a70eea0e3222cc189176106d636e82f10fc241bc1708b4d24a205441458b4310d2158c38c8b33172616340da845900c21534334445982a203643498fb30eaa1fd422c48698fc20bc436c86dd05c241bc928914f107713dc5ca47e185c22c645b587e105c60b84136886902da1b6436e832b024a2e0492847e1907603742238b6b0c960a2c105829900761b6417182e104da0cac58c8c4b010e1d6c7c6874f00da09345cc8b690d4a48ac0ff87e1173617345c88425076d312e36c832b0dba05b48fa812524a205e40a38b4d03562cda41dc6d905c20cac41d8b92971f10c440f4b8182f205d45a68ccf16892dae36c82e1243e1abc62586d9243e0a2c17886dd05c203741e783d307922c645c08b8f06562dac5ca8b910e62494425b8147166d2e3e36c86db0c223f745c785eb06562e425c7c6d924952e06136918896d71b645c7428b96d60a2c325921f0d5e2e02649c0d124352c6636c832b16312e3e1958b8e98970cac5c94bb1809204a25d2ce710c361fb43f183dc97031c648fc841a96e701440944b6b85c2292a145c2e10516292e36c8a4a966b1b6436e92028cd31b6c171864b1efa401403e922485e31b64170832b0042009c3348f7d05e2037422e8b9285e3008401386691efa0bc408186db11ca2d6401d87190d921b7417182e104da2cd40928c9303292cd6017801b083a1b6c36e8693024a434c0f3816d1632158c22f808717261d843fa8457079e0eac5c7466981920bc40818021004e1b7460881250e3202740ca42f18042009c36486c705c60b6c17881130cd206cc06646698d921b1c1788113166a0b8436c832b0db623945ac925316662e4c06e80f3005e006c01686dd05b6192c1d5866917310bc659a86d905c20cac9288109168606ac1784b43968a2d347ed816f12b10bc6010802705c21b641959253172a1c6436182e305b60bc40f34b3585c21b64195925124a62e5401080270e321b0c17182db028e054459b8b4d021240740d592ab05e3077c2be82f1032e0a0c84f4b3385c21b64195883b8d5e2e623f0cc4b0bd61ac2334c41d0db61b6415f86a50c222ccc334874b1f663f7467783c916d617ac5ce46698db21b6c30885cd083a1c643ba87e1166a2d0c334843b082119a62e686c50d861a4c41d8303026602a40d38669151e2dcc1e48d5096e71b6453a4b438b9a2e945b989310bd62ec259acf6d049a4aec5d6833117012cce2e68b431672))) (q (ReplayFast.packedGroup 6 0x14745ec85d109fa036c06c8bd117920da47cf8bdd07960a345714ec397a643ac5f047378e6e080c5e94737883a02e41ef8bcd02122f1c03b80a7162e02bc3b58f8f0f0e3d744088f8d0e6e2f8c761843b08662f5c5ed85d1108a004c1b8806317aa093c5e88f950c2e19943498fe905dd3e56016826b0ca20852761c109178e01dc053841d07be2f3405787870e6e2f8c7c78f8d01e62f6460f8bdf088210dc5eb8bdb0ba23fd239bc0f3088a10fc39b8bde968b0fbc57bc5230a2d2bb62f892ae912300840138009019e0374066843917b517d60858109086210bc5ef8ef517ad0f7e7c283de8bdf17bc2fa86d68f132c5c37c86d70bbe2f821efc02d0481029e053829d005a0f7c1204737983e2f621efcd51014f028c14e80f3005e006c0108027005a00245e682a905420a945f18bd1179e2bb45ed80a7182203345e48e8f06622f1c1ef826b11223df45e591a10d1600ec1268bdf0ad21cdc0868483178a0fbc0a58bd91fba2c3460f4737815a2c5c2f88bd7079231b21efcbcd054a2f3c198802f004e008400d8e8f05522f8c0168b170c5e0f7c5ef847f1a22131408943df979a0a945e782a917c618c45ec8331178e0a845e88027014e00846088bc915da2f6c05680a901e615a427e8c1f0f12204c29f40a7979a0aa45f1843f17b2110c5eb8375088a2f7c01082a5179e0a845e880ad014e03cc017801b004e3a3c1988bc709fa307c3c287890fd20f7c30b8891179607b401d873695db0aa45f180090872402244bc72b0c5e1b5a39fc533162e1a1c7ac8bc701e6042c23f84b709722f5c36b83c90e7e2f648058df48e7f3d64017830f0d0e0a7439f8bd106ca15c444b8ae59bf60ca244bc43f0c5a480239fc2a3053e2f8c3a28bce84070c3c5a24201962e2b3c5ef820104062c645ee81ff00620efc5f18bcf054e01e406e843b17b218f430d853d8aca10941e98aed1fca437c44b8af715ca115c29e873e8d9b06843664de18c362f3a6c7c425085e10ac5ed8bd717b2020c42a4d59849e363a588c42101ba24c40a58cf490830ac47d645fb849e2f421e1c0d902ae01aa146c3ad0ca603bc0048b17179a17ec1e1824d17a62f2c8f7836b051a3b040f343c38ca60eb42fd86af179a17345e98ec323de0aac1368bcf10820f0c30d921e942b1e847b687db0e960ecc003806e9127224c0d08bc91fd20abc0048b170ba5224e1e480dd085e0a9c03c80af103e1db4772874b0fb6224c50a85d1179a48444858bcb060600ec0368b11178a47946f04a1580f20a9c21780dd0eda1f6c8e4489381ba1db43ed83c90b9a0eda43ec2a7142908d683e8be280cb35641d840098012224c5ed80dd23f22f5c0328bcd01920f4c1e78bdd17aa2f8475c84af0bc612dc5ef8be3178a4a3492e82a919a249ca116c79f17c104ce2578bdc8013224c5ed8009084606ec5ef4009a5062f840d68bc911262f6c06e91f917ae03240048be30bc63ae45ea81bb24ba2f7c677856920fd00264498bdb01ba00248fc8bd700ca2f340cd925d05523e3c3b1874f049a33bc0358bcb17aa00d400185c32026457c3ea9286801317348fc8bd711262f6c0cd80c902660efc8bf836f06ee2f645ea807b007a00247c78ff10f9a1a4c1cb8bd317c216bc43e413380ca2f3411a822d24ba3d8c7ca4009a4ca224c5ed8065179a066c01e8cef250a1d2c1178775103e01dc0048bc7026606c45e251f9a53247e294ec3c121214a664498bdb035a2f2494bc42101c2334a77ec7790f1e3bf419c81cca5270bac948cea708d14a36216928d17ad224e0d681b703662f245e291b311263036772885091272f840dd8bdf24ba06cc0d68bc901b2224c5eb928d178e01dc0328bcd03361d447ee8bcb181a02ba946c43108522f8c9488bd8981b01945e680c7054a0a84946489383662f1c03b81ad179203640dd8bdf036e2f148d9925d17c201945e6819b018e10b41148e8b11263b945e882a50ea22f3c7ee8c0d17954a461bf879ea51b2f3c5e88c0d850230327b1cf6300e14a1e25b8bc4a50b49940cd8f51250701dc939525fa2fe2f62912c0db1e9146ae5ea8ebb17ad3e560d681b703662f247ca8bc480cb06dc0324ed98bd6090a032cbc524be019406c814b1db22f8c91281f7179600ec034874b0eea066c0d991b302693b660a58ed9007646ac5e54ed9a4ba019406c8ed91ede49ce0d98bc680cb49740325271885e2f8a032c0c700ca312e6a8824680cb47e45f085e517c617ac5eb842f00ca2f8405a80c7048207dc5e5825117a22f4c62582ef0c0e0c8a625cbd304a20d945e8406597ae2f8c2e6819b060604e43bf87db076e0ee4032800d00223de41538c4aa44b031c9128242a4d7229c5ea526597ba47740ab81ab1791497692e925f835a2f2292ec14b23f306dc5e24ed986063be45e782a700f2031c12081f71796091c76c8be1085e17ac5eb51ab97c2036406381f7255a48245eb85cd0bca2f8c217893123562f527cacf95178d46de14082ea9d030c0c1204e6b81ba3faa6d9c2a717c60a7c5e892251d01312e7358bce98573be45e74b11855a484412391f917952c16075901c95eb107c1b983dc95bf0efc1bb8bd48ef70af43cf844300560332005c009001636ca36fc2b9199e2f32330c07903e2093c9614559847a1dec94e42b38d2a1b7a062cbe3016e109421784310856) (q (ReplayFast.packedGroup 6 0x9c8f6836901d60f2421e8a3505de30641268bd90d261f645e588110502378433248558dbe18cc5ef80210d1a2f1c3d98bd1203e2f6c09b8bd70f122f3439b80a719951ece09b8bd70f122f342e8863317be1b7c39b8063178a029c0108027049e1cac0cf8bc9202a333c5ed46df8f122f3409b8bd7057a2f8c2e882af056a2f445e7824f0dbe2eb45ed87a10fb62d0a3c4c2b9005a0f7a39bc021004e002406780dd019a10dc5ed4633805a1cdc5e682b91d021cdc5e682b900c62f140d3868d178e029c07986331f4201e409d4633805a18cc2e682428e6f1ecc39b8bd1026e2f5c3c48be30ba20abc0318bc5034e029c079863300163e823d9c73717a21e24157853300120c0c5e9836515ca0d723c4c73717a21a345e380090ec61e245e4836901d6058c0ef47638d1a2f1c01787628f131cdc5e882b11122018c5e281a7014e03cc0a587d48efb1744127872a8e6f036c0318bc5034e04dc5eb868d178e029c017824f0e5617445f18be10e6e1d8e03c807b179e2f6421f863102d20fba39bc063178a029c0d38bd301e61f547d0814b23ba0c0c5e483671f751cae8878eb307711a36013802100c60564017801b1d1e267a319c13717ae018c5e280f30042009c00480cf01ba03345ed843708662f7c6198bd887bf3544120413797c204dc2f385dd005e006c0108027005a2c5c688431ba3722f3a09bc02f026e0efa11ac6930d2a08d211ec0dd08a504ee1988bce826f04dc1818063178a029c07980b9083a110421d843517be2f645ed81a700f603745e987d51166052c5e4413780c62f1405380f3026e1074220843b086a2f7c5ec8bdb034e01ec06e8fa0826f0c6c5e8823d17b600bc23f83bf00c62f140798009162e04dc2578bdf034e04ec77283df02962f248e8858708d2425c0f043df81b617340318bc5014e2c5c7d28bcd0bde17cc0878be3178e10c4668413786362f4406d802f077e173423f8ee900c6029c26691dd026e3b947d2828d17990c6e11e8bdb005e0efc010802700120f7c077885510824014062423d805e0efc2e68063014e03743468bdf095e2f74319813723ba0f4c5e8877d1dca0c6c7ae8751179a01ac002823c8c671a345ef84af17ba018c05381370efa3b948ee8f5d07a61d4431985f517991a3606e802f077e173423f8063178a029c0798b17034e108c7d0807700162f1c5e6810f0bdd18ce06d8cef17aa380c5f0431b805a00241ef82ad063516b62d6806c8beb093c6ac85ad800a08da09bc063178a03cc25791dd026d0f7e1578063178a029c079802f0042009c0048b17019a033c0758bc90296067c7bc8077178e043c0888f128637363c5f185f304850c46220843b17be13f45ec428d8bd62f82086c1e71791018e1468063057a2f8a031c28d00c60abc5e8406380c62f345e9810b021a00b418887890489018e12780db07be2f7c218831b02122f1c03b80a71f1e3e343b58f5d0b5a2f5c2e8872b00c516b614680cb021a042c0178b171e25141e3b18feb0b9a00f456f43df8a0e10bc1ef450781b60c6c0848bc700ee029c7c784c317ae2dac66c43df89862f5a18dc28d019602dc0848bc7014e008401380a1034a06745ef8bc91daa304415c8be317a22f3412784c317ae2dac578428d82122f1c3468bd7051a06945cd428d804e0084004828d019a141c5e491d106362f8c5828bd10d2a10942d680cf07be2f340848bc700ee18cc5d8450786362f8c2fa85068c671a345eb828d005e4232283c109178e0674146868d17ae00bc84683df179a04245e38077014e009c0108009051a033406780af0f0e1a345eb850717b216b4086810b01e600bc58b8c17179e057c27c83ef0c66131c36b468d86362f8c2d680270042002414680cd019e0f7c5e68109178e01dc05385d1085e1a345e4819d221e0894395c01307711a360678ccb23a1141e18d8be30856009c0108009051a03340678109178e01dc08580a701e6141c5eb8ef51f5a2f7a283c31b17c60f7c5e685d10e550c6e084810d02162c5c283831b23be1b5a335c7991f26096218dc66b051a1cdc34786930012042408585070d1a2f642d68027004203340678bc7014e03cc18d835d06be0b745e882d70f661e0c60f84c517bd1cde58b810902160434283868d17b217342f8872b17ad1a3631883348a0f19ac146810d021604240178b1713de1a342e685f117ae1cac5ec8b450a0e0fba395c5ad004e0084004828d019a033c1ef8bcd02122f1c05380f3084e1cac5ef8737033a2f248e883c90e651cde5b58ef68e5701dc7d6466b804e0084004828d019a033c0848bc700ee043408580a701e600bc58b872b0e5a1b5c5ef81a50e6e2f642148f948b5b0a34086810b005e2c5c5f085ad1dc62f5a2d6c0270042002414680cd019e0f7c5e68109178e01dc05380f3005e16b45f185d1049e10bc5e88c1101de2f245ed819d17a602bc3b58c25061e0d943c3881117b21fec0af871f09f219ac30b83ee8b5b009c1ef8bcd051a2f840108009019a04340858b171666350c5e785ad0d1e1a942fd45ad82160434599802f005a1cac44b86d704d61a2c2d682e30c9616ec14d4d438212042c6a147378c5a2d12146c10902160a3439b83349f5b06947cac0af0f0e307a571c43d17b10a361ef8bcd02122f1c086800901ba22445ed8be3086a10dc2198bd717be) (ReplayFast.packedGroup 6 0xbba2bac009258a4012086c2ab236d01760fa800901063ffc5e68bdb17ae2f843528be305522ccc1268bcb00ba0b8462a82dc80bb2f843528be317b61aac58b871d05522ccc1268bcb070a2f3c4498bdf17a610841e480dd0a7a00241fc8bd506e224c402e91dd0aea2c44086438585564b6a0facbd70a7a2f8458b80cb083a07d438d8a351fd2116c7ef82ef17c62f6c3498ae3179a073c9158b0b0bd22d0c5ec843d17be224c5e783850bf61b5a5a1c3c901ba3fd47c687ef08a52b8e136841d05522ccc1268bcb05022f3c44981f115c52cce06e8cca96173be47a58298946b3fa451a41f581962e5c7f481f495c7095c5ef861b15c5174e1e48fa28a7b2c2c5e685cd17c23fa422d8be30ba22f5c8bf853d17b61abc75d843505d21a34871453d97c23fa422d8be316162f342e88bd70b9a45fc5ec842b00f6016c154802100122c5c06e853d055640140fa82e705de1104140869317be2f2c38e824d03da00ec5998bdd16863e3c7a8879b046e174c1818b45a49e2f225a1c1a11792160c9554b3387a6159485a8fa28a7b03745f08fe908b62f8c5858bcd0ba22f5c2e6917f17b210ac03d82a9179e07c430d8b3317aa0ddc75c89ad019628d45ef81f504da18e443e853d0f522f7494d92869667186c215803d079e0dcc82c8ba50b5e41e222dc6a508b52c2e2e688a495cb1fbc2284adf84de0b4a032c421033e05341e38065001a479a032c14d078e067c03245ad97ae2f3415080dd083a333c5f1843f088a2f645ef807b06ea0f242d692148f673e341d845ad804200240d38bc51bea1f643ed8f5d0eaa1ecc2d64acf83422f223a3cbe3088a2f7c0f580dd083a07dc0ff8bcb179e09bc3a3899fa1d2240e0d391b08403080476c48bd962e2b3c4f948b3829646c2452cd511215225e8598bde912300ec06783c300da2f2412880eb17a1215626a802123ba3d645e9483f849e0a8406d802100121d3c3cd80710bea47743d9c30302851e261bb80db08ae2f8434a879f17c51ca65f085e317c517865ea803d07a6093c11a845524bd176e1e583d123550c4e2ce85c884771e243948bd117c21a8c5e983130f662f3412782a11792036c0108009162e21542e685e30bb617845eb823b17ba1c3c30a883f0e660f145ea85c3179607b411c8f6d0e963d240a5924f178a0c2c481483fa51a2f7c0318cf484772f842f18bd70b9a1e243948bd108722f4c18987b3179a093c1508bc901b6055c41f80710f3a22d43a587530f2202ac9468f6d0f6e22445ef823b06be0c0c5fa48558f121ca45e88be108721a8c5e983130f662f341278bc910aa3e1c5ee815712c1215641f86130e1e2f723d9c0b70bca312a3c4c43917c200243c4872917a20a845f087b317a60c4c5e480db0d4610e442a8bdd0e1e11a4309857b0b9a178c5ef8bd7251a0684395485597c21ca45e887b3087220fc42a489185a20cec0e448558872002445f88bd057a03323d9c43900121eca189c439001203b418987b3849e1e265e6876385761794947431390822f7407680db0d4610e43c48313179e1d2c3d187b3179a0aec3b1484181da1a8c21c902e862703b4351843900422c5c26a883f00e201b48ee8035007a00ec81a8bd517960c4c18585c3211248fc234483f87a20f2c5ea8bd70bc63ae23d9cf6d175a173415e868b0c2e33e23c4c0ed0d4610e40048b1701020adc643901d00b601845eb883f23ba01c48078df517b222942e683f124d51d8e00480590bca3804904868b179e2f2c30b919a8e6f0ddc3cf472997c21a8c21c8b1701de0ac494946df81de399a346c52908d118ce1ba8371243d0f7e15683de826f06848ff40a781de2102031cbc9014e018c7618bd0814f029400480a70562405a052c02100520064015808317b22f842138bd70bc64ac2031c14b014a02ac010800900b2016c5e68bd7109e093c213806106062f640388bf50e5a1d441af80630f2246cc5e392590ac604da053c0a717a117ee1848bd2814f2f240538bcd057a2c5c39685fb0c661a245ec842717ae17cc56782428c6746cc09b8bc68bf7002413c40a7857a052c05280ab015a0084004884f06062fd41af80a723662f1c09b8563222a496483e87910b9a3e9209bc0ab114613e40c88850814f1cb420e8009019a008458b832f00c62f642138bd7014e228c25d84c10a1217c436b871d0c524aa2053d115161641f428785f080c71a245858c008043002458b8027004200bc09b8bd70d1a2f1c087811100c61074217842d084e10845f18bdf17b22f6c28883ef0c5a1b5c3948689057a09e2031c68d178e018c5e280a701e6008401380090c662f7c36f87b317c61d8c22280cd0bf62f6c8e8901f17922f440a582308bf717ec42a8bc88bf717ec36f87b317c61d8c3198bdf0e6e1e245e6813717ae018c5e280a70042009c1a683c917a241ac44887d90fb63d743aa85f5026201c2448c13717ae1e245e683c9004e00843d98be30c662f7c1a68bd10bf622d45f085cd20fa1a7c6fa83b117b20dc45ea83f9172d17ee3d98be30f122f343198bdf0042009c42a8bc9069a17ea42ac6df0c662f7c39b813717ae018c6698bc48f6718cc5ef86df0e6e1a345e3813717ae018c5e280210f662f4480f8bdb10aa334c5e4485590aa1b7c3198bdf00421a345e387b317a2407c5ed8789179a029c09b8bd70ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240af8f8f00f62f6421d91b882bf07c45e7818317ae016c00491b90f36017406d80a5021a2f34150818317ae10ec5ec807b0eca1e0c127844117be47fc3d880c517b6110c5f1869505ae0d7c06581f1179e0024102871f06ba0c0c1988237178e003c188815e840b01740868bcd0542036c052818317ae10ec5ec807b0eda1f04409824f018a2f6c2218be30d2a3e6c136844117be032c0f88bcf162e30ec3338bdd0c2e12ac25a820483e303145ed80a503062f5c02e810d179a0a8412780db00f207c460b920b1f1e17343d4874f04762f541bb917f255e2f6412b8be2847700f41e78fa2818b08ec0c18bd7086a016c02e810d179a093c06d800904a646e45e782590b9a3aec5ea803d018a1f943a7879b00d204c47ab40c583062f5c21a82590b9a0efc1b780c517b22f8c004805b23722f3c30d80a507b909660628bd917c6060c5eb84350012016c8dc8bcf0c3604345e681f100ba0a84127866b1759094e0c18bd7086a029402d805d021a2f34150824f01b600241298c170635094e02e810d179a0a8406d80c517b201ec052876d0fd22f8c88687b103062f5c21a824f0a0e00242e68ebb077e176c5ea836f17ba00f425b8f51178a052c1298bc884030084004814306162f4a062c18317ae10d4052805b00ba04345e6824f01b600248dc8bcf22fe17341f88bad0cc22f547b6803d0e9635641e88bdd096e12bc5e281a717bd02960c18bd704022f6c05280c517c610ac92f420184022f7c0c18bd700b6109420f8be317b2020c76a40c58012060c5eb805b014a2f8c2158bd91efe10748dc80c4814b08045ef818317ae016c0528ed48403060c5eb805b0012108c218842917b62f8c5ec82bd1efd060e12c802100120b4c181924b040201740868bcd049e0a840c18bdb0556036c3998009034e067c5ef8bc917a6480c494413186060084004813124950b4e0c18bdb00ba036c0868bcd0542093c155823b17c61ccc1e28bd519ee46d2155c5d1046509662138bd903062f6c12c83c5188909660c18bdb00ba04345e682a1049e036c578823384762f8a112c94f0465080602e810d179a0a8406d820117c610bc3be4201830608ec5ed4183875a01740868bcd0542093c06d8009199e16b41e4842117c61ccc2e68be104022f3c04082b7019a015c5e2818310fe41aa100c10d179a017412782a10842036c1e4873317c217346678be3075a16b40f882bd0402060c5e290bf00fe2f1c0d28bdf0e5a12cc4f7883f0c2e1e9c12c41838042002458b81a3034e067c5e38bdf179241f434f871d030614240b54201821a2f3403c842107920174150824f01b641aa086c2b900b20174004810d17b63dfc5ec822517ae0aac1004225821a2f6c02c8009086a03340158be10bd64322100c10d17b6016400483d704022f7c21b8e01019a2f3c11d8be30c36089421b8469240622fa112c23b17c21aa431c88ca840304345ed805d0042002411283cb04762f745f1820105460dd4213807b01b63e3c7c683b90546036c03d876d0fd244343d8874b004200242e6920917963d241298bc91166493a129c2a31f3e0d7c16b865507b90896213807b021a2f6c02e80db04762f8c151899f0e723fac2e6803b24122f2a100c903034e492a0fac22517a504365f0805d021a2f5c0fa85cd0bca2f8c15186950402094c155c251240d094e06d85d3006a001c01e803b108a2f545e587d90b8607dc3db821f04da0b4a100c74b0fa239f20fac10d17ae017415f800924122f2c01d82510ba61d4c3db901b04861d1c94741cf853e2b7a086c5eb040217ac0048443251d01765e88be100ba04345e685eb114904360e78bdb17a2017402d800903ea0434212841f17c62f641588083019904365e98bd117c204345f1836508b504365e881f500ba016c004810d17b2020c15780cc821b04345e782a5039e2f6c06e825300f21dac3d481f104af186c12c425383ea04345e781f117a62f4402e805b0a7a2f8400480ab055e0d94066845b05de0b9c0418be30d2609b45ec861b04ad07d60868bcf03e20a945e981cf17b603745e8805d0a7a032c20e84410876110c5ef8bd917c607d4112c203034e2f120fac61b00f21db43b587c10f52199443e869304da0baa086c10d17a609345e58bd106ca0e12086c1cf17b603745e8805d00b614f40048bd303ea4014086841d088210ec2218bcb17be2f645f181ed00f64aec1548f5d04a608920facbd3039e2f6c06e8bd100ba016c29e8be100122f3c03c82a5175a3d7415781f5019a1074220876b17be094e101929b178907d65e7808311922f642ee85e30c7a2f8c30d88ca821b073c5ed8bd100ba016c5f08009200a0434444843b0d262f545ec803d079e11520e7cbd100122f8402e843503ea073c5e641f5855a17ac94741cf97c21abc02e843504762f8c004805b200a2f3c153868d03e22e5c1fa840517b22f54215861b06e60f743f387a904b1017629e8be1162e2f5c0fa805d04761abc5f1868d0c661b7c21782ab179e2e5c1fa840517b22f5430d83c507ba401c1d9405d83ea2f5c29e8bdb01ba0f24210805d17b23fd47c687ef039e2f3c7f485750d26114a0e7cfe904a601745ec8bd717b60f240fa8be1001217a45e681cf0ec63ffc31e892717c517a629e8ff50fa63e4c5f081f108b62f8c43e82af1fad017602e8fe9055e) (ReplayFast.packedGroup 6 0x33c0058bcb021a2f6c8e880ef17922f440a58f490e961dd409c410d818a2f5c211842517be2f8c2f988bc818b00345e2805d084210bc2168bdb23a2018e5f1806317bd002e0fb805d016e090c5f092ad0bca49c45eb4005800a2f3400580b39aa200345e2805d019e02dc1238f4d179609445e88be101de03ac2f58bdb1792334c5eb400b800a2f340068bc50016052c5e98bc9061a413a005c00b03ea1d2c3d1800d178a068c5e38005179a300c0af8bd106622f3c903802183de4732005c005179a300c0068bc500ba033c7a8800300763de45e58303018900160028bcb03da0174067810d00161d2c7b6823700421e8c0c18bd1239a2f3c11c800d178a300c198894d03462f1a010c005179607b4086800b0e963db411b805d019e04c4601881e801700145e581ed007604340068bc500ba033c05c806900da052c5e98bc923a203ac11d85d317a22f545eb81331d72173496191cf00150016086800d178a017405980210276052c5e491d103e21d2c11d8bd5000a1e847ae87db040201e403d8bcf22122f62100c05d001a2f140a58bc923a24774067929b17be12bc5eb83c92002174a002c10d00ba00345e2813b02962f248e881f10e9608ec5ea8053000a2f4c1b391dd046e0c0c7dd8be0800b08ec5ea805d016602c401081eb000a00cc2e9837717ad07c60068bc50276043402e80cf1eda300c40f813103463d5c5f4413b821a00345e2805d019e060c5e8813b06be07c43a8875304021e443db8bc905a2067c19d87e083e3043402e80cf00d207d400081f084030d9c5e9413b83062f44086800d178a017460181f10346069c0cf8bc717be2f248e881f50e961d547b687f504022f5c6678be317ea0c0c7ab813a840301740068bc5033e2f248e881a717be04cc11e86950e5208d2099c05d001a2f140cf8bc923a2069c5ef83d3026507d602e800d178a067c5e491d1034e2f7c067807107920f4c0998bd683e3060c5e8800d1d162f120c1c10d1806057e0068bc500ba03ac5e4819f019e3a1a086c00d178a0174067824f049a2f445f08bcb17a603bc075836517b62f240a5819f1806207c3a5810d00061f52086c05d019e02e405980b100422c5c677806b17aa0f4c1e485c300a62f745eb90130e1e3ae41bb832911b62212062c1f700ba02dc12040c3807a01740678021001208ec03491d11689004e0fb91a6801b01740108009001a03ac5e480130186493a009c01301870c3c5e940a58ad2150a009c00d00262f3445286f90149004e02e800d01d62f240618bd709862f7c0d080ef17b6108c25b8bdd0ad60f4c44d8013019e27c456189210456207a061c0130fa2017400680eb179203bc5ed80cf00420f242108c191bea0edc5f18bd90b9a2f848018bcf054a1d9c0d08896814b004c3e8805d001a03bc5ed80b7162e22942e692a5097e2f5c92991c88027003458b8013179a229437c80a517ba12b479e8fb7002647d2052c05d001a004c5e688a50df21d2c0758bc901de2f6c06780b30162008458b83d302ae22446778bcb17aa3d2c0fb8317234d004e40087eb0e96017400680eb179203bc5ed80cf002609345f08bcb17a602945ee83d302ae15ac1e18cef09d600d45ea84851112170c5e79013054a2f5c21082030ecd029602e800d01d62f240778bdb019e12dc2598bd717be0f24210856908a1004e02e800d01d62f240778bdb019e004c5ee84b709662f5c5ef84210342029439f8bd280270f4c0ab8070801b2f440618bcd049e00345eb84b7097e131c2618bdd17be004c3a587eb018a2f6c21183d30aca08ec3c48bd4818b017406780b30162008458b80ed1792055c0388f4900d2176c5e5803507763cba009c00d17ae12dc5ee8bd101862f34150824f00ba033c06283d317b647440098bc90bb61e440ab85cd0f3903160068bd709862f7c25b8bdd17a2030c5e6805d019e20fc3c787ef00262f6c211856508a1004e407800d17ae130c5ef84b717ba2f440618bcd0542017406780ed1792055c0d08567026e07345ec8bd306be0c3c3fd871f0a86150421884f917c645fc33d8eee801b2f440618bcd0542093c062874b0fa23db4006810d055608e400983b4821b03143a587d1001a2f440618bcd054201741278f6d00422f6c07884210762004c11b830320690036062874b17a2030c5e682a107920f2c5ed8bdd055612cc0068bde818b0084004814317a2030c5e6824f00ba033c05980b100422c5c18186fd018a2f7c25e84b317ba0f2c448806d179600f41008edd234e2f52062c2a1049e017421680a503422f248e883c90ba617d400390cb0f41029602e80cf0e560aac5ed83c90149030e01080091f0a050a052d06b0002174a006c42d0fa2017406783b707720f2400691d1159e207a02ec18317ae057c02e844103ea2f7a02ec0c517b6060c5eb805b00ba04345e6824f01b600248dc8bcf014a17345d68f6d0e96030c25b8bdd10aa41b2061c05d021a2f3412780c517b600240c18bd700b646e45e780a50b9a2eb47b6874b04762f540af8bc50346069c5e38bdf00fe12ec25780cd0526030a052c15f018a2f6c0c18bd700ba04345e680a5178a069c5ef84af17ba3ae42f040a5818a2f6c052818317ae04345e6805d01b612dc2618bdd17be0f4c2b2883f15c9057e0f88bcf014a060c5eb805b00ba04345e682a101b6)) (q (ReplayFast.packedGroup 6 0x33fa104c2610b560822392c6e70a6e1c9226bc4d710fa415c53d44d792f225fc26b897a90fb139426d8a66873b1bc423984f11cc621f4828839d17f9234e278813a919b136479248cb8b32435a0a0c5510281232668a8a86917f0b3c4d048bd824a1e8c09048b3805e007c09448a5935a253a44dc0530b86404a44bc07709fa10a4587489381a248b2100c20112f92246239918a9113177475c4885931226ec08b8a8490ff31740a38cd490f3411c43c487d8de241442674789833a1e2238dc0ed0e351a36373868c8ec717843b1406581c20192435c6dd1add218603c907490ab06bc85e484f884a3842422c63f1a41005e2d78016823316bc08c483f884e233241ec4212539204e3038e2c901b14b46b4480181a23d023f4c2e11d291f9e01b8fd482bb05bc0ae47e18c7e36823ecc64b14451f062909130862305fc18847ab8c8242ba3d4c6f721f51e9e31f8fee8f4711cc813428783f20a1a3d0c63f15a509c621d917f095617bc77182708f3b013c797478981a646a207dc1a301f50236139808c8f07144476d477d856e18c488f414d829a314a183c307079627e23b7cd7f1c791db629384f50b11047e08f811d0b491dae2738d071e7513fe2b98533088e009405944598ada13fc22383d708b107160e287068ecf192c2864763a332005218fc609063d1d1e32582e100c2288a3a0c6ef10d64b4464082bb1079143e28784ce8adf071c26d856e8e7f08fc10447398cb2202c6614733a3c21c0a280c52b1e2d08462368f250a020454108472b8b3633fa394c52b22711c6e21c80ac8c7b18f48c546f599e6145236fc5291c091aae04a81d88d53181418f46a190c22bf234fc3ab009a3b4a020c24b03da09ec0208ffa8d371be4267468d8b3219742eb46858cae1d0493f463b8c7618d415b868e8cd72c4c34b46678cb20162330c52d093d14f624e853c8a1301448d242778a1209dc5f3463d8b123af42c54633899e040438942478572091a2fdcd47029633922fac2cf1c2917a61058e2a8bc3190c75743138c820c4a2d6c47b229515de2108452844b164c35d92470c6d066608686d11d21018610e82210c963f4202fd03b2101015e02f86dd0e2e015c15e81bb0e5a16b40ca8199020601fc03086890e621062030c6db0dba1c5c13c853d0835017e02b85770b5a3cac38e405b8e4e3c1493340578e5a16b40cc805700b6194c2f4405b8b5a1cb483386430d35015e2998057198e017a02bc5ad23221784396853300c2016c02b892b125a2a3c26a82248bd301844958ea112591786396844520fa46044f745db833e072a2d6c5250a56228a2bbc72d03760af42228ed5237201fc84f8195246e14947d545758d421c72062c59d021a19341898c1d03f2012c14280c48a87179473b45418dea154c342872e8a7b01446b583aa8a13021413b8cd704f633c2283c0d7006e24447fa44c7816e387222dc9b514fe045c4c144558836148c1f7841287eb03dc3b743df8852471a1dac5d30842338a1d9c04f0096065a1c2c24f05423d4218dc43509950c5e081816a8623040c186c1a902d50c2e29b912085a718ec1fe82988557190c6dd42a987d642b2149c60721fd0a362d5810c84b30964128824d1a89096669f824f1a79095e32282630531094e2968da48493182431f8bef00a642ba11eca8b13ae281c48c8a8c846f19b46ba42358c960b8435c42338ce6423a116c3a50aed08ae328829a840b00bc00f812084072a0c08b89b8840329e408b89ae83eb020c21e91ea83e334040a38c8e83df234c31b418380ea0a7c1398f9a80b31654719401380b2004a0afcd03140904ee2398cb082733be4138413387160f5c2ae41318c8a098c31d410d87d642c2062c09f016e03a4784826a8187190c32880148167194440640ad857a47ca031ceaf1f2d01760818e0e80430384860400d879a1a3c21f863a80170f94004c64321ed0016005830300422f340068bc5000a01740048f4b179636cc615400980120014031805c80170024002805d0016018e5e880f1054608ca005c021179a00140068bc500ba002c5e78db3179607dc1ef400b80422f34005800d178a00245e4814b00ba033c0ff8331178e3dbc01a803b17960a0410d402197a600345e280091792052c02e80cf00422f2c01d800505422f441b282a5179e002c19083031ede2f92010c00505422f441b282a5179e0aa45f1828105d21a945f0400b800a002c5e682a105520a941268bd117c62f3c5f08bcb17a60d94352828105d1002e00280ad01650026002805d01d62f4414f8bcf05462f8c15092291799001602e8005021a002401091d1084610945ef8be322ce2f4a004c00917a2093c0058bcc80430014004805d01e2018c5ec8bc9018a2f5c0068bc500422f34061874b0eea3db48bf85cd24362142031c00d178a10ac214806281872f240108bcd001a2f140a5800900ba03c45e8810d000a03145eb80cf00d2030c0018bd51d7617346068fa48043043402e80b70f5600345e2814b00122f4402e80cf1e921d2c3d1813100422f3a098c10d000a03145eb828d0491002e0048bd1000a002c5c04009800a03145eb805d016e00240778d8f02662f6a086c005018a2f5c181810d179a04c42128133883e2f8c5ec837f045904c60068bc500ba2f6c8e880ef1792213c5e8410d860602ac0068bc500ba) (q (ReplayFast.packedGroup 6 0x3dfa5f7c8e1234d289e4708a26815b2384056499391c2264a5f4c8e1226d2f9e47091d897cb2384688467591c219d25f1c8e121c12f864708fc685b3238416c434b91c20d2a5efc8e11c4d2f764708c56869b23841a64a8191c22a025edc8e11aed09e6470827891b7238446d436d91c20db25ecc8e11d1d2f5e4708e4097ab23847184bd391c249e25e8c8e120092f3e47091ec979b23848dc4bcb91c2478a5e4c8e11ef92f1e470910a978b23848934bb191c240525d6c8e11da90b7647082dc819b2384066403391c200ca5d2c82d21ad030e0618a6697371b643b140c394a6030c5cb4aef822e25e2182c8e10a9e13cc18240c381861b643b180c30db214ac4dfcb8114d9030e5298b970a62294c53a89bf01863e245358a6915de386250ccaf91a2526fe470835706aa153c7f28a6d1702441413c9295087e1a040598016934b26944df833b14312e5e19c89aa97033b2c2f080168d57190c1f585231cf63c222aac8e1247a118432485551efa1ad433786ab18ad211647090ab0cde192436186c5036a1cbc3f088450d6a06ec15a8fec832f02742ae819707ae39325b5c5311c952d16328809d05312d0e3a190cf0d312cce17380e703292b8e3088ae2962f042c7ac4b1391c24a242a08653057a327c94a4305860a3f92588c8e11d2205a48a583eb0c7e0cc402f86391daa119404788a896172c2c1988e90961b11148144b0b8c860fac08686390b4641f257ec6d715f3238481d43a5874a127a33dc67b1ae92bc6291904895c718fc6d4412b8dee04ac5f8927a95bf19ec94441a9835205fc0ef4adb86d23f6a053c8e10c8a281413181310c721b4c84c80a695a703ac6604839847e20e2567c37107292b0e28f8e5e951f14cc3944a859cbe087252fd181002928ee3228636946f31bc1268c628a4314848b14a1b99f63222505c155029e30ba115c09d04552716050806a9377127439849b38b2a3f4a4b5c6550d2d22fe15586d1229522be1348334915719148a69152914335ec505437d86fa34d474145f78da61b3c36a85fd20be17da43ac6db1cea3442425c5a103ee171a423c6f706aa1ac4359872f06ae405a417c61b1c191eee03f8ccc8893109422447b9938a286a2c5c5691375142e51d82c915b513ee20f84511f7a022a252c527094d11e623c84a489072be44b54399890e01141cc4481890612040194457884a1a5422b439d9e360e72268c4f30b110c162c5871b0b110bce4508b730b9107ce45787c31156098c17984d10da61b2c2ce85a322a642641828ce9215a19bc417872f1e1a30047be88e503e5134617987c304c6344c3f0867b0f750bce3e1826319be13444d386e90a16344c329872310ea1ee4425909905e6211c11b89b509f62682423c7c304c6142c68988470c8a33a445f800c90971f0c2858d13108e13441ae48478cfe19cc3ddc30519d1142e26887c304c6191436985a321320c141ae8ce9057a0b6c31c8a0507ee1ad2268c7c304c6191445788ab06a20d3c28581f304ae039c06686710b460c14674823309a218e2338c131087e344a285c7c319be142c6898a850ca61eea285c7c304c60d4432288af115616ac2ce85a3060a33a428586390ce23df4502862d80960882285c5a30b3a1f0c13182f9069e454c1a886450c5a20bc833850b146d20be4da86bd060a33a43e182630c8a22bc45586391b72344c4d986d3213217a4268c1f307ca3df2182c9b50f86098c32288af11561a4c18286d30b3a42644d984d10d7a20bc32986590c72337c1aa8e2b041607cc12b80e707ca0332417c6bd0f861b8c3998e2b0a270afc8ed44d193521a4c4da83050da616742c989a1059e134434c884b108e20bc74e90d723ee269c1a98cde89a31f0c131909922a6191445586530cb218e466f8f0d06aa37ec8f18c0111ca025412b430593521f0c0988d13087e194c4da864519d222bc455851313660c1434c8849104a463410581f304ae297c26880e706ae0332182c7c3026222ac15f8a0503e6012c1058e2b0d7a2a3c18283ed1d1d22fe3e18d750cf6337c3298ac305f2269c65c88770e8626a445f869895871f0c6ba867b19be194c2d18a8f0f773a8435e45138f8626a41318ce90db61674488865313420b3c34c88470f763a7433d8cdf1972269c17c83510df6454c7d385131d351eee4d48ce90f862b0c4d082cf122210fc329859d010622ac4da87bb07da0c1435e86e30e652b0e12b83fd06251eee488859d0db6086410b8e8f0066454c831811103a50c163e18a8f0d9e0bcc36a8339150a269c68986530262098c3228bf5057a2b0c6cd87e1136a33a437589a1045e0b3c18286990e861eea561c339135e269c1eb8cdf0ae232e44398807155a26c46988caf09e21332547ca850db2344c09882630c8a454c84c82bd0e3a0d7428586ed1d361b5a542c6d90262098c0b986f305f20d442898e9b22a529fe0ae8b0d00d128d632285ab04c218da511c14f1ec604d2502c26320492506040894093f301dc7fc49bb883e038409b904a916b0f2445a499f816a0324234494f9e123efc8a5494d9d323a7c65c48a5914a3b42498c1a1034e3352496c47b099924ae72d8e291b99080e1018986856710941594069807203640a88068925301e414f8f8e924f03bc2344921907e401c6fa491184c636e2481c41701fe104243eccb10da2) (ReplayFast.packedGroup 6 0xebe0f48a470e0e217441a88250b2e2f7c1d745cf947a07a62e781e914a9173e43781e91585153e2cd886a89ff0cdc4b241e98dca1c0443187430b9e153c27f81e9100a0b3c34c8653129a3f946d3480583d23bca27fc4ff03d23b5a2a7c5cf09fe1b9438088630e8620c40f48a6113a2436446f8a0114ba3dd4532854f162507a60f486db0c9e008c2e7c1e919a623822a0c22b15a62d120f4c1e9196a15040f484ff0dca1c0442e8825195e4a0422c4541928e1b94380885d104a49fc1c5892c83d3293c2e7894709fe1b9438088630e8620c460e89db209a436422388f1100a34245518651013a02cc2a089eb03d1307652784ff154d27ae2a48b12928f251c4f58a55958a25da4f5c4ff128e295437f832903c632ac4f54a5583c61bfc19489a914b2070c4f5c6151acd251e27f894708b2019c4f549478dca1c0442e883511c2251c4c049eb8dca1c0442e883511c2251c4ed45cf89fe173c4bb806708b1173e372870110ba209468a8835128e27aa27fc5cf14aa13fa55ccedb0049295655c8a55158a2b0e3b3833900ce26aa52ac6e50e0221743fc89a912ee327c52a8c471586295a55cc1e30c8e1b6c37f832910de32ac6b184f71a0a393a437c9d112ee019c5294767867226822e7c4ff157213fc2b9c6db0ec515be1178a5c89ff307465a8c1d0ae61d9c709898114fa13fc54b886f036a173a27fc6e50e02219440e81c709fe15ba60ec573149e3614372870110ba209419c8caf250226aa3b3c76710092b1619c8958949f1b943808cc310b915ce372870110ba209460e8a5b0ae6293c52a45738dca1c0442e88251a2a296c93f838b0c96219440e8f77135225dc52c81c30ed615cc2998447004a2b1260eca5b0dca1c0442e88251a2a20d42cb8c1c9a2b296c91d820f93a2083c5004d11992a466265dc339134d251e65d859717aa251a661c8351976165c4a3820b0716157408c4c1da4762f7e93f8bd584160e2c2ae4b8181962f7a2a5c51f0a9521563248c1c8aab14c45c044578a921552071c0e308ad1ce63738738811b034404640a58846029231ec49b17a905060a0863c9073169c41c480d81da215224dc59f198511de23b880c8317062c24d812484e30dfc1384581805e16020c1c0d503050e1606d838485670a8c1594bdf817e2f7a3a0c6050e810ed61e483b487eb05541fa402183420082052c1a1014925a63208968900b0464850455d968a20142ae4cab867232ac4d84d099556291c4a68aa69a0f3ed44a7886293371374274899a99af00bc1dd8cd69a07138c274897e9a030d5c1aa8bca8abf157c1a541978716065a4a6c657129933ee0e1857299f32a7426c8a8299ef06d484b4cf582ce06ec28c4cf197920a0484c413d860211fc09e924c8bef1b242fb4a498dca2922677c9a10676270266cc02f19af11f4389454b83aa152a669c6db2331333e00a8a02999b194486848918b361be423984ef0f4622441d088748c7b154431e4ccb9f822a42508ca11067626e2663c96d0f85330e1cf919c998334247694a0d8c9e008a4daca0d067600544da42eb818e02d41754c9f8c8e149c8b0454b8a961632602cc050241050623984ef0281117e233845f217d205e36d859d102d07be90981ee980b1bf46024a2b8da628ac2e34c878c8e434238dcd170e3608d2640c46508ba0332637c0b901920792631c2350806397a62ec5611f56315e21b86b0843f00c400f821e98ab02d405c856098a718fc33686b098970d3c1a880cc988b1c5c35c462d852a18b414b4c3b89ee132a619c6491bfd30ae270914697f31b8429b8f0296131b4425f8b08959708fc5844ac982020c72562c52d0821285e46d848290df118411586ab816639245fc461988fa220a22ccac514da2b0450b84591406005408c84d5151d11660618ac118562b145368a1708b2280c29786dd209111665018865103a217430c8a6b100e222c3218a6722ca0e2c3558a6908da116230cc85d100e3a8432986431d5e3c3c31a83d70dc21864533897914d221bc888811502b24512562ca73158229b40618c2b10c62b14328894f13bd2b1653680c3158230ac50b8ac914de098c8cf8d7521262b12564c8630e8621744128659231a144c34c4ac7864e3952562c67d17b5285e5608a1714a629cc7da885b1d3a32e432986e5241a461c70c8a6f1aea277a560c0c314ed285e56480c315962b0419b8a171d42194c32c8657158a35d4563463d88e6149c31e492d89de224231ed23f09de18f22a2c545125930be23083fa968745a44ef494f8cae2d0a355cf09129e1aac36884390555116629b8458951f2a3c97b41978a62065a615c7031f6a1b94565438187023b8a60fc66f0aaa37ea60ec2e51e41297e3b386dd0a5e297a2aac5530aa92b6633786b081870d1406148159046205456c4c198c864342061ca5301862e5a116c113045a00ca60bc0b71d8926fe05c80c903bd030e061852f0dba26fa608c52f0dba2e02606c1b709a5270e13d89c281870d140614c038f520d2a501c9ab0676280a470c0150f8511e64708478928323844a047bb91c21eea240c8e10901211e470884689072384241487591c221d23cec8e10f39047e470811e8e37238438d405f91c2017a0fac8e103e92ff647092948b4b23842d2488391c2220a149c8e1052508ce47082328ef723843bd4bf591c2)))) (q (q (ReplayFast.packedGroup 6 0x11bc12a851495333ed442e80c1101214a4328871d10c6253c412923b041627d437f8c4e951303047da885d104a48ec105880910c619444a789b913eb1944419d22705c21f6441980950ca632a422e8bda818303044ef480997ee3ed442d8e9d0dc220248c38a10901326dc060cae91a1220244fa86431f6a216c74e86e10b5e11645fc852d1ec22a2406085370f7a2bc452640c1953a030454c85a31a852a267da88630e862a4454480c1089a2a3434b8d318ca635d25fccfb510ba1fe437f8c2b1eca34c493a8d2314f52ba6684880913ea190c17090d11f6a216c74e885d0ff21bfc7b28d3117f22ba4535839114f534c6534927514f1342640489f5140e2fdc6844d0d8bb234c49374d09942216bc22c8d0d1a4634225fbc5af1b0a34fa504ca0902f645b2585c3eb02621b4458549f58c8643445fb852920921b144fa8d4384c619c48cf8bda95e32a4461c8a9c919b26e45488a83153a13644668d431f39202657886c70d8a20226a1c16f22d9313e193812504062c92615ca9114622a0a404c2ab2296194c404467f84c635d433f8a6494630e445184bcb86be07ce19c81f2932719bc7f2425587ae095248cc5a3132503067da88630e8620c42ca80c11cc20f0462748f9985623e22a5c91912c9151e28f8d8d0a9616343648547179511e62948478916b093c45a473f8b4e1cfa61ec6dd1d6116a62d48c3c845b11dc116439d89e20e7244bc1a5112d1b3607086cc962300545084adb855e2b6a585cb11161616b245ac4211169018e8aa80629a7f27d44504d3d878a2e8269dc32706d90b7616e86b49a6b28747c84bf98bb2378c5fc4d178c2a2e624facfb510ba345c71d9275140508f61938bde8423201c3fc882525ee27d4108823c8a3301fc041851889f7035c27d4d318ca63592248c4911f8208022d8c85b1d3a32b466f8e731aad0e861d483a10b6134a631082f28e7f0bec39f4c0588e6455c1d282051809348e2268bf8891b19042464ccb99962a0a503ca07067626ba690c66f1b71345e68a84e11c7534564b2833b12b1343650184e31a1326c4504c33b141134161f5813085a7098c1694b03a312224a580c6f917c918ee1f582ab0c7618bc21c890295c327bc5e486b69337266c57084e1132d28c626e8fc093eb2c0c58089f5123228c25d2c52321452b8e5e48ae290973a6c6a484cc84ff0b2c13f4815902a48ea341c39f075d1a0634186810199150e31f921689cf165c6918ba487df139c1f742458c8209142a1884a99db0b2c3994cc384f23b4a65dcc810d71304e1d385c88ba700ec2e9451b80560eac60943ed8a3646ea02fc03307da017a28dc6d10a351e96063826b21311a663d28698993f2fc4623c1b71fc1299684c835c916712744598a468c5316ac57c862901022992347cc9f1ab9032e0658d3a87131b541c4462f816e02e43474629879a2be43178629017a311a657c3d307963a1264fc3c51abd303636786d503763032623c5a914ca3b7c3474c3d87d242c260ec6470b912f7e30a8bde981f0fa4842482f905e49825efc4f71eca3952551cbdf099918061dd85f68b4b1be42d28600944b2a8c5124a2f8bba2c6243fc87f02a2052c61e49718d721acc232845d057a410c92680cc8bfb2c642fe4619954a1864019486b8b4621aa47ac8f5145e137c4b84bdf81923d9a5eac41122fe0df2589c02f075504e6336813915651c6e38d891e8a873be42a18db895a745e430a4ac39b92053c67248f1a1ce23c255bce6b1fd603446074aa387a60f446e946379b860f246e3400d801a18da532c6370c72020c57c4a619b02052c6924a5d94ba09341278d9894bb36f41288d88949f36c41e48dac948f01441d54a1b948e093c50d4a4798f6051c6764a459d82403238dd2270e3528966ea83cf1bc9088e2e18222905f093c6f8882f1c2d283670583c51c1128066ea83c51bbd27ae05b80c703c1249e21a8926934b49b491d4955807200dc002494d81b20732335c6570cd51dbe3b78d7f1a510e26369838891e323c471a4947822e0e446ce928091ef020c20948f1878a38fa46fc9f306391afe7758c268b632fa446d8c1a87df0fbc4aa447988c2115c2c643efa35e0e8c296864d156e356c0258479232a027c05c80e907de3c2a23ac825106a49fc80c8474891f20943fc85b10d7e123a448c9550746465410c8478832f3c947e08115032d201632488050533020403e8298900b19243d4835706aa2f2489480cc8a43166432e90d682c3193c0b04255a23a11d488982a704a9139e1d18520875f193409741e993be07a41d7897483d307a41d784e9147d0ebe27383af03d2201419b88f4900b25dc0f484e109ce0ebc7b944e789ce0ebc27f897689cf0ebc37281e909d2139c46f88f10e06216c74e88f7134a17b44b688e314ee224440248f7866e2892478c1e909d2294a46fc6e50e06217441281e909d2237c496838b24fe29b246fc8e1075f237c1d78a5491bf07a42748cc5075f07a41d791490dca1b7443788df141a260246fc70310ba20d42cb862717aa3ab2437cf3712fd0ebe0f483af09c223da1d7c1e9075e1b7432780230b9d20166868cb88b9f139c78e43af83d214bc36e84e925e211620f4c9df075e07a47808a3c875f173c1d781e919750ebe40283af0c9e1b6c2e781e90046273c5228a4d209a113451f480592da) (q (ReplayFast.packedGroup 6 0x2224d9c9811316199c4c3449389260eaa371c6e31366379a547c01d1f152a2603c90a694bf394c1e48e4494b742441db8e390ba23702509c9e31552284a52cc8a919863152341c6ff0d05180601586010c31293e0dd8bcc8cff167466e86db1616098c6898131181e2f648c791531a86426433f8e9b12311a0636c855485a7193c2ce82d30625136e26d8680946312bc3a04a2186a607a24fac35303a507f631f826305c21fa431681fd1a8527a652783d31b55279e7348ca6931b086410b803292ab2554035496f8dae3b740878a2692cf036403846a18c8e182435041c18dae16ec47240df81be09ec81181c105a1258e080837b0f3901060f68041049644aa107c20f14b5257e26784cb08f631524adc05703d11c9674e872492a74abc86486b092a314c4542463b8a46190c682863a8b53454c369813089171b2419a41d38db62c2c2ce891104c633742d48bd9057a454c84c848b1d36074a43dc4bd098a3b72260c4c109763b72250c577094221ea484c85d10b6201c74e8d0c81ab035449448718c4247120afc15f12c115de20f887087830f042bb442d8eea1f4421691e50451236e01e806b222e03646a643f387e6387a44fc89f11b6259a20ac155082a053c616486990d2288246dc2cf059225ba44fc2cb05922632445cded1c5d21be00d8b1290a74aac61347a58f4a05ac6cf47158de61c52426cc8d078a322a41dc2050242236c564480987463fda3f0cdc3085a372a348c6310d211f2610188c90cb2116a3dcc89f12a51e862bf81e08ed7258c4ad82cd12bd1cfe36d839f074e16e450b463d960e00cc10c863c8753193c10c83a9025d07fe10b81fe8dbf193c2d082170b911ade29b8f291e491aae29191788d031a048b646878a663c1a340cf271e490d6e37e835a8beb1b648cc45e9824a32f47448de91192358422d45cf87d625a22a9c0151b5d151e02980328557167415545438b8a171c02984828a830e7c1d388da8a7b18448d141338d0a04cc30f450d812a03c223bd10112c911be256908687d321348fb435b85fa2fca194c20508ed0bee27a8f3283b3173c437409388ce192404981d884c31f24567420986b632020ffc73f05f607fc104422b8032146a108c0c701921a420ebc66f0a861cbc0dd8c80832b015c0f480470a6206540eb809d140a06d497841d7808e015c0eb920f0aa9075e02386ff00ae06540eb84610a62297c194888b042104e62d18138842311848388d851075075e0ca805703d2190c02381d7247a008c36287a11326032c1ae81bb17f9075e02b86ff008e07a40ca85af03ae184410886430cda1fec8df86b483af16bc10e86ff00ae0c8c02381e9032a084458a81d71b46456472880cb0ff62a7c8df8e590d6e15a40568d66842314c42a190970d8a43143f0835506622cca0e8c3ab148e2ad20cac1d103290266298809919d5065647c8057008e0844688804700ae07a410881950456190c2d782610b0e30643554261813a14c457f86dd21aa0fa2108c22b00ae1bfc194821109de1bfc2d7885284231bfc02b8329045607a42d784590c2a45a4383885d0ff20ba470a85af043a09846d182111462279c3dc43e98a62106c29e90f2864b190c76986352162024c4a042618e0e21743fc8c2a84bb0fa4019422b80ae07a432180470dfe16bc192850d17bd065604e86430a6215045a2822b2326065412e826118be040c17792492442106a108c2e913d2275c2fa8a9083af084436881d687cb190c2988cf304210b7627b8f651729015e02b81d18dba15540234057808e14c40e8805706d249a41159199066207e41d990f8847b0e3c3ce4057808e074437f8057047a0274298819505c20cc493441d183a2015c00a804683a31bfc02b81d1047908461f587c483af14c41f582ab12a2059467a8b0c83a3190c02386ff1e1e46ec16e81d103ae084216ec6431e1e46ec1a182dd017234ea16ec3432376190c108cbdb0466461208ccd3d1755015e1a28057008e1bfc2d781190c2a076c8cc411980ae011c2d7811908b2137426a8a8f150d0466023811900ae011c37f85af0a62412430a81db864e2e6202bc047246e076c29885af0c92118461786df09aa015c16e87070422217216ecc970aa61cb416e4057813a015c65442118232076c61784d50c923c3c36f84610a621e840dd8533246e076c37f83271a6a0db417285471b1608421c7c0311a3508f62d7823c83273f3c3438192808f011c0f4838f0f8619ec1f285e91aad0f96321826304ae026c04a85a900fa2f6484c8d010d020f9431c438f808e07a41c78cdf19d23a843e186530cb235d46ab438f808e07a437f85af08de0e3c8558263046e42b41ab83e515c50e3e023876b071e3264381885b1d3a337c0f488091796295c61c8a3c901307a45e58a58871f011c3b581e9071e11ba3b5c04703d211bc294826325e22b343648a648917098c532446f808e1f0a060c533117d011e060865121a2011a12ac44d19f5011e1a2804704aa2a1c64c904114ed0956060865121a209521c7c52314c62c2a12ac0c113be0d1402389bd19322a1c4848b0b152a34744c540c1808e0d146d74047901233347da88631012030442e88252476082c4fa8a890dc2189c0238651129e09b4432881d106a201c3fc8a99153a2a0c466838f0a462a0c26c898704061dac245853308d6) (ReplayFast.packedGroup 6 0x68403a800f1b8e108c06a80cf0307207c82540d5801e371c06a83d31b91037e1098dc481ab373406a800f0172037c2f18ab481bf03540078dc7019e02e45b480df1b96081c6e08eb906ee22242e68a2f0bce12dc2558ce5034e060c6db80e701d62ffc6a385fb0ad20a1c6388051043d0a1e0bc8f690289087e0588bd8830702c40c18bff009a2f620c1c00f1b8e373c34a82a3057e372c0d38425019e02e45b48075253620443328617065a36d49308183240225bc3b94207801e0f3c6e340df895e035631b800f819e2da407780e901da36dc5ff8d4700ea00dc06f8dcf040e003c912806b1126360c16483611036283c06a8dc324c6087c14387591b6a0fc414f8dc5084e1d9206ac0df1b9e03bc6db80e917fe081c007889310361a8c01b80cf00d60d8450780ed1a8e0b249128d83017202dc5b485f10bc61e7c6e584b7096a45fc345861306de0e0c6728dc50c2e13c4214887107ba31c464187e4801f037c6e780ed1a8e03a45ff80ef1b6e033c05c80b70e961d343a787c70eb2003c164846f18e21e546e580d51b9a1a8c2f1879f22fe1a2c1b78dc50c2e10a41ee40d5806e498c3f0805101aa37346da87b11b062b2481147b18b861ec44434795806e17c493180511b9a22dc0458d8304da09cc2e188871b6917c61b084af1b910d861e883cb1b82373439b8dc2859306840cf8acd1b9633946e483cb0589003e3a6875901d22ffc01b80ed1a8e03bc6db80cf001e06742d28d2e858b130c6e1400f8e9a1d643a5878101da351c0748bff01de36dc0078c7102f202346da8331207a34ba109c16d02e234bc0818858801f03bc6db80e917fe037c6e782070e9a1d64007815f992622dc13682731b0604de3be8db4801f371489e8dc301be373c5b4800f005e04140838aec801f003c6e487510f221d343ac820701be373c0768d4701d22ffc0778db7016a057c09b85630f123104697816d21be05aa0afc81b0e6e1a8c6e082c914e504de0768dc91a8e057c4f884c30ace372a007c2c5001e371409b8a5a801f03bc6db80e917fe03b46a380df1b9e081c566846f18e20b1425b8ce50e9a1e543a58775006e02e40588b6906fe45fc3cf8ee9095617c44338135020a003c3ce8d8304f6084a09bc0ed1a8e2b3406780ef1b6e03a45ff82070ea21e443a58137053e36d41b081c9159305c443dc3311a5d0d860778db701da0d846a3446f8e9a1d6413e8c08858b370c3a58775040e037c6e782c5084e1f846e2857b0966339407d8d2f0e5a1a22162c74b0fa242446fa8ac91b81081e06f8dcf01d22ffc01b807501da351c0778db7016a02c45b481570bf6054450c8dc918e2040425b84b3095a12e46e187e11b96068443d82c50e961d3c3e880d521220ec46da8dc106de11bc1038051006521ee0768d4702ae37242fd815118e2130625b81011376498a162c0ef019e02c4036881b0ee61a8c3ce8a7306de0b1490a40df81d22ffc01b80ed019e13045718dc901be372c574926310f601ac577c4b30bf521ee5748dc3085e03bc6db82a301d22ffc03a80ed1a8e033c3a5887b103e06746974ae995c6372406f8a5b895e372a164c2cb21b5037e5718dc9098203bc6db82a30ca603a45ff803700ea03b46a380cf086206846248765103e3e343a787590f16296c9318ae91ea2037c638817918120b240e440df81da351c0d080e917fe01d421880cf01de36dc1518ae31b9213046e08c490e9e194c7c68a5b24c62ba406f80b116d2013c25b8ce5095612d41188edd01e600cc87a826d1e892ba607684b70bf5296e40085fb096e296c6e14ae3819e03a45ff80ed1a8e13046e0803707a20f0c3a6875910f634bc0b8808890f71d343ac80ef1b6e03a45ff8037019e169604582730a8f0cc46da44c181de36dc15180e917fe00dc03a80ed1a8e033c5b484c11b8610bc2d28dc907960f0c3a5874d0ea6207c3ac87b7034206740cf8dcb1a5e33942a38d83204609ec0df877305a1151e08480b121661bf418a887b17dd087e01b881b0b86151c10f87b184da022a06fc075103e1ec43b28759006e36dc3b98d8301be3d422d2c0ed1a8e1694566c1a1033e372c425c4b319c916962608dc3085e03bc6db82a30ca603a45ff803700ea03b46a380cf016a31243b2874f0eb216947a880690bf62864638813f137516960748bff01da351c0778db70162206c3b985c300a6151c01785a508ca183a2a3c50917f631c2260c0ef1b6e0a8c0748bff006e01d40768d47019e02e40588b6906ee3ba426084af096e12ac6e58ce50bf610c40d08f5104621dcc0798edd0a8d130605c83771dd203bc6db82a301d22ffc01b807501da351c5b48dc902ae212c2618ce5098210ac564c3f11b8913060cf8377019e02c47a882310ee603cc2608546909703b46a38dc902ae03bc6db82a301d22ffc03a80cf016a372c2b3843103424194587816d02e213e44258d2e956b371c31b83cf1d72370250ccd470bf605447b38c7082672cbc38e409d8b2e02748bb8447026522a664088a89157059445549bf87ca0052263cc9f09a5044e4df84c70f7640740894481a20e4b042404699828e2c0a33fce470cfd15d647285752152026450c466ba30e21dc3a18ce71f321a64335405f82d2017a26dc1c309b52aa606c906495331324265847f20692a564d58aef14cd0f7e1b983df2136))) (q (ReplayFast.packedGroup 6 0x1d2c3ba802119ca037e07d832f1a5d00860008003862a042c8594001801e371c06f8bff03063704000841f040d000606f8bff026e37240728d47001e371c2b580d5019e000483f83c28003060c6e080df17fe03946a38021001e371c0588b69000600e401d8c711b0600046e7821f1b864a5c67284c5097a258a10fc1831b82037c5ff80e51a8e039c09b8dc90042035406784c30e6e3394433819f144500060018007000204dc6e480df17fe03946a38157001e371c2b580e71b6e008406a82a301c608c43f78ce51f1a130c1d88dc2830704dc6e480df17fe03946a38157001e371c2b580e71b6e008406a818311b61d443aa87910fea038c6e7821f015625341af872d111e1fea06fc1371b9200840078dc704fa370406f8ac301f20b1206fc27d1b8202c405c8021016e037c6a38bcf1b6e04dc6e480d5001e371c4008c930e961d54136827b04e61f1c3fa8d831b6a3fcc88f8dcf0c2e18c457a8dc484fb02c405c8021016e037c6a38bcf1b6e035413e8c9304da09ec1398d831b6a014c44385c31b990a1e20f8dc484fb02c405c8021016e037c6a38bcf026e37240078dc716d22b0c0aa8c710202131426184bd06f61e741608dc2845b2da438e40df806e04dc6e4802101aa003c6e3856b07861d343aa87590fea03540078dc7019e02d45fd808908a231c420f80de84470c5c697413784462ffc0078dc7026e370c01080d5017202d405b80b116d20a1c6a3857d179e3734160827d1b8208b42e18dc50186158427c892084fb02c405c80b71a8e2f3c6db800f1b8e035413e87e7076e0e043ad43b7816202e405b8bcf1b6e003c6e380cf10860b2c1e087ef07033e3441e427d8e9a1d6413e8842858336dc6c182131f8622da116c3790afa014c2e18d950a12030c2498689096612a41164287801e0b046e34223826e370c01080d5001e371c06780e701ca2bbc0c18dc1009a0a1c109806b00723734638849d012a088a143c00f1b8e04dc6e1842101aa033c3a587550fea0a1c22942c189664a5c67242878fa2008409b80e515de060c6e080e71b6e003c6e38dc30d261a546e7907d0b9a3fd4103c3fd1b89060e6e180d5019e00f4035874b001e371c3e8883c826f12bc010c00f1b8e02e45b48dcb004215946e481091b86373425a84ab070104266e581091b8a02d405b80b9001e371c2b48d47178e2ffc03a80eb1b6e108c06a813704da09ec1398d831b6a1df488f8dcf0c2e0a8c34a82b3185214ec82e87f2826f02d405b80b9001e371c2b48d47178e2ffc0758db70846035406788430eb61d847c6874f0fea179c10984530d2620f41db8dc10b9a170c3074109801e371c2b48d4701d636dc05a80b701722f1c5ff842301aa0dd4084884322061d6a084c00f1b8e035406780b704da09ec1398d831b6a447c30b83dd0fca1f1c3a787eb0fce0b2c2294021801e371c6e5842301aa04246e1802117fe060c6a380eb1b6e00dc0528dc5050e13ec1608c6c814b00dc0758db7014a003c6e3842301aa033c2288c6d0fda1dcc3ac884304da09cc09b4183801e371c21180d5019e2b9401b81bd01aa003c6e38f8d0e9e20041e185fb02a237246388101107a26ec6e040a59b9e060c6db80eb1a8e03540078dc7040e162c43687ef0fd611bc40786630149162e0078dc708460354067865b15ca11be06a8f8d1ce1081e1038d468307003c6e3842301aa033c15180e30fda1fac3ac89f91a5e00dc2d240218212370c6e580d5001e371c07380e51b6e351c0108dc500f6060c6e782a30d2a1b320c1cdc506ea03946a380e71b6e003c6e38dcb01aa194c23781831b8111be211803d0aee31b43f787ed0b1609443e687e3053e0e5c40a8af48307371403d80e51a8e06840738db7001e371c06a80b9016e060c6da829f184a1b342e686930c5e1a2c84280c2830701346e280e7001e371c05b818304260a1488f88870b8625a2109c7730ba6360a0c1c375001e371c21180d519c5008601087550fea060a010c00f1b8e108c06a80cf004211420c1c0d5001e371c2118212804303946a3800f1b8e108c06a87ef0fd63e340c188c30041060e0738db7053e36d41518dcf001e17c46e34109801e371c6e584230212060c6e2846f17fe039c6db82a3053e087c6e78db50fde1d3c2f8c09507fa1df46e08773047511be6e5800f1b8e108c23787610fea087a237cdcb0212003c6e384230be236dc075846e8be3035410f87ef0e9e1f9c160884288df003c6e3842301aa033c83f8d47006e03542374183801e371c21180d5043e1fbc3f6874f0f9a1f8c0c18db701ce03ac5ff8d47006e11be40083c308dd060e151829f0305179e40d87e6830737346e780d5001e371c39b8dc1007a08ec1b98af5072e094440a4109801e371c6e5842302122ffc072821f1a8e003c6e380d5019e060c0ab846f8bf60b2625b8dc8843f03540078dc70427033c22841838fde1fac3a78021000201aa084c00f1b8e372c21180d5019e01d40848ce5034e060a084c00f1b8e372c21180d5019e02e405b80b10426351c5828037050e37141bf821f13f234bc63680371b6e035406780b10ee60424400874d0eb21692084c10916d22fc437e84b7097e37243ce815518e10a1e01b8db7001e371c21180d5019e13ec22882730fd636d44fc887a843f03540078dc7019e412a109cdcb040f) (q (ReplayFast.packedGroup 6 0xc6a381811a5e062463881551b9215f46e585630116371427e84a08117000c6a38021031a2da48b7407d8042111c0018d4716d201f40458c711e9e1944046804980923f32046cac31ae63d3c0248189205640ca045c14702aa0b24672407d804201765b480fc8043000c6a3805d004237045ff8037011605b403e8dc907a6055463880d5011a373206ac58106ee37148928dc2811b000c6a3808b0042370403e8dc902aa31c4561903f0dfa04041e98bff01ae0232052c0831b862da43ce82c0811b05b45ff803716d20294523849701121d6c3a787e70ee6488c11e407d888e01f4672808d096e18da046c08b02da2ffc01b8db7011a360c3b990231f863e8a046c08b02da2ffc0108dc1006e36dc06b805301be179c3a68759011a035404340df80a6170c10e8ca324d101f6045816d004237040018d47028e31c40bf8d2f034601f46e640d59b6a09b47e4407d893a2ffc01b844701be370c31b80d508421a4c03e40df9b6e01d439b889b1b9e360c3b98f2281ab2ffc2238dc30c6e0294284860f06f217342838dc4814b36dc5ff85c30b7e360c3b9829b1385022e0108dc11b6e2ffc223808b0d2a373c6e687371b8618dc05280d519ca051c63888b30b860b0206ac0031a8e00040d581e1016231c42778a94816304044dd408b8042370404580a59b922b0c0aa8eed18e1022e6e68001004237040018d4716d2022c033877314e6170c4598c71028e33940d581e10b064bc410e408b8006351c000902d1b96108c6e680211b8236dc5ff80d700ea111c04586370e6e373c15180a50ac604dc63340a583c2078c0cd835f0891022e01b80d7237a3e8a03ec0d7248a0222010c3cf0042000c6a3805d96d22b6a010cbff1b6e01743e68db717fe01741c5844711ee008202ec75b0fca1fbc42188b7109e09b41398d831b9e36d40fc877d056e09ac6e2861715e900866db8043071601d47c6874f0fce179c3b9802118e2013c02e883d1b8601f425f84b7256d01f65b48ce5158601f41598dcf0f3e0dbc23e84b5072e16bc11e407d834e296a02ecc71005e04040818ce51a5e068c1598dcf0f3e20f46e1402182aa051c6e48ce5107a12dc6e1400f884a108c6e7834d1b95000e0de81570bf6372425b81bd0bf606dc01081bd02ae372457787e11b86000c0a88c710bf6040406c8b6914321bf42568905001e2ffc03e804911062fa483789bb06323704931803d21221f6c3aa806d047a14f2007cd2f0fc2370c6e581a101b205c401b810100ee00044dd84c11b8242441ef87d31f1a003c6e24021837a055c6e48aef0fc2372c0d0815118e217ec06c800100fe06c45f8805d17fe01d4010816d0386352419884f91b6a2c3c29f82a71006373c3f890431b8e18dc228405d80fe01748728c4a8043370c01b80211b8a130488c402180ea06c40808001137613046e090910fa63e34007c7591f1e28cc14e8bf51b8d000e0de85fb036e037a000c0b1016a000436780211a8e022c5ff80a502da000c0a88a1918e2012441d400381162ffc0738db70006372c0108d47001e371c06a80cf030604246da4183834215a42118079053e218449486cd0f221d3c0e682cf12cd04261968000814b022c5ff80e71b6e000c6e580211a8e06840078dc70846035406780a50f1e1e443a788611b6a373408488db1f6601ac6e08d83006a170c14288868213000401080b501bf0be450c40a581162ffc06f80031b9600846a381a1001e371c2b48001019e02d40e583151431022e0018dcb0042351c0078dc70ad2108c06a80cf08a21fb43ac91cb011631c40108d47030602d40b681710445022e0078dc70006372c0108d470ad2108c06a80cf007e05e417b80888043000c6e580b9016a02dc5e380eb17fe36dc0cf8c71014a1e1404580211a5e06940ba80f702b5022e052875b016a02dc05c8bc717fe00dc067808a814b067c63880b5016e02e45e38bff0006372c06a8f8d0e9e20040a3815519ca372425b8dc3021237d4052419f816a02dc05c8bc717fe00dc07581830006372c00086cf0daa03540078dc701622da408283111a5e06940cf820703f61e741b7821f10ce088410d85af0b8609b46e090dd1e220e5a10fc001016a02dc05c8bc717fe01d401b80eb1b6e003c6e380031b96108c06a8ab7053e0cb46da4207816a02dc05c8bc717fe00dc0758db701aa033c3b98d830fce09ec3a687590115067e0758db7016a02dc05c8bc717fe03540078dc7009e01443b98d831b821f9c13d8fc321b9060e00180010daa2bdc1978000826f069c25b8ce4814b02946e240df801e371c0018dcb01ca351c2b480e71b6e035406780b919ca17ec2ed878f0f161e4c3a7842d0fea236c06f8dc301c6370475c85e31b9d008600086d30d9e1b545b482730305000e0078dc70042370400191170e961f443ba883d1b86130c09b8ce48007000400180211b82003c6e3819f1b8620f43e98759007a0dc41da80b9016a02dc2fd8bc7076e2ffa0cfc4af09862b0a0c1c3331b69037e06a880112ce2ffc0738866804300040078dc70042372425784b31b8633940c18c431dca037a0c1c001028e31c408289ba8043000426a802102ae2b0c0aa8d47062a40fc6384021800200840018ce48043003c6e380211a8e15ac067819f1dfa04de06f80008043000406a80b9016a02dc5e38bff1002) (ReplayFast.packedGroup 6 0x37040b68021000605fc697818119ca2afc05480df0307371c1e982c90c6d02a60688563000615fc2c383f11b9637246e280a9112e13f46e1829d113210d45e24181830200dc0688757011105c66e782a31b6d010e0688021030637240c38ce5008605b42b18003180e371c2c38170830f060c6e4802102da158c00184b31b96301c6e385871a8e06840e5878f0e9e1304400418382da010c00183d101bd06063c091c082e3351c3c685da81bf200406890b6811b0a74066406f800601bc400886723463e5c5ff406581c2000c01b90b880c743f407d4049a346103c0314021800600040248dc100ca060c6a380211b8e445c3a587d10eea20f46e184b719ca03ec697817f1909008601081831a8e01246e08001007a06040018b6902e2370c046874b0fa237d406f408d800602320b8c43508d24b944b086070c121abc3b9838f219100860108181009237041e7926302e237346e386071ad643220c1c183004204920c1c18100923704001816d0306371c0c38c0717fd061e1e7816d030a063c6978da500ee067453980e10006000401e91171aa61d2c3a8835f0f22072c225881f053a0b1c1778db6830706f40c0800101b2061c697818b031e060c3a587c71b4a3b1c23483f71b9610d46e28beb1b85060e0248dc1007a000c5b4818300d5062e0c380491b8200f40b6818100062ffc91880890eb61d3c4008dcd24c605c4303917f0a6210620c3c0491b8200f40b6800316d2061c0c28bff01121d6c3a788010307373483881708303019401084f682e301246e08001079e498c75b8dc682ab18546e640659b92008490c8f64809301240108730809301246e180030202040c6728d2f01f63b940328dc90ea2000c1e58c431002371c06ac40717fd0196010886f09ee2da437886210b723732024c05100422da480980651a5e01245b980f3020a040467280d50b362a9206ac1a306ee000c8bf89ad1b8a372c07d84fd03210296930899480cb008402890130c9a01fc0818be905e601260108051202619345b48eae8043000c0108dc702aa37241e989910092370c0528377092e00846e381551b92019467283d3000600045b4856b0aca351c6e58441035e26b477480d51a5e03ec772875110022ffc0c481e081ab014403f810317ad02960108dc702aa37240328ce507a612140018dc119fa445c3a58775014a15ac0c540a58006445c3a887cb09d501960aa8dc90042371c1e981551b9200846e380491b86130c6e58565030101260aa8dc90042371c242800300022da41d683c708e6019408081830ad615946a38dcb035e01242628bff03c205c401b80a902da370406a8dc515b60292032c0650042371c672800318864a5c772818b9a8e03ec1888d2e80cb05546e480211b8e10841d68003000248cc0c58ce50996156c2ab80cd053a01946a380dd19a234bc0bf83411949062e0aa92331b9200846e38001030615ac2b28d471b9606bc81f855703ce0d1c066418382aa37240108dc7078e0606001899082e320f4021826082ab00846e3849d1b820f3c2428003132200f488b874b0e9a1dd43df8acf072a0e6c6e180110b5e030c2578997096e372c29d813519c904de628874c8213360c0018dcd0d5e36dc3b980fd84f62c0a054c3cb00f9028607d8d2e80430084486840521a101f689e8800804314b42428003093a370401e802100fa370c9318acf0f9e1d54046c80100d62ffc06d90d31b6d01f621a80a0804337040008b691a8e00849318dcd086a40e2010c0d9007a000c035874b0e9a1dd43df8acf072a370c00884b710a23392001c0010006351c0108dc7011a37245618155035631c481f86fd00fa079c7998f6508e62e04050cd85184d01f60018d470042371c0468ac31b920554638903f0002040445e8b691d8202a40b680a10afe372c697807d17fe00dc06887311b820f7c06fc3f31b8902a6202892c81430cfc0d4408d8006351c00080211b8e161c04681e116d206ac672814718e2062c851899e811b000c6a380211b8e161c03e8bff006e0344000816d011a11a420e8435086614c46e18dc501120dd43ab87c707ba373430b801519a62b4a046c16d00fa2ffc01b80d100ea00846e380031a8e1a4c6e688410d5e373c6db82a3011a021c3ab875f0f6e0b541af8f9f101a066c5c78dca811b09b413d89511b05022e0928121020e127a03ec0211b8e102c0018d4700fa0634116407d8042371c0018d47000201f40f085871b922b0c0aa804918e10086010808b0006351c0008c3700fb000c0d68d468043022c03e8dc30842008422380031a8e000406f85630212077c0468637014203f4000808b0006351c06f810903be023405080a906be2da4010807d1b8609b438e8291051e36dc3b98f53042504260018d47035633940458ac3028e31c42778124811b037c2b1808b00fa370c2108021088e000c6a3863701ba023407ecd37009a11446e087ef06e21eca046cb69004203741af807d1b861084148871d1b060a24147808c81bf000c6a38001011607840d58ce500422da40a38c711d963d3a045c07d1b8600840018d4716d206240c68c71028e05546728dc90116037c6e08371031a00e438e8c23097212b41da88670ee6012c2e0829120a9037e5b49068811b36dc3b98f1f1b69022e01080031a8e06345b4871d0116103c6e0408b8042))))) (q (q (q (ReplayFast.packedGroup 6 0xfc697807f0362018c6e4804909f235240218aa90ac61d8a031c0d9002237140078429034201ec00180010ace03cc0468aa8809312dc6e1803f1a5e01240088dc501b2003c21481a100f61d943f1883e809306c4021c07f00020a7406684391b9e0a9c2a3403f81b2001c6388039006e00446e2800f0852068403d800309fa29fc0ae87870f021d74057878b053a07241af82c31b6e3f7c6eb804904da021c5ff4037800e31c40bc80d4801f00446e2800718e2372c01b8dc9001e109c2158dc31b9e00fc01c83c30e961dd4261814519c900fe1b08dc8801f00dc6e480111b8a001c638803f1b820114243837307a204dc007403f9b9606ec000803f086e2f346da80371b9200446e2807b000e31c400180d900860f2c1b08dc31b9e130c153897319c9010e0038c71007e101c5ff8179015900fe01b8dc9002237140038c710006371c01e80e10ad62ffc01c802107a60f0c6e087550fea010a01bcdcb095e00dc31b80371b9612bc9318dcb086e15ec000846908062da48388dcc806f00dc6e5403d800e31c40bc80d6806f12bc6e180111b8a001c63884b31bea018c6724011806e00440388a5a802300f45ff803f1a8e001c6388179002237040228003014101c601f8d47007a2ffc0038c7102f2035c01b80650eee1d6403840639dce051201fc03f010a01d401b800718e2000c00080d100c605d469780a908760dfc25784b70f76372c672829d01ea069c3ea84311b9e1e7c6e640a98022370401b800718e2000c6e1926312aa1d2c3e88775212202ac3f0838d1095018e068800718e200446e080450006018c050d26301bd018e0038c710022370402280a9006d004601b83fd00222ffa01bc037007f2ffc01ec40107fe08b201bcdc9000e31c4001808500c6351c0bc803f01ae372c01b8d2f07e23704243803d19ca03d460a403d8a22028201bc0631a8e001c638817901ae00f43b8803680c7000c6e480631b860f2c40087510f961d343df874b0fa2001c63880d307e237042438371257a229c2768399085e1b8a031c3d701ee372c0d78001087a3724041800700c634bc288810301ae05b474d816b021e2f6c0894103810615fc344855f1019018e068800718e205d41fa80ad00c63702069c00718e205f406b403f800e31c401f8dc90006034c0d081790ace422a07bc0d11b8a372407b8dc70aca0f4c2118003000e31c401c907f00d503de5b483f281e7001c6388039000610cc21a8dc51b860f2c071d13d00d5035e06b8003000e31c401f8dc71b920f4c06f40d79b8e035c0038c71007e000c8e580df0eb618dc3bc84af00ca372a056c00718e200fc00180de815312bc6e580651ed61dda032c00718e2000c25b916b19c900460038c710006004403184af096e372c67281a7071a3b943a88800802302a406b80f31b8610840038c71007e000c621806b0f0e1d2c3aa87d10fea0ec400880f719ca12cc6e580651a8e02b469781a502ea056a032c00718e205e403240ad9b8603cc06b8003000e31c401f806b0eaa1fd4210874b0fa20ec400880f719ca12cc6e584ad010600045f880e3087e02b2071cdc30842373c6e68003000e31c401f80d700d61d543fa874f16d22b6c8438db70b72038c62480c30a76265a07bc00318863b94210808300024a5c1148d471b9607d45d682af1b9e40446db40f3888e18da031c0f31b96018c21d83f107fa371c5ff80d7084602240c18ce4811301d40038c710006000407a81a70faa0e3414e87770f761d645fd8d4680c7001c6388039000634bc1f883fd1b8e060c5ff80d719ca05d4031808881e712bc6e483d301530fc46e340a185da352201bc00718e205bc07b80031b92418401b4071800e31c41fb8bfb17fd00f60038c710f0a40f201bc3f11b81008688b8fe30aed001e0038037004224b4092400f807a0f0a003c0071b8602a46e483cb001e371c01b840717fe014400188010e961d443ba87cb00e212140948101020602846724071815237240108563000613aa007c0071b8602a46e48003078e01c43f7874f001e37141fe880117fd01c60038dc3015237241e384210042158c06e8450801f02a46e483c72205001e07980a9006e00840038dc724aa2dcc24b846119620552003c00717fe03cc00180a91b920f4c40087550fea1d443c8874d0eb2034401b80210ac611442118425083e372c6e78dc51802020c0af8d2f1b6e1e240078d46800f02a46e48037000600046fc840707fa371c6e2841f01ba0f4c0bf87ef0fda1d3c3f18fb300d601c46c180071f2e0a141ee88670e6e20ba079c00301e604040818ce51a5e068c0838bff026a1dfc3fa817f880e371c0548dc90042158c06e83d30085041e1bb810119ca040c69781a3020e041407980a91b92000c5b481351dca1d4440083d31b8e373421a8ee2815300842778125006f00842b1800302da00dc5ff8189030a351c697819d015237040bf8dc701c2072c3c7874f222d05fe0548dc1006e2ffc0c48d47030a34bc0ce802102da158c0018b69007a03640e5878f0e9e01ac1e886ad1b9102a601b8bff00422da4207802280870ff41438450806f00840b680a91a8e00dc6e3817f00c900de0548d47008637040108b69006e372420290d4806f05b401b80d116d210140448ebf0eba372c3c88df282ff14ac2c8927d095e18da054c0370086) (ReplayFast.packedGroup 6 0x7a435e407f810a1924291851107c6021c38e86c9036a06ec19a8bcd012a119403f4087810a0f8c28880830c920c040dd8335179a2f2404a829b0a46397c47240858a46146458580250a46192437a407f8c920a5c14d873b04be289a03ec6570a62194404e406b8cae19aa02ec1171481004603e8a9100d601745418e471372004455e86e101090046043806b00fe277c16989e1042e167409886410dfe19ec1a98aaf03de29341178011068a0c8a043c06b1c8e284203fc07f00fa017467c86170e0e21743fc8865103a201c043806b1622334c46683451579021e76b806b19a633a2042cd1d130d01fe24c806a80fb148c89f806a80e3148c81b406b954e01ac54e8a7300ba2a0c26e83910e0e217441287f925022d0c665406b80ba2a0c553806b072229ca037c46d121101ae02e8a8309b2071455340658c4e277a031c33f00ad01760318aa718220172031ce4700bb14b436e8ecb142101267e48db88087195c091403f93be2604010898b0cba1b9c01f804513120f8448e90410a660f5c3e0897a807f26044ef85990042262c32e86e70c9225f40218049007e20b442e85d51f6a0eb44c486b1195e297c38783c91d250126010898b08c225fc29b90ed07c225ec1298988808725f42e680211316223410880430d4e11843518c8112fe3eac15d85371115010e01085cd11fa08444ef8981008616644c5865d0dce192401f882d10ba1a342ea8fb5044e0eb44c486d900921a941588bd505ea361c20b40498db2260432486b925e2087423b87730e1e27a2022cda5008714b4291852912f625f4876897e807b0d6432482090d6900861a9888d004226240ca89810cea260c4ba895d064e08bc123800080430084324803d0d722494232888d18060c8201ec975111a192414989830dd600844bc860912ba091c4c0822f0b2a0004190803d0ca61a8c33785d713be20b401fc82508ea4a04296897a807b192435a885508ba0d2a010c649111a00844ba803d0526260c4ae8247045e00041b28320807b00844ba888d131206544c0867512ba242c1938983006f08bc0004021869225dc5628cf709fd003e2aa8ac4801311b40cb40078a4a22aa001c003043a18541958da280073b5c1078003059e3bca001c2e90c2a0cac70a40018042003c6a380111b8a01ec0038c71000600040048dc1006e372c214803d07a20f3c6e68dc91b8e12dc21a858719ca11a407a81a7007e1abc3ea80db1b6d00f601b8dcb001237040038c71007200840078d47000600045b4803d00ca3b943a89117130a20046e380db17fe10d42c38db7081611a47fe86af00dd00f60048dc1000e31c40018dc922b6121c4c7403780123704010800718e2000c25784bb1b92128c2439142801300f401b8dc701ba00446e280211b9a1cdc6e7842b06ee001c6388039001e351c0018001008637241e9806b0eaa1fd442784511b6e15946e581af088226b45e880090149010e6e380dd00223714215800718e200840078d470006000425784b71b96339403280f5034e1de47468a89053a0a8c6da8db706d22f4c17380b318dd00f601b8dcd001e351c008800718e2437c91f803d17fe3b4c06b85bf02da05d4437830d1a5d00f6003923f0a5200840078d4716d2013420790131ffa003c6a3917b1a6d00de5b480010042101c5ff84351b9a003c6a38007080a00dc67284b722be226c0848ec108d100de010840717fe10d40088dc51b9a1cdc6e7842b006e00f46e5403781a2001c63880390006069c044838d1a5e1ddc0ba8f6a804300dc5b4802125f2498a010c037004200446e28dc3001e351c0018b6900fa2ffc2058ffc806f18dc6e380dd002237146e18df50fb61d540038c7100062612010cdc3002237140038c71000600846e386370072037407140218042003c6a380370b0e15fc2c28dcb008600446e2800718e22fc48ab90df1a5e13f41004043801e351c01b857f000200840d581df0692001c2c387150b0a31c46a791570dfa23a44648885068e117c7508ea30f9100de0078d47004206ac00081e0804333946e180111b8a001c6388003007200dc0108df4806f00dc0038c710072339407a80111b8a370c1ba8427001e351c03d80030c6e0f2c6e48dcd1082373c01e8dcb034e08a483987770efe07ac3f187db07ba0ee430b92610cbe1f5406d80d11b6e2ffc1418e78807b003c6a38b6921063b2201bc00718e233940088dc51b86109c0018dc124c6011484880218fae1f6c7728755138a0e32007c037007a2ffc007805d1b81003e01b800f1b8e15a40088dc50006008201bc00718e2010c5ff8bfb0eb200da021cb690816408201bc037002237140078429034201ec06c8764806f028c0038c71006e370402280111b8a000c0218ce5009212dc6e1926301c501266e0800f000e31c40018dc90ace121c1e88991094a263a021c00718e2051477287510ef21e3c051829d000e31c401b8dc1008a003c0d08003000201ac03492631b9a10d401f84690ac607341af82c31fbe36da01fc6af0d4605c201bc00f0342001c6388003006e00fc67280f5028a1ddc3bc8ee51ebe1e3c3a88043053a028c0a685db039237242b1835f007201a408d82c3090a36dc27b8fdf25c9010e007803f19ca001c63880f50022371421481a100f6000c458403f806e00446e2800f0852068403d800316d2)) (q (ReplayFast.packedGroup 6 0x2a09cc5a30c5104de26f894682471bcc699852709ea11cc60d892d20a2133c0918888826b166c36d864f160e0284580861905f21802095c5550253391c536412389e6153418d84d0814b032c4f78aa10149046e8cb8e4703a5044e2e1840d0fb1043e17092270c9e334c24d8e1b0c7a318c09289230da21b4c4b8410998c6250a083cfe71972041669889de80131fe4403800882070c2413840f78c0604e207accd313e903ce4ec8a6b01c7019c00740e18f3a393a06fc3210c39037628589fc81b30b2c16689ec81af161c42940d5913e1daa069c49b0c790346647870f1965033e2968890815b14b48bd40458a92011456f834514423e2405683450d7902b628f9239060902ae5d783c5174501161a9804481530cac46f40458a92147c095403f804a2ae2007c00f068a008601089811c8e2952010c0ab001f00fc02286dd1316033c4bf80d1130202a401086e912ea0bec00740a9925a1b748f84021808a033c4bf80d113162604010898712ba02b4223876d0a661ce44c181410f4648fc05489df10d6168c1928ef081530114067897f01a2262c4c08021130e02b4223876d0a6602a2068c8d30089033e02284f10042261c4c5813b12f2260422680ac81531c84666808880cb140439484470d0d011602284d700ca12644c04065807e011426b85290db225740328e4b13bd01964c58021130e14e47658964808b00fc4bd898b0042261c022898112f201944bf85291c9625744ef853922f22592032c021130e262c6cb820d0ca6195c299853713be22fc4be404592f200fc010888d008a19fc5b58d14808b193401f8d0f131600844c389df0cae193401f86d912f62564022897f089a0ce44bb833f0e3a25d429186e912fa1adc0bd830a808b1934556403f931201944c086db0c9a3a9403289810042261c054897913161b844bf844d0f7a010c299853713be16b44be40219316033c4bd864901a22604227897f007e25e4010898901aa1b84382859d00de25f402282aa804303444c0844f12f6182401092e5049216743d588c1093600fc227897f0db62234069821718c6285c19040d38f560e2c4b485cf07ae2b744be40d180ca26244bc80d101a60082068c06513121b642d7852909e60342067c253019e2622068cf1b130603444ae40cf80ca321c4c040458ca62624067847b008a277c3a48533229501164c480651302113c30b80d48043277c010898b01ae277c06c8045130103664ef80dd01b225f206ec97f09ae25e429b8649008a260430489430936260c4a98d2b10f20df206bc045130225ec010898b007e25fc1c580d712fa14dc7e087f70ff23a7440c856d088e0774329872681af011406c898081ab25fc4ef8045130203544bd8021131600fc4c484f712da1b84382885d10c6216c3fc88311d3a035c1c5849101b3148c72f40d78dc2250c4c1895d0b3219743468d2b045e17542ec853312ea0eb4710897c81ab00844c589df0746234c4a1898912da260c4ac865d07c20cec29b8965110225f2022c065131201144bc40d380ca262436c80d31306181c62983f30f4d034e4bf803f12f2034c291852d0a6225f44bd853707221244861895d15ba1ff40ac83d7105216a42a540d380ca47544c4403f92f2135406789891c463c6c4c1895d01a6135c296803f16d60e72069c979019e262426a895d1e36260c71186d90a5203468c0803e819f01942718981089e25fa059c605235902b62d7847309e21c7c349852d22be19841d2838b13661a144c189df10d604145b5812081570d14055400f801e25da055ca5500ca1a044c440658dfe0194055898b06a60652055c6ff015602b2032c95b00ca0d4c4c540659312277c3708fb500ca216c74e8c9d0cae261c4bc83911b0a25ea056c98909fe018c4bb40ab931222345858ea125ee25f47da86530a6e216c6ba8d1312fe3a744c186c5186a48344c340a989aa04ec47c40a599e21aca051c04f1f61028652885c6810b170c1c4898c80ff375c358405f80be3d14864405fa1923aec1c185c8804b01fc2918a850049013636d8d70804b148c72f85230c92021402f804d07ce00943c18d90813b44b4555404d809a192429180a0811311dc4c0404d809a119422e8bdb010a017c324807f01121f0a026c07f0c92021402f8089009a023e1a287c2809b1924291841708220134042807f00be022448180e70d6a1ae404e85e5090205a42e6873701ca033c1c586930e3a023c2ff80a31b0a04a2051c0a316a205ec59540a381462e0c5c38b7516ce2c8c5a58427049a0f240a88a1524ad028e0518b6516da09bc1e4925a8147092c0f682a104721e6c3da82d7039e2d245bb8b79037e3092047cb5d16ae2d6c45a8b5480bf192429183eb07da066414682a9216218e402f81670da219cc1198c810a2a023c52c40a1803248cc28d409d8c92105c25889028113059424582de810b36142918649010a0fac03f80890e3a1b246cf8265004a06ec1c983e31b4a0f9c0dd86c91b3e0074132808119020eac39d8d370f8628741b640898a220092042c6490a461c743638331220d01fe3248523010a01fc67a8e5f0e3a474c0da808905360a5404a825b1282023664086b4811301fc32485230e3a1b1c3e28e5f23a62c2c67a80851b4a022412d8285115102260da91d30c920a5c04a8bad0d6a11746258bdb010f) (q (ReplayFast.packedGroup 6 0x34642968c05011a0bf404f813f0dfa0bf436e8d1908fe14b46028ee1003d027e1b3832b0246078a00fc00f14c2053c00f408d88fe0bf42f7835a80cb0e8c092405d8db615042de848280972c9438e40359df2242c14a401f82ae335200dc4e504a90016002801b1e66273c5b5911b13be278400f853513ca1ba4032401f8db21d8c00dc01b024a3334677401ba432274c3788711001e006c00f915f13aa056c26f80d113ce1cdc1bb889b197e31ac01a89e11e36182465486490d6a26b48bf89c10d3e0dac6508894806b4864226869501e632241b583fa803f003c00f915f02b5007e00d840713a626843788711001e3ccc01a801f0096275426f85b501da2a640ce86491d91012e23981930e2500d6223838b13a60eb475d860513b600d48af89d4806b137c24787dd07a9006e4e986f10e22003c79986d922b627540ad84df19360e441e783c513b632cc65386051c46193421a805f252202e40bd40058306006c007806714061b6479992190dde1c4430280a7011a027c78d8a73247e2a5400288e3001e02d401a886900ba151402581d51df21b5423f87de816b17742ef8d4f02f215342a882d8809701742f5869a806b3c6c79986d9031e06340a190b3016a0324948858e800b2b042b1821d11ca3aa438985e3043a09b41058edd044200d40258d75000a277c721865709f6269204fc08d001e1bbc3888605013e019c8af821d01e6003c35580e593560394560409f811a003c79986ef0e22181404f86d10bba177c389819309ae061204fc0f3011a003c79986ef0e22181436c809f00ce030c4d58ac101ce2a640d7818f12be0782073c00f0dde1b64434818d21661c4c18c847b01cb299c0aa8a68813f003c0339219011a003c37787110bd6017479980f30db226ac0e1915f09ae2a5404f8c58811b3ccc3778cd70e221b640928175151e11cc2ee80e311c6023458040a7801e1bbc38886050311027e1b5818f0bbe05e2046c0510cc10176434836b0315007e5f8850f0995006e0c18f330db21bc438880f9022a05f400d805d011a456c22d88e9152a007c1178a25030210d48bf90c91e8a0e3c0538e231f72080c94883450caa18bc6f583d11bb502362e18053043a1d1c307405d803604543788711009601742e1838f118d01763788711003606640be81151e66456c22d8a95003e08bc512840920cd007e4ba805d134d006e90c836501ce05f4046801f14ba3ccc04f80e5206a3b3400d810105122ab2073c17d022a04f200fc08d02fa0454799801f14ba04f4073809f813e0962073cd37003640d204fc153001d007e37887112432045479986d906d6039c04f80ff22be006c54a8149003e050c183879705d5052608a88691a29023690c83650de21c4404690bb0fb2183a046c17d022a02340c58d14827b062c007408da4323d6436c8f330de21c440a48bf101020454016801b005e042c09e8d9f17ca477c133859d0c5602343074149a4323ccc0a48bf10321064e23f907683232c5c19a4149822a1bc40c88669153609dc0a4800e832311cc7a1915a82fb3ccc12340f99e66091c07c41019f02027a07cc18301f2040490c83651e661bc40c987110db205e40be8199033a065c26584c90daa06420cbc6f11e66064c0cf81a11452065a0d0c6f10e2216ec2e18f3319b21b6492086df04322f920cfcf3311ca065e8598196833b1bc479986d90af22a620ccc5c122fa08720cbc869001d064636c86f10e223ccc90c819108fe3d620c8c1c10e2505f60c98179016a05f40a1847f021607020bec17d001d040637881831e6604041028125077e26b42398aa282031bc40c884bf24321c440cb86d9033200bc08581870dae183c2dd810083333d6490c41979eb228a408040b9816a02e48188142803f006c00f89170285064607c9219001e21a41b5817d849e05f2080c36502f103e637881830db203e40cb8377032204047ad4191a4321bc43888f330321065e90c86f10e223ccc0c9819198f6003c0ab814f189a30b41b5903502f2170c46740f98de2060c7998191001e064c63d80f902ae053c6268c2d03562a6407687a0832705d409240f98de21c4490c8f330db231cc63d8c7918ea055c0a780f9189a30b4002836b153240d407281790af217044724191a2fe003c0c890c9077e26b40648193024a3d9c755419398e631ec63c8c7718fa053c2b28c2d09422fc427e8c3e832300bc1028c7b02ae053c62690351859060e88d81830db2486437887110c0a14c41b38193032e3f147998cd720ce06440d981990e2611cc0e8812b0ec60d0413c8306833348641b386d91f8a0ef43b18bdb08c614020cbc53108fe4afc7708d18832314c483d9231081e3f620c7d035031b042c552418b882a29720c4c06714d9061e3cf90c91951040608088a50c41061690c836706ca297447291c51eb221a20c1c6f10e22391c307418194020f441e58dd080cb195c032417f97ba033415786b482fb282c50d417b81da21a20bcca3704a2093c630417588e618ca0b8c7730e1e28b20b7d23b13bd05a62f588c482cf126c1c7408b87460fbc43e804f0116129a0b2c6d91d4d03d633f834501e9057e3028134821f1824087415d859e39920adc9d5022e26820acc6e519d9055608b84da808b011460f414d8b4e2b2a067d1af019d051631f8ad88283004455d400b8cfa) (ReplayFast.packedGroup 6 0xbc36d82db0502299436a86cf0da63bfc01f83770ae2134a01fca650da61b3c5f280bb06b900de010864f024200dc36986cb154203741ab8084806f00fc017835303d2193c010844f06421ea40bb8037114601ea042cbc9027501ee49280b5108d00de0108353005e0c8449287a90dee0d5c3278121160e09040508eff0db64a2c558803702462f245f2917306f603a41968296807f00841a98161005e11c40434021807e00842e1864f0db601ec1408285010a2fb41f986b4810b1a8c080407b807e00842dd86db147642143528f1507fe409201ec6af0d4600f201fc03f00f604446698603005e0d4c2d8407b805e182466986bc80cb04f44e8403f99a600bc01f919703a500fe304802f19a6021a010c805089e00bc669803f00423074369859f0d961b4401286db01963b8c54f84d31a92311a01fc02f0c9e02140108c1d05a6167c01f86030c120a64625845d0826026c0328be8804320143278299074e0e7c5ec83a30c1200bc0428cd3089e02b4195807b09ee00846b140ad982e31bc3dd81e506a22b9a042c2e3225100be19f810f029200bc15a80851952489c1a18c80810b182419380ad0c9e0b841a2802f0c06021435186db06621c742d489ef0886044c3b740ad8ca600bc30192130c120d144e98a3f015a00041178ab11d422bca056c609064d021615b8d0b0d2100be0a783450212193c17082970db6467c3cb871d0d6a0ffc84282110ef645041a2864f05c21b6c0a782970f2e1ad4084871d07fe4214108896d005e05ac3f49227010a0cd2017c64f05c21b6c0a782970f2e1ad422783452282042438e83ff210a08447d580ad12da1824017818706020cd46a48c3a829f193c17082970db6408411a41098c0604220a4c3270e3504fe22789b48207168c3d38ab30cda1b6478d833d10261c2c0818ef8808b1ea436c8ba5008904f62b78a3c824703740668bdd055e1aca03fc07f0d65037633b8c57218d03561a28123013f465c3378be30b3a035460e8951013d035668f83871a4216748cb86db0dee0e9c1348be4813f465c3378d210b3a191c36d86f706a61cbc15a834503ae0c8c1968f19187a35b406e84bd013d004e37f801301a90446088813d0bda1c1c7da88fe827b0cfc3838111199a340c852411186a63ed44cd870681bb1b6c694407380e60e12057c073015d03660398f7a81af01cc7aa40d585f238947d38b09016e1bec19f82e905f2166c7128fa701ae1dcc25f89e105d23a8c06a8e0b07960f2445d40d7816e1bec19f82e905f238947d3859b0b8612fc7518a0d01ab037406c8a1f059e2732009c6fb067e0be48c185eb05d202dc06a80130279035684e8615027e0ebc1d385df0d060be437d91830dae179411f8033022208fc17c8d9f0c9a08545f640138bd6460c37d833f05f228a49178fa9002621343b788f101aa054406b868e827b48bc09e413f867e37da09eca290026283205bc33f214902563d1801e806b231401a4045808a17d43768095027a2f2432586d9016e04840bf82b50f2e0a5a09ecbc91902143406640959792192c60b8bc71902075c6c2829b071e365422a40458dda0a2c23c8457008a025491e81ad1992033209dc6491975048e22788e0824319e416d86b2822b2bac4ce89f6820318c4209409588ce192c04a8cc0817314c43218cd324d22d140da857480f7113c7b2407993d62ec203bc64d0e7901d64b689bc80e701dc1a980b900e6217403a4077817201cc42e8d4b11b101d67da890680e7048c6668123100e048403a8073161501d603a80b913be447441b885f104e3ed4383927f09aa0e2c486811500ed01d64ef8115017201d441b885f1f6a1c1c4a584d5017204ec03bc92f09ba24e203ac11500ea04044834075817201d41af81e9022a04f4479807700f601e44a489571f6a217440382f91f4e11ec49e91110a9e24d203cc0b900ea0d7c0f4813d11e601ec03c81490b261aec381885d100e053c09f86530c45053e03b807b004a24ec8888d791265052603d80790c4904fe32480b900ea0d7c0f480730b36364c3018943014220e402e413d80f601e4593412380ea0cdc46a4115817201d41af8a2080eb02e403a870301721b8437288dd022a0d1448a407580ea23ec0128d8510ba201c090c07700f6048203ac8dd022a0d1442e8075024602e402b885b1d3a04f4487894512961b941318723241a194c87788f2827b01d442e81230d2601cc07a89de824720d449f40758172015c42e883500f601e403a915102460d144a5412391aa0cec72388ac80eb277c46a80b900ae217447788d9117216743d788070f5a02e403b807b02b201d4329820b0c6a33fc1f5812191ce44444754115867e237203ac07500f209fa080c0b900f601e469c40b98202237405c81151201045e4229198822b2e6c3d787088203040448088eb022a001427888e6822b1ebc00284d51e5a003c08b8d0f1159040648087af23ad03fe0ad800e81f3489c04140e796562c8c34a8b3081a31b7416e40bf8c923eba05cc3391159020e0408083017a02fc84a40b581021ee2046cfd1053500a635e80471969009e0148027011900de4688037122502a61708614803f007c09040a78106097204fcc31001d02360198e970241008607980211956070c4d44065827e0bf401686fd0151007e0178065148e142436e813f0dfa)))) (q (q (ReplayFast.packedGroup 6 0x1b641938b590112025c1568be1009603ac5a6404b8e321c5c0a8814b00963d9c59b407d814a1b6c36c80a903b501ae36c8327015a016c3579105172601f405282e500d60ef45ed40ad97321b6419340a5855e02b40da8dd71e321b6c10e87190db20cac5258b4d041e029404440ad8db21b6c30a921c80d71b6c36c806b0c1a490c1b28b9880d701ac05640859776021402d40ad8db206d438c86db043a292c1958089041e46fc07580ef169a02960a58157038e2cdc5ca915909661632035c6c905ca01ac5508c0280d71b6436d81b5043a01ac509836516b101ae0da86d90db60874035861116c101ae0da806b012e1b6c36e809d014a140c0da86db011213847a386d90dba194c0568bbd186613da056c6db0db21842052c1b50db6022436e8a7d09c201ac1b286db0d861b2418e8001172a12dc1268ea1172217444fd40978db21b6c10e832716b20004509824d00ae276a042d17520a60f3c5d14081972601f61e48b9080d70ab4121801d00621b6c36c86dd0e2e016c1d586111746254c1e28bae80b7016c04280a51559016e079806b018629dc0598097016a02b404288e314d214dc0408b9700fa040c2d18d1304c602448128a730ca6016a03ec081172e021488d89df016601ac536807d14e5020604080ac816702dc0564081867e294a035c06b14de021405980a5010a3bec05685b70c0a1aa401f86f30db2020451591c30a810206029859b010208fc10d91c30a8502d605a816d198a0cfc05640b5814a021436c92d9135502b604280ad000a025c37780a5016a29b4302859b01421d041dd84ab11c621d205ac0ad010a001427880f3010a029436c9067025616bc007852301c902b652980b5015a29da05ac9d3147e0d7c04b80a5010a42946628cd314da02d488d8a72816b041c43b8743129e041489140ad80d629bc04280c3068a037a04bca6f00d702ec4ef89d3017a19740568085067e28fc04b8005017602d42e680a5006a08bc000870f00d629b401f83cd1bdd01ae05e865d015a0cfc51f8097014a139c03582e114e502ee05d80bd816a29da05dc0bb14e6483443988250cb2025c05a80a5010629b48c6851307d1020e04180f48177025c05a80a5010a00fc05d80f903f902ee05e80bb14a502f64e980bd012e17345298085000a0b843f4921302e102f604b80850db246645cb40bb8416021401f8a6d06be025c0528cc5231a3ad472e882301e61c945344097810a1b6404b40b5868a42940618cd3068a3312056c0850db204ac66240a5810a1b6432880978256280a035c35f0dce195c035880b23ed021653a80a5010a18fc3228641016e1162042ca75016a0214088885b1d3a217441280bd01761c7c05680a5162a098c7238a6d010a024412b8225041616ca042c0ad1c8e021453a40918122025c17c8c4b22a619c40b18af8817b02b48528a7500c629b436d92d9017602b485280a514ea018c536848d03b23cc442d8e9d01e60cfc51f8c3914d102ee0568e47158102d60568a7500c604a2056ca75014a331450188e300c60cfc536809f01e9029653a80ad014a256c19f8cc4815b29d4052895b0222217441a882513be165c93f923b0716082c2ae8016814b277c0568cc5068a29dc5368a75014a333c0568cc5005e395c53940ad814a333c6698a6c814b1264536409f805e046c00c4085832a29b2032c09f00ca0d1437f80a500ca0d14042919701ea1f0a052c3530051027e1a9808681370bfc457406586a6019404d809f068a1bfc2b98002813f021c1a286ff1c8e19ec306920f0bc1026e1a98087022e0d140ca8087010a4282032c35300ca026c04f852b010e45c41a2867b22f61bfc3059204813f0d4c0ca806506a6021c24683452141026e1a98993010d01961a287c306a601940238345196901961a280870cf6091437f8323000207cc0324087868a07a2042c66f1222027a03dc9df027e232c4ff401b801e006c079407190aa0d2a02fc6ff158d00fe02f803f0c12191c06a8085063e1bcc388905b00e2031c03f807b042101c601f80d50db601c404340858de2021430486c0810b017c323803f01aa1b6c0028a312282021c06486a110420212043c05f0c12113c3238c5c810b00fc02f91410c12416c3238a2b0b96171451485a11e1e1e9202fc08500be18241b292e4810b00fc66340818db6166c2fe405f8c12191c35c8e6d080639b4040803f01aa182432386b90d66172c4a185c50f5628a402f86d10d96084462d4081807e0c7c29887c280f700fc323860914561b6c2db8d930b360e9c10d8b19029900fe36d92f1007e167400c403f80423bfc00c83f9026100660108b07005e1b6c01b8019007e0c04069403f80f606ec36d802f00422c1c01b80190c9e04d401f8437179227bc359403f80422c1c36d802f006e01ec00c813503762b8422281dd12da01ec222844100422c1c36d844f005e00dc00c813513e614cc195892b156207a466686fd1eca17a4259831c8033020400c802b017a427401f407b80422c1c32786db00f6427417c85430b3e166c04380851319021e010864f0b960e9c327807b0042427436d8b0705f2150c2cd859f17d202164a9876880f700bc01b80210c9e01ec6c98dbf0da21b4c365859f12a6131a03dc037004201ec920813502ce490410c802f006e00843278bd9014901ee10c8021160e) (q (ReplayFast.packedGroup 6 0x8e00e80228077007461a40398722016a01ac527012a398a017c01d1d4d006e51a80a6800326bc19c8a5711da281c00d8a8b005e0d14000867f13bd00064d78a070672295c00d8a8b00022a4c1a28115005e395c5484001805e2a4432788ed067e001401d815f14860d144eb89df079a2a3401a81150cae08bc6f7870f0001006e5038ccd135e00e4549833914ae00f402d8a91000a13545038a7924ea20640b2801a807b26bc01c8a93140e016c19c8a57007a094c53c40398072011a01ec5af11da07f44ef8137001d00ee01f83450c9e020a01cc9af06720cfc52b402d8b5600b4134809b021a35f2018c01d0ca21c742948a96803b00ec01c803100b60f2c1e9801d08c22ea201dc03100b600e400e846100961c5c62286b50e6e44ca01cc039006300ec02586db0dba00c4220803d00822e2c5d091fb06ee3ae42618b1d148e365459f8b2d00da01ac5af4041895e00ea01ec0310076012c01e84af171500f6018805b079e014c01d8441003a012c38c86db0dba1c5c1158461095e2ef4261803d00d245fc1fb86890b9a17ac58e8b6f049e01045af821d00c209b402783b3160601e44344069807600c402d83cf00a600742578bbd0d462efc15184650db61b645da83730c2200ec220801d0d261734634861b149e2df201ec6a30079014e01d84af177100c602d803b0db21b74018805300d20f3c1e28073175101a602d80530dba00ec36c807300d100c601d86d90dba00c45d5807100e715ec27b40718dba1b6427b801d00961c5c35a86dd0db61c64115803b0afa01c403e8ba680e300ec2be8b4f0ac62ea400e804b0e2e1ad45c280db0db61b744378719045614cc34983d7083e3b3c34f87ef0fda0dbc3bc87e307b60f7427c8617175a06ec049816b09662dcc5a38b3b18fe03ea018c6db0dba1c5c38c822b00b600ec00e804b079201c403984610afa02fc5a880810d3e2ecc018836f084e02245ae8085029612cc59e40898db60e3a042c04b1712457401d801d0d260944912874b0ea61f1c3db8bad057a0f740e7850d0c2e09ac5bd4081809600ec03ec3fd01e22eb2039c6dd0db61c5c38c822b00b60f2438680718076007436186c717722ef42308071099e00940dc4071803a1a8c01d8437007b01c401e8c9480a704641e883cb173900ee029803b0d861b1c26686d9061e0c9a036c251011217ac5b0403b803a00ec36c846101a101ae13d869880a700ec59a801c8077014c01d801d00961c5c35a8c450db61b74035807300b60f3c036886f0e6e3d640404073977212dc5d4805b17261b6c36e83c5173e21bc7ac406d974212dc034406b967a215c02d8737079e2ce2034cb9d07922e7a029c12d003a012c38b86b5188a1b6c36c88570bc6184201dc71909aa162401cc6d90dba3d9200ec04b0db61b6404686d900d6014c042807300d21b6c01d801d0c2a2eea00ec04b22ba1c5c36d821d0c5a07ac00e826d11ca27842e687190dba025c03e835f014a01b401c8127164204cc07388b50bc62ca2052c74b0ea63db43db912b05a20a7c5b2407d812e1b6438b804b0db6087431681eb003a23942e6807d0e963db4895832b0001025e36d86d90c2a44d203ec6dd00da00e4093925080d701cc03e86db0db201aa03ec04b00f9023630a8b8c80d7093c0354053811a3f2c03481f921f2014c38b871908350236025803b00fb460c5c6403b8db201cc36d803b00d718545b8403b810a1b64039808913c2023401d85cd00d21b6c89787991eda1d643a58d5900fa18545dd806b047647f2046c5cd00e601a45aa8b5d116a1a545ad8b610bc62d8a044c08904a2093c5aa408980962d5c1268b66810b01cc034804b0db61b643068b8d17762dc412789e10d2a02145e1407380d2012c36d86d90e2e089c039860d24262e345dd8089011a2d8414a82511426272c4e489c70d2a1b8a046c04b0db61c5c0fb80a481131b6c136821d011101f603486db0db218548ba40738db21b6c03980690c2a01f2039c07300d217ac2f98bbb17861a544f0825117323dc45b0407da2ea016a039c04b171a17ac025806917122e141e4805a80d72d840258b8d116e2c7a034c07d0db61b64034861516c22ef4046809680d3016c03e804b0e321b6c36c86dd0e2e135439a8615171a2d845a9825101b600ec03580ab00e608ac054922500d2052c0998b991f9e2d02054c5cd086a012c5c6874b0e9a3db43ac912f116e2dc458f82b90be603a41fb8bc3019a2edc151819b221901ce21a8b5300962e3425783bf22fe12dc5e08031176e2d0449889f30852052c0398b7080d7012c5c68251080e01ac07e8b1e812f016c02586d90dba1c5c1e883cb173a2e14203829b163609ec47a408d8e321c5c02d809721e201448a7813280fb023403e40a58c5a087203ec05b230602ac052918300b6012c36d8717086a2e3404b80db177a08741c7826d077e173425784b717822d040d3807d0be62dc412780a908522edc1fb829706621d12054c2a101b2035c181835f064101f60d3804b171a036c38c86c50d861c5c5e185f9054610c403e80af02663b940a3838c811b014c02586db0e2e087487c84070119029636d86d91a2d025e1e88ba281132dfc13a8b6080fb013c178406b8e321c5c5a98bbd02a2052c09980b11681012e025833f0149012e36d807d043a01ac73f82eb014a) (ReplayFast.packedGroup 6 0x7a008ccfb1e4e39ba006c04b011e0034008802106ae00241a280448023004c00680110c961ac433b86b906ae2f22009c03b002205141a288e080230d5c1aa8c81007642ac1a288e1001b42ac01b91d28013016c00780670011000e001889c8017000c6fb40098006278a003c003002e0d8a001c065000e004c008800b00120cfc84e80030c8a098c01e8091069e239450280b9001a317c04c81388007006c00580090026004419f86ff000618fc308834f00fd006e0058009067e194c0128ea11471002e7238007800e006c00986ff00160084309400b8022001c3d588c100362c1c2ce8cdd232e01740054007804a001c012833f1969006e3e1801b067e012200dca11011e36bc3498013002200946ee88a1093235542ce80f30c760182009c0250026001c17c80110036168c02f86fb008611ac00885a30c860004032811110b63a7442e8807002600945558d0d0061006e00886430b46004c012805f0df6010c235801b003a008c450401d804a2a5a00dc0110c86168c00080650222004c01289091555004e24c80110c82465c005805b0222217440388170df60c0c2d185cd002623043d580a10742266424d80d300ba1504038805312d23f240f5823f003a11ac584800107ae34947038de90a0a0a942ac40138022002c40b85a30026337400d85e303fe205c8cb80330e7e029c57d401b80362fb2009c00b00ca00b4009800b0dfe0cfc195402d802219042d18d930c062acc05082371f910046005833f00210066226805a80230044017802d00322382008c065005a01540088cd319be395c65640618a6e000202ac8e1005f1264016c02f005a0094450402f805e01940128aaa805f277c37f802f1cae0502017c02f0a52011a017c025152e00bc97b853700e900be7da885b1d3a1b848c38010805b00b419f8008805b01940128aab005a012c017801102ba277a017c6e1009607a4088885b1d3a009456a918715ad00b6016806513c900b60179141005e0154370802d000214dc030801900d22782030c0010a6e24443298f390e910156016856300aa00044df8cee80ab00b479c8c21005900be01289da805b009401689da804b06540318055005e009403280f300c2337a02ac04f00a901a63de805a804b0654088885d104a218c02a865113be05bc1058025106600940ca89df00aa19440088d0700d20d14088805510ba03cc6668a8724ee016a012c19502222174412816f041620d44ef80550b2e49fc1c5855d0ca200940088d0700ca337a012c065005e0654088885d104a05bc105883513be01542cb927f0716157401280f30002349c66f402f805e0152030c11110b63a747508f351a4e194c03b405580c61f0c00b80550f8614ac2d786ff00c101560328dd90f86065469688e1022201541f2800080ef0304000406180c2000a03ac0250001007600e85fc80e700740c64071803a2462037c01d15f901b600e8a4480d700742aa4069803a3a92030c01d2301017e00e8a7080a700745404047803a4bc2021c01d0dad00a600e87628017002c00486ff008e00a4029805e80531bfc00480490052002c021805b064e011c2e1849909ee47a4478892702d2283a029c49909ed011e023805a8087016c021804789d2003a021c05b0012012437f81410e0e216c74e8065139e27943728043230e277a021c70710c61d0c0218653055612640008d2301e5010e34b844d005b1264079400b808600a402480090dfe016c32683a30a5a0ca400583ef0116411424a8327009a184c6058e36801700741d187ab0b3a184c00583a9019e1be47c1400b80160e8c193832900b628a4016804711e201dc3b74043803a002432690cc805b00748d78ee908e60382014c0090c9a00a4298801d0e3900a6004804900b6010c00e859d19fe0194189839f0716193460991970cfe00b471d8daf09ba3ed442e8b010ff218ec01440438012010c39588090dfe012430940438012016c02184dd00921bfc326812f0716021c34183a700a61c1c42e87f91f820004291849914c612242358bd90099010e02d8009008612644cc404380921bfc0a0800900b6021c4ef8a87003a1934021844d1d4a29ea029c9df00921bfc004864d025e021c568805b00a612640a08069057e018414d40698e661a7422683d880c310348bd4053810e2b44381885b1d3a126402940578a460002029c553136e39cc4da40498092002400c8d8512da016c227899900ae250c1c5802500a61c1a02bc009009200646c2806512da016c227899915a21c04431883113be04fc6778057067637f403d405792da01d429089a680a721743fc899900a50126004809f001216746c2806512da016c22789990c8e01243018a490e02217443287f9103a015c06280011c7636bc792806f141226c202bc05b0012113c6c289990092180c4b68a490e0221743fc838b004a014e0008fc11c75012600480f70012361402d844f13320124329806515a21eac1c5844f22821c14000885d10b61fe474e80528093167432380a100922302029c0651f8229ec2ec8a86808f016c19388f1014624da014cfc1000100260ca8007808e4284666804700b61bfc03281e914fa00a485084dd000e014c000800910b9014e79889a2809f00748cc404b803a425a023c05713b60106071805a8003007400085551c8e2a2a01ec09104ad))) (q (ReplayFast.packedGroup 4 0x1c3c001812501fe275465b8eeb13d603cc35f80ed001a1eec4f281550015004e004800f000a13cc0798015000e1c3c001812510fd001e0018125186200240018125000a13cc4f58eeb03e21afc076800d007e40b43dd800b043a32440098006802b00240018125001e00142798017002a30c435f81f0802f005c0048005008e003427980f3001e13540018057004a03fc4ea86b713c9005e004800509e6005c35f801c803f00944f0401d801200143878003024a003c01280ff196d005e001812500120014387887f001d005600181250c96247c0f881ad00d9004e29b809c8017015c00b400799b6051c6324003999a000c2788005000e0c8479f4007800e234c19f8ccd0015001e66680130a5e001c27880050f85004e666800709e2007c00988d7000a0cdc48d4013803a001c731801308e63334028811d002a00740038e63002635e408f86fd1a663614307401f999a007c00e80071cc6014427880050dfa11cc0118013023a009a00ac17315f20052013c8e105f201ba011c02b004d007e003801d00d600d2003cccd0007001c001401d999a44ec001913b000f00a400386430045001e0278006802f005c000801d003e2f9a012c06700b5000628b800080431474000401f8aae000200ec55b0001006e2928000802f11ec000401380a2) (q (ReplayFast.packedGroup 3 0x2fc400189d5096612b400784d50caa16644b5861f10920f5c3fc8021246a3f0400580fe80230024020800113b6001400384b7095a1bc42ce804302160052000c009000e000c02089d5000a12cc01c800113ba00444f0866700b235044f240118012000c02089d50072001427980f3001e1354008911b13410006004800717e200044ef8005096e12b437885a3008601cc00acc0d0285000600480030082275401c8005000e12cc256800f09aa338493f846d105600043ff801b1cde2682009c5f70099001e0038009000a13cc014400b8006275401c8e4713b5001e007802513420024007800509e603cc00a80070026) (ReplayFast.packedGroup 2 0x104001804f0ece00044e840039de6000600480012236000403a800f004a0024000800d000a13cc079800f000627544f2815513410006004800509e603cc0008019003e003a000c33f001201040028007096e12b400089db0016277430280128017002400889df000a13cc07980410002276c01f89e1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37795 : (runProg 6 (evenMask 217) (s37795,get4 s37795 0) p37795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h95 h100 h102 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5195 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1960 102),Z6964,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2665,Z7663,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3927 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R Z5378 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2865,Z7824,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4307 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5778,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7252 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z680,(R (R (R Z4793 u26 26) u76 76) u90 90),Z680,Z680⟩,⟨(R u65 Z1700 65),Z6490,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R Z7484 u52 52),Z2491,Z2491⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5248 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z7019,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7710 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4034 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z7151,Z2185,Z2185⟩,Z2908⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4487 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6118,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z7283,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z6614,Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z7526 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z5317 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),Z7060,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2803 126),(R Z7751 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1183,(R Z5431 u100 100),Z1183,Z1183⟩,⟨(R u107 Z2232 107),(R Z7170 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u107 Z538 107),Z4666,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z6226 u52 52),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R Z2424 u43 43),Z7404,(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3328⟩,⟨⟨Z770,(R (R (R Z5057 u26 26) u84 84) u90 90),Z770,Z770⟩,⟨Z1819,(R Z6702 u52 52),Z1819,Z1819⟩,⟨Z2599,(R Z7589 u28 28),Z2599,Z2599⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1056,(R (R Z5349 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u102 Z2070 102),Z7082,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2839,Z7799,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5671 u100 100),Z1223,Z1223⟩,⟨Z2258,Z7210,Z2258,Z2258⟩,(R u57 Z3019 57)⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u30 Z1620 30),(R Z6394 u52 52),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2451,(R Z7448 u28 28),Z2451,Z2451⟩,Z3380⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1898 102),(R Z6899 u52 52),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2644,Z7615,Z2644,Z2644⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5201 u26 26) u90 90),Z859,Z859⟩,⟨(R u102 Z1965 102),Z6985,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2703,(R Z7689 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R Z269 u38 38),(R Z3982 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1112,(R (R Z5390 u26 26) u90 90),Z1112,Z1112⟩,⟨(R (R Z2157 u46 46) u58 58),Z7124,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2873,(R Z7828 u52 52),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4312 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z5835,Z1369,Z1369⟩,⟨Z2325,Z7265,Z2325,Z2325⟩,Z3105⟩,⟨⟨Z689,(R (R (R Z4797 u26 26) u76 76) u90 90),Z689,Z689⟩,⟨Z1706,Z6514,Z1706,Z1706⟩,⟨(R Z2501 u128 128),Z7497,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,(R Z5256 u100 100),Z919,Z919⟩,⟨(R u7 Z1992 7),(R Z7032 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2746,(R Z7716 u52 52),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z314 7),(R Z4050 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2216 107),Z7155,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z2916⟩,⟨⟨(R Z491 u90 90),(R Z4502 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6142,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z7300,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3254⟩,⟨⟨(R u71 Z733 71),(R (R Z4939 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6634,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z7542,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5322 u26 26) u90 90),Z969,Z969⟩,⟨Z2035,Z7065,Z2035,Z2035⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7755 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4172 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5451 u100 100),Z1193,Z1193⟩,⟨(R u107 Z2236 107),Z7183,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u121 Z2953 121)⟩,⟨⟨Z550,Z4683,Z550,Z550⟩,⟨(R u95 Z1586 95),Z6302,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2430,Z7415,Z2430,Z2430⟩,Z3341⟩,⟨⟨Z779,(R Z5068 u84 84),Z779,Z779⟩,⟨(R u4 Z1825 4),Z6886,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R Z7593 u28 28),Z2611,Z2611⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3866,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u93 Z1067 93),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2081 u100 100),Z7090,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2850,Z7804,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4276 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1230 u84 84),(R Z5685 u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2262,Z7220,Z2262,Z2262⟩,(R u57 Z3031 57)⟩,⟨⟨(R u93 Z644 93),(R (R Z4772 u76 76) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 Z1640 95),(R Z6410 u28 28),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2463,(R Z7452 u28 28),Z2463,Z2463⟩,Z3386⟩,⟨⟨(R Z810 u76 76),(R Z5119 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1903 102),Z6906,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2648,(R Z7628 u52 52),Z2648,Z2648⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,(R (R Z5205 u26 26) u90 90),Z880,Z880⟩,⟨(R u102 Z1971 102),(R (R Z6999 u28 28) u52 52),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7693 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z287,(R Z3998 u76 76),Z287,Z287⟩,⟨Z1121,(R (R Z5394 u26 26) u90 90),Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7134 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2877,(R Z7844 u52 52),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z431 65),Z4358,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5848,Z1375,Z1375⟩,⟨Z2336,Z7269,Z2336,Z2336⟩,(R Z3118 u128 128)⟩,⟨⟨(R Z699 u94 94),(R (R Z4842 u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,(R Z6542 u28 28),Z1726,Z1726⟩,⟨(R Z2506 u128 128),(R Z7512 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z5276,Z928,Z928⟩,⟨(R u7 Z1997 7),(R Z7043 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,(R Z7741 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),Z4082,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5410 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2221 107),Z7160,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z2925 u128 128)⟩,⟨⟨Z499,Z4562,Z499,Z499⟩,⟨(R u95 (R u93 Z1487 93) 95),Z6166,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7346,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3317⟩,⟨⟨(R u71 Z742 71),(R (R Z4945 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6650,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7557,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z982 4),(R (R Z5326 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u38 38),(R Z7072 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7761 u28 28) u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4184 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1203,Z5502,Z1203,Z1203⟩,⟨(R u107 Z2240 107),Z7197,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u4 Z557 4),Z4710,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z6330,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u107 Z2434 107),(R Z7421 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3355⟩,⟨⟨Z787,(R (R (R Z5075 u26 26) u84 84) u90 90),Z787,Z787⟩,⟨(R u4 Z1833 4),Z6890,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2632,Z7605,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3881,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u30 Z1078 30),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2102 57),(R Z7097 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2854,Z7812,Z2854,Z2854⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4292 u26 26) u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1234 u84 84),(R Z5698 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2271 107),Z7227,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z654,(R Z4782 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z6442 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),Z7465,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3415⟩,⟨⟨(R u1 Z823 1),(R (R Z5131 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1951 102),Z6912,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2656,(R Z7633 u28 28),Z2656,Z2656⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R Z5235 u100 100),Z909,Z909⟩,⟨(R u102 Z1975 102),(R Z7014 u52 52),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2731,Z7705,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z291 102),(R Z4020 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1127 u94 94),(R (R Z5398 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,Z7147,Z2173,Z2173⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z461 u26 26),Z4442,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1384 95),(R Z6062 u28 28),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2345 u125 125),Z7274,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z704 u94 94),(R Z4861 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1736,(R (R Z6562 u28 28) u52 52),Z1736,Z1736⟩,⟨(R u57 Z2518 57),Z7518,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z940 u3 3),Z5302,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2013 71),Z7049,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2769 u125 125),(R Z7747 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5414 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u107 Z2225 107),Z7166,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z2930 u128 128)⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4587,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6202,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2405,Z7378,Z2405,Z2405⟩,Z3322⟩,⟨⟨(R u71 Z749 71),(R (R Z4949 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6674,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2589,Z7581,Z2589,Z2589⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5345 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2056 u38 38),Z7078,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2830,(R (R Z7766 u28 28) u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4255 u26 26) u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1210,Z5642,Z1210,Z1210⟩,⟨Z2254,Z7204,Z2254,Z2254⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z599,(R (R (R Z4735 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨(R u95 Z1597 95),(R Z6362 u28 28),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u107 Z2439 107),Z7440,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3373⟩,⟨⟨Z799,(R (R (R Z5081 u26 26) u84 84) u90 90),Z799,Z799⟩,⟨Z1888,Z6895,Z1888,Z1888⟩,⟨(R Z2637 u52 52),(R Z7610 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1087 30),(R (R Z5374 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2119 121),Z7102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2860,(R Z7817 u52 52),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4300 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5705 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,Z7243,Z2295,Z2295⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z663,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z663,Z663⟩,⟨(R u65 Z1692 65),Z6470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,Z7469,Z2484,Z2484⟩,Z3425⟩,⟨⟨(R u65 Z843 65),(R Z5172 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1955 102),Z6942,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2661,(R Z7645 u28 28),Z2661,Z2661⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1961 102),Z6966,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2693,Z7668,Z2693,Z2693⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3947,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5379 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z7121,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2866,(R Z7825 u52 52),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4308 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5782,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7253 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z682,(R (R (R Z4794 u26 26) u76 76) u90 90),Z682,Z682⟩,⟨(R u65 Z1701 65),Z6502,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2493,(R Z7491 u28 28),Z2493,Z2493⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5250 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R Z7020 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7713,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4038 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R (R Z5403 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z7152,Z2186,Z2186⟩,Z2910⟩,⟨⟨(R Z488 u76 76),(R Z4490 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6126,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7285 u52 52),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z716 7),(R (R Z4921 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1755 102),(R Z6622 u52 52),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2544 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z5319 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2022 71),Z7061,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7752 u28 28) u52 52),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1187,(R Z5447 u100 100),Z1187,Z1187⟩,⟨(R u107 Z2233 107),Z7171,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z540 u76 76),Z4670,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z6230,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R Z2426 u43 43),Z7407,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3335⟩,⟨⟨Z771,(R (R Z5061 u84 84) u100 100),Z771,Z771⟩,⟨Z1820,(R Z6710 u52 52),Z1820,Z1820⟩,⟨Z2602,(R Z7590 u28 28),Z2602,Z2602⟩,Z3616⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3862,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u93 Z1058 93),(R (R Z5350 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z2071 102),Z7084,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2843,Z7800,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5682 u100 100),Z1224,Z1224⟩,⟨Z2259,Z7211,Z2259,Z2259⟩,(R u57 Z3020 57)⟩,⟨⟨(R u93 Z631 93),(R (R Z4765 u76 76) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6398,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2454,(R Z7449 u28 28),Z2454,Z2454⟩,Z3382⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1899 102),Z6900,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2645,(R Z7616 u52 52),Z2645,Z2645⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5202 u26 26) u90 90),Z864,Z864⟩,⟨(R u102 Z1966 102),Z6988,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2713 u100 100),(R Z7690 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,(R (R Z5391 u26 26) u90 90),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7129 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2874,Z7829,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z427 65),(R Z4322 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5837,Z1370,Z1370⟩,⟨Z2330,Z7266,Z2330,Z2330⟩,Z3106⟩,⟨⟨Z691,(R (R (R Z4798 u26 26) u76 76) u90 90),Z691,Z691⟩,⟨Z1712,Z6518,Z1712,Z1712⟩,⟨(R Z2503 u128 128),(R Z7499 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5257 u100 100),Z922,Z922⟩,⟨(R u7 Z1993 7),Z7038,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2752,Z7723,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4058 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z5407 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2217 107),(R Z7156 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z2917⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4506 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6150,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z7303,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u95 Z3255 95)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z6638,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),Z7547,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R Z5323 u26 26) u90 90),Z971,Z971⟩,⟨Z2038,Z7068,Z2038,Z2038⟩,⟨(R u126 Z2813 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4176 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,(R Z5453 u100 100),Z1195,Z1195⟩,⟨(R u107 Z2237 107),(R Z7192 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u4 Z551 4),Z4691,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1588 95),Z6306,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2431,Z7416,Z2431,Z2431⟩,Z3351⟩,⟨⟨Z780,(R Z5070 u84 84),Z780,Z780⟩,⟨(R u4 Z1827 4),Z6887,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2612,(R Z7594 u28 28),Z2612,Z2612⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3868,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1072,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1072,Z1072⟩,⟨Z2083,Z7091,Z2083,Z2083⟩,⟨Z2851,Z7808,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4283 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),(R Z5686 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2264 u43 43),Z7222,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u57 Z3033 57)⟩,⟨⟨Z647,(R Z4774 u76 76),Z647,Z647⟩,⟨Z1649,Z6418,Z1649,Z1649⟩,⟨Z2472,Z7461,Z2472,Z2472⟩,Z3388⟩,⟨⟨Z811,(R Z5121 u84 84),Z811,Z811⟩,⟨(R u102 Z1905 102),(R Z6907 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2649,Z7629,Z2649,Z2649⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u26 26),(R (R Z5206 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1972 102),Z7009,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7694 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4002 u76 76) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1123 u94 94),(R (R Z5395 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R (R Z7135 u28 28) u52 52),Z2164,Z2164⟩,⟨Z2878,Z7845,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨Z1377,Z5851,Z1377,Z1377⟩,⟨Z2339,(R Z7270 u52 52),Z2339,Z2339⟩,(R Z3119 u128 128)⟩,⟨⟨(R Z701 u94 94),(R (R Z4843 u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,(R Z6550 u28 28),Z1732,Z1732⟩,⟨Z2507,Z7514,Z2507,Z2507⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z5289,Z932,Z932⟩,⟨(R u71 Z2007 71),Z7045,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,(R Z7743 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),Z4098,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5411 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2222 107),Z7163,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z2926 u128 128)⟩,⟨⟨(R Z514 u3 3),Z4567,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u93 Z1490 93),Z6182,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,(R Z7361 u28 28),Z2401,Z2401⟩,Z3318⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4946 u26 26) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1788 u3 3),Z6654,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7559 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1023,Z1023⟩,⟨(R Z2053 u38 38),Z7074,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4190 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5505,Z1205,Z1205⟩,⟨(R u107 Z2241 107),Z7198,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u121 Z2962 121)⟩,⟨⟨Z559,Z4716,Z559,Z559⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z6342 u52 52),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2435,Z7427,Z2435,Z2435⟩,Z3357⟩,⟨⟨Z788,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z788,Z788⟩,⟨(R u4 Z1836 4),(R Z6891 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2633,Z7607,Z2633,Z2633⟩,Z3644⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1079,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7099,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2855,(R Z7813 u52 52),Z2855,Z2855⟩⟩,⟨⟨Z387,(R (R Z4295 u26 26) u90 90),Z387,Z387⟩,⟨Z1235,(R Z5701 u100 100),Z1235,Z1235⟩,⟨(R u107 Z2274 107),(R Z7238 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u30 Z655 30),(R Z4783 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1666 1),Z6446,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7466 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3417⟩,⟨⟨(R u1 Z825 1),(R (R Z5136 u84 84) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1952 102),Z6925,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2658,Z7636,Z2658,Z2658⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5237,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1976 102),Z7016,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2735,Z7707,Z2735,Z2735⟩⟩,⟨⟨(R u102 Z292 102),(R Z4022 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1128 u94 94),(R (R Z5399 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,Z7148,Z2175,Z2175⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨Z462,Z4448,Z462,Z462⟩,⟨(R u95 Z1386 95),Z6074,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2346 u125 125),Z7275,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3207 126)⟩,⟨⟨Z705,(R Z4867 u76 76),Z705,Z705⟩,⟨(R Z1738 u38 38),(R Z6566 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2535 121),(R Z7520 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z942 u3 3),Z5311,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2016 71),Z7050,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),(R Z7748 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4138 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5415 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2226 107),Z7167,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4627,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6206,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2411,Z7379,Z2411,Z2411⟩,Z3323⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4950 u26 26) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u107 Z1805 107),(R Z6682 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2590,Z7583,Z2590,Z2590⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5346 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z2058 102),Z7079,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2832,(R (R Z7768 u28 28) u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4262 u26 26) u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1212,Z5651,Z1212,Z1212⟩,⟨Z2255,(R Z7205 u28 28),Z2255,Z2255⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z620 u29 29),(R (R Z4751 u76 76) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 Z1598 95),Z6374,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u107 Z2440 107),(R Z7442 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3375⟩,⟨⟨Z800,(R (R (R Z5082 u26 26) u84 84) u90 90),Z800,Z800⟩,⟨(R Z1893 u38 38),Z6896,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2640,Z7611,Z2640,Z2640⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5375 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7103,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2862,Z7819,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4303 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5707 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,Z7244,Z2306,Z2306⟩,(R u121 Z3059 121)⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1694 65),Z6474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z7470,Z2485,Z2485⟩,Z3427⟩,⟨⟨(R u65 Z845 65),(R Z5178 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1956 102),Z6954,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2662,(R Z7647 u28 28),Z2662,Z2662⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5198 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1962 102),Z6978,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2694,Z7669,Z2694,Z2694⟩⟩,⟨⟨Z247,(R Z3974 u76 76),Z247,Z247⟩,⟨Z1108,(R (R Z5380 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2136,Z7122,Z2136,Z2136⟩,⟨Z2868,Z7826,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4310 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5784,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7254 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z683,(R (R (R Z4795 u26 26) u76 76) u90 90),Z683,Z683⟩,⟨(R u65 Z1703 65),Z6506,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,Z7494,Z2495,Z2495⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5251 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z7029 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7714,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4042 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5404 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z7153,Z2187,Z2187⟩,Z2911⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4494 u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6130 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),(R Z7288 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z720 7),(R Z4925 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1756 102),Z6626,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2547 121),Z7539,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5320 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),Z7063,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2807 126),(R Z7753 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4166 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1189,(R Z5449 u100 100),Z1189,Z1189⟩,⟨(R u107 Z2234 107),Z7180,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u121 Z2951 121)⟩,⟨⟨Z547,Z4679,Z547,Z547⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z6254 u28 28),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u107 Z2428 107),Z7412,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3337⟩,⟨⟨Z774,(R Z5063 u84 84),Z774,Z774⟩,⟨(R u4 Z1822 4),Z6884,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,(R Z7591 u28 28),Z2607,Z2607⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3863,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u93 Z1060 93),(R (R Z5351 u26 26) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z2072 102),(R Z7085 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2848,(R Z7801 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4274 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R Z5683 u100 100),Z1228,Z1228⟩,⟨Z2260,(R Z7217 u28 28),Z2260,Z2260⟩,(R u57 Z3022 57)⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 Z1637 95),Z6402,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2459,(R Z7450 u28 28),Z2459,Z2459⟩,Z3384⟩,⟨⟨Z808,(R (R (R Z5087 u26 26) u84 84) u90 90),Z808,Z808⟩,⟨(R u102 Z1900 102),Z6903,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2646,Z7623,Z2646,Z2646⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z868,(R (R Z5203 u26 26) u90 90),Z868,Z868⟩,⟨(R u102 Z1968 102),(R Z6994 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2714 u84 84),(R Z7691 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1115,(R (R Z5392 u26 26) u90 90),Z1115,Z1115⟩,⟨(R Z2160 u58 58),(R Z7130 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2875,(R Z7830 u52 52),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1372 95),Z5844,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2332,Z7267,Z2332,Z2332⟩,Z3107⟩,⟨⟨Z693,(R Z4835 u76 76),Z693,Z693⟩,⟨Z1714,(R Z6526 u52 52),Z1714,Z1714⟩,⟨(R Z2504 u128 128),Z7505,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z5274,Z924,Z924⟩,⟨(R u7 Z1995 7),Z7040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,(R Z7725 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4059 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5408 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2219 107),Z7157,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z2920⟩,⟨⟨Z493,(R Z4510 u100 100),Z493,Z493⟩,⟨(R u95 (R u93 Z1484 93) 95),Z6154,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7313,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,(R u95 Z3257 95)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4942 u26 26) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,⟨Z2556,Z7548,Z2556,Z2556⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z973 4),(R (R Z5324 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2047,Z7069,Z2047,Z2047⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7759 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4178 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5486,Z1197,Z1197⟩,⟨(R u107 Z2238 107),Z7194,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u121 Z2956 121)⟩,⟨⟨Z553,Z4698,Z553,Z553⟩,⟨(R u95 Z1589 95),(R Z6310 u28 28),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u107 Z2432 107),Z7418,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3352⟩,⟨⟨Z783,(R Z5072 u84 84),Z783,Z783⟩,⟨Z1829,Z6888,Z1829,Z1829⟩,⟨Z2613,(R (R Z7595 u28 28) u52 52),Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3875,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1076,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z7092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2852,Z7809,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4284 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,(R Z5689 u100 100),Z1232,Z1232⟩,⟨(R Z2266 u43 43),Z7223,(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R u121 Z3045 121)⟩,⟨⟨Z652,(R Z4780 u76 76),Z652,Z652⟩,⟨(R (R Z1658 u94 94) u128 128),Z6422,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7463,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3390⟩,⟨⟨(R u1 Z814 1),(R Z5126 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,Z6909,Z1914,Z1914⟩,⟨Z2651,(R Z7630 u52 52),Z2651,Z2651⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3757,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z887,(R (R Z5207 u26 26) u90 90),Z887,Z887⟩,⟨(R u102 Z1973 102),Z7011,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z7695 u28 28) u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4010 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1124 u94 94),(R (R Z5396 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,Z7145,Z2166,Z2166⟩,⟨Z2888,Z7847,Z2888,Z2888⟩⟩,⟨⟨Z440,Z4367,Z440,Z440⟩,⟨(R u95 Z1379 95),Z5852,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2342 u125 125),Z7272,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3120 u128 128)⟩,⟨⟨(R Z702 u94 94),(R (R Z4845 u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1734 u38 38),(R Z6554 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2509 57),Z7515,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨Z935,Z5291,Z935,Z935⟩,⟨(R u71 Z2010 71),Z7046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),(R Z7744 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5412 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u107 Z2223 107),Z7164,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R Z2928 u128 128)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4579,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6190,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2403,Z7370,Z2403,Z2403⟩,Z3319⟩,⟨⟨(R u71 Z746 71),(R (R Z4947 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6658,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7568 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3837,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1044 u29 29),(R (R Z5342 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2054 u38 38),Z7075,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2826,(R (R Z7764 u28 28) u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4191 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,Z5639,Z1206,Z1206⟩,⟨Z2242,(R Z7200 u52 52),Z2242,Z2242⟩,(R u121 Z2963 121)⟩,⟨⟨(R u4 Z561 4),Z4722,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z6350,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2437,Z7436,Z2437,Z2437⟩,Z3359⟩,⟨⟨Z794,(R (R (R Z5078 u26 26) u84 84) u90 90),Z794,Z794⟩,⟨(R Z1839 u52 52),Z6893,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2634 u52 52),Z7608,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2115 121),Z7100,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2856,Z7814,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4298 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R Z5703 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2280,Z7240,Z2280,Z2280⟩,(R u121 Z3055 121)⟩,⟨⟨Z657,(R (R (R Z4784 u26 26) u76 76) u90 90),Z657,Z657⟩,⟨(R u1 Z1672 1),Z6450,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z7467,Z2481,Z2481⟩,Z3422⟩,⟨⟨(R u1 Z827 1),(R Z5156 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1953 102),Z6928,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2659,Z7639,Z2659,Z2659⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5239,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,Z7017,Z1977,Z1977⟩,⟨Z2738,Z7708,Z2738,Z2738⟩⟩,⟨⟨(R u102 Z293 102),(R Z4026 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1129,(R (R Z5400 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2177,Z7149,Z2177,Z2177⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z473,(R Z4474 u100 100),Z473,Z473⟩,⟨Z1391,Z6086,Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R Z7276 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z707 7),(R Z4882 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1743 102),Z6602,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2538 121),(R Z7523 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z943 u3 3),(R (R Z5314 u26 26) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2018 71),(R Z7051 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),(R Z7749 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4142 u84 84) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5416 u26 26) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u107 Z2228 107),(R Z7168 u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u107 Z532 107),Z4639,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),Z6214,(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨Z2417,Z7398,Z2417,Z2417⟩,Z3325⟩,⟨⟨Z758,(R (R Z4951 u26 26) u90 90),Z758,Z758⟩,⟨(R u107 Z1808 107),(R Z6694 u52 52),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2596,Z7584,Z2596,Z2596⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1053,(R (R Z5347 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u102 Z2059 102),(R Z7080 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2836,Z7797,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4263 u26 26) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1217,(R Z5665 u100 100),Z1217,Z1217⟩,⟨Z2256,Z7207,Z2256,Z2256⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z621,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z621,Z621⟩,⟨(R u95 Z1604 95),Z6382,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2441,(R Z7445 u28 28),Z2441,Z2441⟩,Z3376⟩,⟨⟨Z804,(R (R (R Z5083 u26 26) u84 84) u90 90),Z804,Z804⟩,⟨(R Z1894 u38 38),Z6897,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2642,Z7613,Z2642,Z2642⟩,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3899,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1090 30),(R (R Z5376 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7104,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2863,(R Z7821 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4304 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),Z5770,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z7249 u28 28),Z2310,Z2310⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),Z6478,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z7472 u52 52),Z2487,Z2487⟩,Z3428⟩,⟨⟨(R u65 Z847 65),(R Z5191 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1957 102),Z6955,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2663,(R (R Z7650 u28 28) u52 52),Z2663,Z2663⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5200 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1963 102),Z6984,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2697,(R Z7683 u52 52),Z2697,Z2697⟩⟩,⟨⟨Z268,(R (R Z3978 u76 76) u84 84),Z268,Z268⟩,⟨Z1109,(R (R Z5381 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2151,Z7123,Z2151,Z2151⟩,⟨Z2872,Z7827,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4311 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5788,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2323,(R (R Z7255 u28 28) u52 52),Z2323,Z2323⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z685,(R (R (R Z4796 u26 26) u76 76) u90 90),Z685,Z685⟩,⟨(R u65 Z1704 65),Z6510,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,Z7496,Z2498,Z2498⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5254 u100 100),Z917,Z917⟩,⟨(R u7 Z1990 7),Z7030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2745 u61 61),Z7715,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4046 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5405 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z7154,Z2188,Z2188⟩,Z2914⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4500 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6138,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z7290 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),(R (R Z4937 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1757 102),Z6630,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2548 121),Z7541,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z5321 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2030,Z7064,Z2030,Z2030⟩,⟨(R u126 Z2809 126),(R Z7754 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,(R Z5450 u100 100),Z1191,Z1191⟩,⟨(R u107 Z2235 107),Z7181,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u4 Z548 4),Z4682,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u95 Z1584 95),Z6266,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2429,(R Z7413 u28 28),Z2429,Z2429⟩,Z3339⟩,⟨⟨Z777,(R Z5067 u84 84),Z777,Z777⟩,⟨Z1823,Z6885,Z1823,Z1823⟩,⟨Z2608,(R Z7592 u28 28),Z2608,Z2608⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3864,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u93 Z1064 93),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,Z7088,Z2076,Z2076⟩,⟨Z2849,Z7802,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4275 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5684 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,Z7219,Z2261,Z2261⟩,(R u57 Z3029 57)⟩,⟨⟨(R u93 Z641 93),(R Z4771 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 Z1638 95),Z6406,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2461,(R (R Z7451 u28 28) u52 52),Z2461,Z2461⟩,Z3385⟩,⟨⟨(R Z809 u76 76),(R Z5117 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1902 102),Z6905,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2647,(R Z7625 u52 52),Z2647,Z2647⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R Z5204 u26 26) u90 90),Z877,Z877⟩,⟨(R u102 Z1969 102),(R Z6996 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7692 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3990 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1118,(R (R Z5393 u26 26) u90 90),Z1118,Z1118⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7132 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2876,(R Z7838 u52 52),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z430 65),Z4347,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1373 95),Z5846,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2334,Z7268,Z2334,Z2334⟩,Z3117⟩,⟨⟨Z696,(R (R Z4839 u76 76) u100 100),Z696,Z696⟩,⟨Z1720,(R Z6538 u28 28),Z1720,Z1720⟩,⟨(R Z2505 u128 128),Z7508,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z5275,Z926,Z926⟩,⟨(R u7 Z1996 7),Z7042,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,(R Z7730 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4060 u26 26) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5409 u26 26) u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2220 107),Z7158,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z2923⟩,⟨⟨Z496,(R Z4511 u100 100),Z496,Z496⟩,⟨(R u95 (R u93 Z1485 93) 95),(R Z6162 u52 52),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u126 Z2393 126),(R Z7322 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),(R (R Z4944 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,(R Z6646 u52 52),Z1771,Z1771⟩,⟨Z2560,(R Z7550 u52 52),Z2560,Z2560⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z976 4),(R (R Z5325 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2048,Z7071,Z2048,Z2048⟩,⟨(R u126 Z2816 126),(R Z7760 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R Z4182 u84 84),Z334,Z334⟩,⟨Z1200,Z5498,Z1200,Z1200⟩,⟨(R u107 Z2239 107),Z7195,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u4 Z555 4),Z4702,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z6322,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u107 Z2433 107),Z7419,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3353⟩,⟨⟨Z784,(R (R (R Z5073 u26 26) u84 84) u90 90),Z784,Z784⟩,⟨(R u4 Z1831 4),Z6889,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2629,(R Z7596 u28 28),Z2629,Z2629⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3880,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1077,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z7096,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2853,(R Z7810 u52 52),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4291 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),(R Z5692 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2269 107),Z7224,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u121 Z3046 121)⟩,⟨⟨Z653,(R Z4781 u76 76),Z653,Z653⟩,⟨Z1659,Z6434,Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z7464,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3413⟩,⟨⟨(R u1 Z817 1),(R (R Z5130 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z6910,Z1923,Z1923⟩,⟨Z2655,(R Z7632 u52 52),Z2655,Z2655⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R Z5210 u100 100),Z897,Z897⟩,⟨(R u102 Z1974 102),Z7012,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2719,(R Z7696 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4018 u76 76),Z290,Z290⟩,⟨(R Z1126 u94 94),(R (R Z5397 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z7146,Z2171,Z2171⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7849 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z453,(R Z4422 u100 100),Z453,Z453⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨(R Z2344 u125 125),Z7273,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z703 u94 94),(R (R Z4848 u76 76) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1735 u38 38),(R Z6558 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2512 57),Z7517,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u3 3),Z5298,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2012 71),Z7048,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2767 u125 125),(R (R Z7746 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5413 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2224 107),(R Z7165 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R Z2929 u128 128)⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4582,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6194 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2404,Z7372,Z2404,Z2404⟩,Z3321⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4948 u26 26) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z6666 u52 52),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7578 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5344 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2055,Z7077,Z2055,Z2055⟩,⟨Z2827,(R Z7765 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,Z5640,Z1207,Z1207⟩,⟨Z2253,Z7203,Z2253,Z2253⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u4 Z564 4),Z4727,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z6358,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R u107 Z2438 107),Z7437,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3372⟩,⟨⟨Z798,(R (R (R Z5080 u26 26) u84 84) u90 90),Z798,Z798⟩,⟨Z1871,Z6894,Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z7609,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z7101,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,(R Z7815 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4299 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5704 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7241,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1689 65),Z6466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,Z7468,Z2482,Z2482⟩,Z3424⟩,⟨⟨(R u65 Z840 65),(R Z5171 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1954 102),Z6939,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2660,(R Z7644 u28 28),Z2660,Z2660⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5246,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),Z7018,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7709,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4030 u76 76),Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z7150 u52 52),Z2183,Z2183⟩,Z2905⟩,⟨⟨Z484,(R Z4486 u100 100),Z484,Z484⟩,⟨Z1427,(R Z6094 u52 52),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z7278,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3211⟩,⟨⟨(R u7 Z710 7),(R Z4899 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),Z6610,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2541 121),(R Z7524 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R (R Z5315 u26 26) u90 90) u100 100),Z958,Z958⟩,⟨(R u71 Z2019 71),Z7055,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2800 126),(R Z7750 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4144 u84 84) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5417 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u107 Z2230 107),Z7169,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u107 Z535 107),Z4654,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z6218,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R Z2423 u43 43),Z7400,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3326⟩,⟨⟨Z761,(R Z4979 u100 100),Z761,Z761⟩,⟨(R Z1814 u100 100),Z6698,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2598,(R Z7586 u52 52),Z2598,Z2598⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3860,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u93 Z1054 93),(R (R Z5348 u26 26) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2064,Z7081,Z2064,Z2064⟩,⟨Z2838,Z7798,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4264 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5668 u100 100),Z1222,Z1222⟩,⟨Z2257,Z7208,Z2257,Z2257⟩,Z3018⟩,⟨⟨(R Z625 u29 29),(R (R Z4755 u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z6386,Z1606,Z1606⟩,⟨(R u107 Z2444 107),(R Z7446 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3378⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,Z6898,Z1897,Z1897⟩,⟨Z2643,Z7614,Z2643,Z2643⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1099 u54 54),(R (R Z5377 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7110,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2864,Z7823,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4306 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5773,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7250 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3071⟩,⟨⟨Z679,(R (R (R Z4792 u26 26) u76 76) u90 90),Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z6486 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z7479,Z2489,Z2489⟩,Z3430⟩,⟨⟨(R u65 Z849 65),(R (R Z5193 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1959 102),(R Z6961 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2664,Z7660,Z2664,Z2664⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37795 ok37795)
