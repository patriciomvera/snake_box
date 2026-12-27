import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s37282 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 8781397859094644441110) (lf 90117)) (node (lf 15235080355) (lf 11544002666) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898083468) (lf 1080976068271767606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1630363545428901930) (lf 1103486372243030036) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 221195) (lf 117656804573224) (lf 891813892295540772) (lf 221195)) (node (lf 1062944631225090188) (lf 126454307045478) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 1035951072080609376) (lf 1728659) (lf 1728659)) (node (lf 1108019663920054450) (lf 1103490772168654896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879587985) (lf 12483354730) (lf 8781560015069509140550) (lf 11879587985)) (node (lf 104466155454634) (lf 1008922871206674472) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 963882478899740748) (lf 15101272279) (lf 15101272279)) (node (lf 3293455) (lf 7674584199774221926408) (lf 3293455) (lf 3293455))) (node (node (lf 10671579283) (lf 1035951068658057312) (lf 10671579283) (lf 10671579283)) (node (lf 12027664488512300269574) (lf 12886311038) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123709890896033) (lf 8855464099248444571744) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260747) (lf 828744804740546580) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138823) (lf 10469310475) (lf 7969876227838769135638) (lf 1138823)) (node (lf 125355869642884) (lf 12886425756) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1035951066443415606) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897071) (lf 1103503964563554326) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293049477) (lf 136347495235595) (lf 891813892429758502) (lf 95118293049477)) (node (lf 16040468655) (lf 123156845821992) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 963882483328925772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 1103500668712976446) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 126456722931723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 1080987063388209192) (lf 106115691389105) (lf 106115691389105)) (node (lf 14161633435) (lf 1117004866230616140) (lf 14161633435) (lf 14161633435)) (node (lf 3162407) (lf 999900281473581064) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 14564335815) (lf 1035945573582946390) (lf 14564335815) (lf 14564335815)) (node (lf 15504023779) (lf 1080989262411546724) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 7969732111551181389844) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 125354795368459) (lf 6494001599448057430048) (lf 1409392645)) (node (lf 126455515504774) (lf 131954281513072) (lf 126455515504774) (lf 126455515504774)) (node (lf 12396716473473078771728) (lf 8456585270) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407076245678) (lf 1103478676735262756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 126455380754443) (lf 936849889374634032) (lf 1187975)) (node (lf 132503030849709) (lf 131948911968296) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 1117010368217940054) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563640414) (lf 1103512764549021776) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5838659603) (lf 1117004866834595916) (lf 5838659603) (lf 5838659603)) (node (lf 14161584323) (lf 131949851967528) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 8855464092651374805076) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7010429357724455305228) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 136347495776267) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 1080990365949755494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 56631493189671) (lf 1103466580228128776) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 936849887495585812) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 11543052299) (lf 7674728328156437577760) (lf 1105927)) (node (lf 102816082649251) (lf 1035945572509204566) (lf 102816082649251) (lf 102816082649251)) (node (lf 132506252353681) (lf 1035940076964331596) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 1103492970520854566) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 126452897726518) (lf 972886383511928902) (lf 2214731789)) (node (lf 303125) (lf 123158187999272) (lf 303125) (lf 303125)) (node (lf 9076798002144061472918) (lf 136352327729258) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 6051207670890045292552) (lf 3383707) (lf 3383707))) (node (node (lf 5972959253) (lf 1008923973335646294) (lf 5972959253) (lf 5972959253)) (node (lf 14295802051) (lf 116560716202068) (lf 14295802051) (lf 14295802051)) (node (lf 14967038111) (lf 1008923972731666518) (lf 14967038111) (lf 14967038111)) (node (lf 3244351) (lf 7969732107153134878732) (lf 3244351) (lf 3244351))) (node (node (lf 864779649745649808) (lf 123155772080168) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912724082829) (lf 112163071557686) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941351) (lf 1103464381473275916) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 6051252714582900473878) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 7305703369191469744150) (lf 155659)) (node (lf 1351717) (lf 12483526710) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1026937269984591926) (lf 6376005711) (lf 6376005711)) (node (lf 16175177933) (lf 1103500665894404116) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269899) (lf 123151745089547) (lf 1071957877390688292) (lf 1269899)) (node (lf 3288719399) (lf 131951865233514) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 123157785591904) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1103503966308384816) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 136351925075979) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 1080980466318344232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930389) (lf 8486529206778466173004) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 7969741112153366380552) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 1080987064931844192) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 1117004869317623884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714698912) (lf 8855473106447699329120) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457357) (lf 6125039689778361270292) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 12483526795) (lf 8781623039076013375510) (lf 1204363)) (node (lf 56628003282983) (lf 126456320720998) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040714439) (lf 123153758814262) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833871) (lf 1103492969715548186) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 11543830582) (lf 999900283486847014) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 131952938975272) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587159) (lf 1008922877649223764) (lf 48934106587159) (lf 48934106587159)) (node (lf 25233924214) (lf 1103500669115629636) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425491) (lf 131954281152523) (lf 5704425491) (lf 5704425491)) (node (lf 869299194036617376) (lf 125351439925288) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 120960373571738) (lf 963886875604074580) (lf 120960373571738) (lf 120960373571738)) (node (lf 3309863) (lf 8191246156226359771144) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 126452897759334) (lf 6375612447) (lf 6375612447)) (node (lf 1630345) (lf 117659287928918) (lf 1630345) (lf 1630345)) (node (lf 1035953273856082082) (lf 1080989263351119972) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277151) (lf 828753600833699860) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 10470088810) (lf 828759099197227040) (lf 4630814725)) (node (lf 26940786663433) (lf 1035940074951065676) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206735) (lf 116561118969940) (lf 15101206735) (lf 15101206735)) (node (lf 202317723713584) (lf 1103490771363348516) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302667) (lf 136350985551883) (lf 7969849220534656024624) (lf 1302667)) (node (lf 132503030833297) (lf 116560715481128) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 123158188081248) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 1008922873824018516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 112161729380406) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701855) (lf 8855473099850629562452) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326257) (lf 7674512144379207122956) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 8456585227) (lf 14966841503) (lf 14966841503)) (node (lf 13893198019) (lf 136350985551978) (lf 13893198019) (lf 13893198019)) (node (lf 13208400238163494748198) (lf 1103475376321282056) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 7969849205141493235732) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 12482576391) (lf 828753601907441700) (lf 581639)) (node (lf 97318390292621) (lf 117658214187094) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 1026937275756085332) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 1103512761730449446) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 136347495350283) (lf 972888582535184458) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 131954281152552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 7896161338824648720460) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 7305586267904576503816) (lf 3293449) (lf 3293449))) (node (node (lf 1261056275651919880) (lf 1035945568885194763) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14295867589) (lf 12483657834) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018337) (lf 9150611998930776129622) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 7674638245168773726220) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453079184) (lf 131951865233448) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130305886871693) (lf 125357211287606) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892581) (lf 1103478675124649996) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 882806692101259286) (lf 548883)) (node (lf 6778298373) (lf 117658213859382) (lf 6778298373) (lf 6778298373)) (node (lf 7449731147) (lf 116556688949302) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 1103473178237517846) (lf 15906480301) (lf 15906480301))) (node (node (lf 1206973497100812292) (lf 125353654517800) (lf 8191327236412815376420) (lf 1206973497100812292)) (node (lf 4228243499) (lf 131951865348208) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1117018064396681316) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 134703463465030) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 116561118134283) (lf 10134659219) (lf 10134659219)) (node (lf 1432179319744348190) (lf 1026938369496236072) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14967087307) (lf 1026932873683042380) (lf 14967087307) (lf 14967087307)) (node (lf 3162395) (lf 828759097586614280) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 123154363039840) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101703) (lf 1026937274816561236) (lf 14430101703) (lf 14430101703)) (node (lf 6913040483) (lf 1117015860944126048) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 8191075026037589147668) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 116558702633044) (lf 7453250302382673575962) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 12483526782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 1117018059967332406) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 134702523744288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 112161729380363) (lf 7969885243834116915238) (lf 253969)) (node (lf 1450033) (lf 12885344296) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1080980471687282772) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130745) (lf 1103500669249847366) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 12885934091) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115221553312) (lf 126450951569448) (lf 106115221553312) (lf 106115221553312)) (node (lf 1810637) (lf 8412724220483030745172) (lf 1810637) (lf 1810637)) (node (lf 3522857) (lf 5534689831825006821388) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 4228112407) (lf 4228112407)) (node (lf 1613961) (lf 1117015864433901664) (lf 1613961) (lf 1613961)) (node (lf 1603336999258325028) (lf 1117019159881777254) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408225) (lf 7674593213570546450452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 136349911810055) (lf 7969786161343779700768) (lf 13221568645)) (node (lf 1333091880732491784) (lf 963886878959517780) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16174948557) (lf 126456723619942) (lf 16174948557) (lf 16174948557)) (node (lf 16175194289) (lf 1103503965503078436) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 12483354678) (lf 891817192172601406) (lf 1433735)) (node (lf 1080961229026328720) (lf 126456320278568) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 1080989267780304996) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 5903624711100845686792) (lf 3252619) (lf 3252619))) (node (node (lf 117658348609670) (lf 1035944469373550603) (lf 117658348609670) (lf 117658348609670)) (node (lf 55530505150531) (lf 125355869110326) (lf 55530505150531) (lf 55530505150531)) (node (lf 105785658228184424395685918) (lf 1117009263874359380) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473717) (lf 6124994649384040972300) (lf 3473717) (lf 3473717))) (node (node (lf 1297089471455674384) (lf 136347898544139) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921869) (lf 136350985601144) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577847527) (lf 1103489669972656136) (lf 16577847527) (lf 16577847527)) (node (lf 3391851) (lf 7969885233938512265236) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 112155286634503) (lf 7010528450110397169700) (lf 1630343)) (node (lf 130303739125901) (lf 1080987066341130336) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 1117009268303659092) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 1103490771766001706) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 112162669420620) (lf 999913478834339920) (lf 5436219409)) (node (lf 16644571321) (lf 1008918473160097832) (lf 16644571321) (lf 16644571321)) (node (lf 8120901719) (lf 954875278302806092) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 6125039683181291503624) (lf 3244301) (lf 3244301))) (node (node (lf 1270031589404983306) (lf 1080981565829988363) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14295801989) (lf 116561118855252) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401457315872) (lf 9150621006130030886998) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 936849886958714892) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 12483657884) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323533) (lf 136352327729206) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712081637) (lf 1103490769752735756) (lf 16712081637) (lf 16712081637)) (node (lf 3424627) (lf 7969732112650693017622) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 9060139019) (lf 999900282413105174) (lf 1138821)) (node (lf 94569074278532) (lf 10469851190) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 1080981565829988406) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574827) (lf 1103489670912180246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95117487743109) (lf 9329000488) (lf 7305703377987562766374) (lf 95117487743109)) (node (lf 7449600047) (lf 12886310952) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 12483281002) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 134705074077790) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 125357211574372) (lf 10403111059) (lf 10403111059)) (node (lf 105565935583406) (lf 117656200593448) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832722075) (lf 1080976068272013388) (lf 14832722075) (lf 14832722075)) (node (lf 3293467) (lf 882806691161735176) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084564) (lf 125351439925259) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14027382981) (lf 1117009267364134996) (lf 14027382981) (lf 14027382981)) (node (lf 7181492323) (lf 1035953265735155812) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 7010501419716539875348) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 117658213859339) (lf 6125057710773940551712) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 123158188490848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418129) (lf 1117019159478976566) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957436235950) (lf 1103500666699710496) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647199) (lf 123156845821963) (lf 8781623047872106397734) (lf 647199)) (node (lf 11216124826914795094032) (lf 123151745204264) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511405016791359471638) (lf 1026938375670366294) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007261) (lf 1103500669518282826) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 1035940071326973963) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 131948912394280) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 9150593983432754987092) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 6124985642184786214924) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 126452293746699) (lf 10805829783) (lf 10805829783)) (node (lf 1777801) (lf 1080989266438127716) (lf 1777801) (lf 1777801)) (node (lf 15369543845) (lf 1117024657439916144) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 828759098391920660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 10470088830) (lf 936849888300892192) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 1080980469271363668) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132505178579089) (lf 12886425726) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 134702523793446) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695919) (lf 117656804573238) (lf 909834889216999492) (lf 1695919)) (node (lf 450611) (lf 12483280936) (lf 450611) (lf 450611)) (node (lf 9076798002144061571270) (lf 1080990367291932774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 828743704423596040) (lf 3449251) (lf 3449251))) (node (node (lf 2214780937) (lf 1117009264881107028) (lf 2214780937) (lf 2214780937)) (node (lf 55531042021381) (lf 136350985551926) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321375) (lf 1117009264277127252) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 7453178237092054122508) (lf 3408183) (lf 3408183))) (node (node (lf 106113677893777) (lf 12886179880) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495239061920104460) (lf 123157785346102) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781927) (lf 1103500665089097736) (lf 16577781927) (lf 16577781927)) (node (lf 3244399) (lf 8191291198819703324692) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740061023700435124228) (lf 116553870016519) (lf 7305703376888051138596) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 125354795417700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 1080981570796257366) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 1103512761998884906) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 125356808921188) (lf 1071978769453793374) (lf 14026940557)) (node (lf 105015911276715) (lf 1080976068271767592) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 8412679180088710447180) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 117656804900950) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 126456723505254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 1080981566769725526) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 5903633724897170210836) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 117659288174678) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 1008918473160097846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355549855972) (lf 1103472078591655956) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408249) (lf 7305658333195195957270) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 7969759134248457289750) (lf 155653)) (node (lf 12013887651) (lf 131952939335792) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 112158642372662) (lf 1695823) (lf 1695823)) (node (lf 1630361895557480490) (lf 1103489670777962516) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 352267) (lf 117653515862027) (lf 936849888569327652) (lf 352267)) (node (lf 1062946280693858444) (lf 1080990364876013670) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 123157785428064) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1103492971191943216) (lf 2040053) (lf 2040053))) (node (node (lf 14027071633) (lf 12483117067) (lf 7969930297422576746566) (lf 14027071633)) (node (lf 104466155454618) (lf 1026937269984591912) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930391) (lf 8486511192379956658252) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326223) (lf 7969732104954111623176) (lf 3326223) (lf 3326223))) (node (node (lf 12550660251) (lf 1035951066443415563) (lf 12550660251) (lf 12550660251)) (node (lf 12027736546106338197510) (lf 954875282731991116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709622460577) (lf 9150612004428334268512) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 7969669061156398088212) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204359) (lf 11544002571) (lf 7969930271034297679894) (lf 1204359)) (node (lf 30239321546787) (lf 116560716070996) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972619) (lf 123152416636982) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574799) (lf 1103475377529241626) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479093893) (lf 8456044551) (lf 909828290939273254) (lf 112710479093893)) (node (lf 11745452199) (lf 125355869110312) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 1026932878112227404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 1103490773510832196) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 12886007914) (lf 1220629) (lf 1220629)) (node (lf 106115691389089) (lf 1117015860944044072) (lf 106115691389089) (lf 106115691389089)) (node (lf 122060556353738) (lf 8265105231896812109908) (lf 122060556353738) (lf 122060556353738)) (node (lf 3211559) (lf 1071957875511640072) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 125352782102535) (lf 2214846491) (lf 2214846491)) (node (lf 1712327) (lf 117659287765078) (lf 1712327) (lf 1712327)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (node (lf 3408215) (lf 8191093040436098662420) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 126454307283046) (lf 828753601639006240) (lf 2483134469)) (node (lf 1035923583015338118) (lf 136352328024184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448525) (lf 1117024657037197366) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 134702523777060) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 11543592971) (lf 972878686393663536) (lf 1302673)) (node (lf 132504104607919) (lf 8456159272) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653084887) (lf 117660630106198) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884563640382) (lf 1103503968992739416) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3691241495) (lf 1117004865827602443) (lf 3691241495) (lf 3691241495)) (node (lf 15235326147) (lf 136347898544168) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701911) (lf 9150611997831264501844) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 7231790286609372577804) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 136348770959466) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 1117019162968784998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61029808136231) (lf 1103469878763061256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 972878684514615316) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 3624206343) (lf 7969876233336327274528) (lf 73735)) (node (lf 783720904639398026) (lf 117658214023254) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8855446076609906966672) (lf 112162669150284) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 1103496269055787046) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 9060565046) (lf 999907981276201030) (lf 3288473613)) (node (lf 169328146415636) (lf 125357211287592) (lf 169328146415636) (lf 169328146415636)) (node (lf 9076798001593970114710) (lf 1117024661869101168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 6124994647185017716744) (lf 3178761) (lf 3178761))) (node (node (lf 5972860937) (lf 1008923973604081750) (lf 5972860937) (lf 5972860937)) (node (lf 15369543875) (lf 123157785968736) (lf 15369543875) (lf 15369543875)) (node (lf 1008928926440472734) (lf 8486529212276024311894) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309887) (lf 828753600296828940) (lf 3309887) (lf 3309887))) (node (node (lf 1008894837821505680) (lf 125354795368488) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 130305886871749) (lf 116561118134326) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143297191) (lf 1103466580496564236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 6125039690877872898070) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 7674638250666331865110) (lf 286731)) (node (lf 55528088969251) (lf 12886179894) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 1035944469373550646) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 1103503964429336596) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 123154631229480) (lf 7969849213937586257956) (lf 1400971)) (node (lf 4228259887) (lf 136349911810154) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1035953271103864932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523817079) (lf 1103512762401538096) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 12483354750) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1117009263874179112) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 1026932872340865100) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 8191102041038283653128) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397517) (lf 1117015861950873696) (lf 88521223397517) (lf 88521223397517)) (node (lf 13893165251) (lf 112161729790028) (lf 13893165251) (lf 13893165251)) (node (lf 1013431976446263456) (lf 9150621011627589025888) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490125) (lf 828750302298767380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 12886179975) (lf 828750302701420570) (lf 1335435)) (node (lf 56628540153895) (lf 12483526762) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040845519) (lf 1035953265466703926) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 1103472079396962336) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7526974222789667537028) (lf 12483657867) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 136350985551912) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 1026937276158738516) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 1103503967650562116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 172037) (lf 136352327852152) (lf 172037) (lf 172037)) (node (lf 106115624272048) (lf 1080989262411497512) (lf 106115624272048) (lf 106115624272048)) (node (lf 122059885199514) (lf 8855401042256591503444) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326247) (lf 7969930263337716285448) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 126450951569419) (lf 2080595991) (lf 2080595991)) (node (lf 1712325) (lf 1026943871886327904) (lf 1712325) (lf 1712325)) (node (lf 1876069) (lf 1117018060370149476) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7010510426915794632724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 10469851147) (lf 7231916398394055458848) (lf 9463472261)) (node (lf 26940786647049) (lf 112160655884364) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948559) (lf 117660630597718) (lf 16174948559) (lf 16174948559)) (node (lf 202317723467824) (lf 1103492970386636836) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433739) (lf 136350985707640) (lf 7969930285327948841008) (lf 1433739)) (node (lf 132504104607889) (lf 117660227125288) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415255) (lf 1080987068757049440) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 7674476113383164837896) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 1008922871206674443) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235375299) (lf 116559775957046) (lf 15235375299) (lf 15235375299)) (node (lf 69825364418639) (lf 9150621005030519259220) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 7969660049559096819724) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1117024658043895920) (lf 1318945) (lf 1318945)) (node (lf 927853687049044106) (lf 11543756906) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911075) (lf 1103478674856214536) (lf 16040911075) (lf 16040911075)) (node (lf 3424615) (lf 7453367392674450538516) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122439) (lf 12885229575) (lf 7305658340891777351716) (lf 1122439)) (node (lf 130304007577771) (lf 1026943870812586080) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 1035944475010842708) (lf 5704933395) (lf 5704933395)) (node (lf 1666396739890462770) (lf 1103478677137915946) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 9060728886) (lf 999910180299456586) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 12885934120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401685) (lf 8265096220299510841420) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 7969669054559328321544) (lf 3326217) (lf 3326217))) (node (node (lf 1261056276323024904) (lf 117656804737110) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 15369609413) (lf 131953878990960) (lf 15369609413) (lf 15369609413)) (node (lf 53332689952801) (lf 1026938371241181270) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 855785093665898508) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453062800) (lf 136349911810088) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 130306155323589) (lf 126456722931766) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712081639) (lf 134702523580428) (lf 16712081639) (lf 16712081639)) (node (lf 3506545) (lf 6125057705276382412822) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 891813891356016662) (lf 548899)) (node (lf 10773348921001831055364) (lf 123155772080182) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6375989319) (lf 1008923970718318646) (lf 6375989319) (lf 6375989319)) (node (lf 1080994217999302828) (lf 1103478675795738646) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797105876965343236) (lf 126452897726504) (lf 8781623046772594769956) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 136349911859320) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 125356808847460) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800679) (lf 134703731900490) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 117660630179926) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405487) (lf 1035945568885194792) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967087259) (lf 1035940071595622476) (lf 14967087259) (lf 14967087259)) (node (lf 3195163) (lf 7305703361494888349704) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682645) (lf 123153758814219) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503843527) (lf 1035944474071318612) (lf 15503843527) (lf 15503843527)) (node (lf 7181475939) (lf 123153758896224) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 6125057704176870785044) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 116558702215179) (lf 7674611231267590848538) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 112163072213068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 125352782102582) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332299202606) (lf 1103489671583268896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385035) (lf 116559775957003) (lf 7969930279830390702118) (lf 385035)) (node (lf 62125695688745) (lf 112155286749224) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 1117009268706312276) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 1103503967784779846) (lf 16711884985) (lf 16711884985))) (node (node (lf 85771907383428) (lf 954875276826345479) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 1080990361923141672) (lf 1597507) (lf 1597507)) (node (lf 1810589) (lf 8486511196778003169364) (lf 1810589) (lf 1810589)) (node (lf 3162411) (lf 5682263784414951669772) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 1777873) (lf 123156846067808) (lf 1777873) (lf 1777873)) (node (lf 195719848296484) (lf 1117024657037197418) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440993) (lf 7969741118750436147220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 136349911933048) (lf 855785095008075808) (lf 10000375941)) (node (lf 1400875) (lf 1026937273742819412) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 12886425706) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 1103512761596231716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 12886007862) (lf 936853188446388286) (lf 1695879)) (node (lf 1080969475564880016) (lf 12483117096) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976533143) (lf 1117018064799334500) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 6051198663690790535176) (lf 3318163) (lf 3318163))) (node (node (lf 2214780949) (lf 116555346771975) (lf 2214780949) (lf 2214780949)) (node (lf 55531042021443) (lf 126455380754486) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913288357382309134366) (lf 116556689129556) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3506485) (lf 6493929530858903093260) (lf 3506485) (lf 3506485))) (node (node (lf 106113677910173) (lf 11544002600) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 12886425654) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1103490769484300296) (lf 16040911047) (lf 16040911047)) (node (lf 3441003) (lf 8191246162823429537812) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 112159246352424) (lf 7969759141945038684196) (lf 1122313)) (node (lf 97318390243469) (lf 1117015863360159840) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 116560715825236) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 1103492970789290026) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 116560715898964) (lf 1071971072872398928) (lf 9731940489)) (node (lf 2031801) (lf 1026932871938015272) (lf 2031801) (lf 2031801)) (node (lf 66526963769429) (lf 9150539935839179931724) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 6493974564656153624584) (lf 3260685) (lf 3260685))) (node (node (lf 1270031589404983306) (lf 1117010364392734806) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369543813) (lf 117660630483030) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457250336) (lf 1035945570495938646) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 972878683977744396) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 12886311068) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 12885934134) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974501) (lf 1103496267310956556) (lf 1974501) (lf 1974501)) (node (lf 3506547) (lf 6494001593950499291158) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 126452897726475) (lf 1071957876451164182) (lf 1204357)) (node (lf 125355869642914) (lf 131951865233462) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 1117010363385823286) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929871) (lf 1103492969447112726) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 131948911853575) (lf 7969786164642314584102) (lf 95118293082253)) (node (lf 11879702699) (lf 112161729380392) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 1117024661466447984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 134706147819630) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 125357211287563) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583390) (lf 1026943867054456872) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967005387) (lf 1117004865827848268) (lf 14967005387) (lf 14967005387)) (node (lf 3326235) (lf 891813890416492552) (lf 3326235) (lf 3326235))) (node (node (lf 990879889489084556) (lf 1080989262411497479) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14564253893) (lf 116559776301140) (lf 14564253893) (lf 14564253893)) (node (lf 6913024067) (lf 8855473108646722584676) (lf 6913024067) (lf 6913024067)) (node (lf 3473749) (lf 7231862348601457147924) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 123155772399712) (lf 6493992592248802672672) (lf 1409359877)) (node (lf 95668720124038) (lf 125357211746404) (lf 95668720124038) (lf 95668720124038)) (node (lf 62128917192721) (lf 126452293746742) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317645164718) (lf 1103503965234642976) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 123156846174304) (lf 7969786166841337839658) (lf 647215)) (node (lf 1369155862660497424) (lf 125351036895272) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215052822) (lf 1035945574925123670) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1941725) (lf 1103512764146368586) (lf 1941725) (lf 1941725))) (node (node (lf 954848892909928580) (lf 112157300195335) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644359235) (lf 136347495776296) (lf 6644359235) (lf 6644359235)) (node (lf 14832804045) (lf 1008922873220038740) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 6272559594774731063308) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 131950455947370) (lf 12819112095) (lf 12819112095)) (node (lf 972891882010476680) (lf 1117018063457157220) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 130307497435301) (lf 1103458883646619656) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 7969786154746709934100) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 10470014987) (lf 972878685319921696) (lf 13221666949)) (node (lf 96218878664867) (lf 1117009266290393172) (lf 96218878664867) (lf 96218878664867)) (node (lf 16175079633) (lf 954875283671515212) (lf 16175079633) (lf 16175079633)) (node (lf 16174948529) (lf 1103486373450989606) (lf 16174948529) (lf 16174948529))) (node (node (lf 7600842271574581133446) (lf 123154362794038) (lf 936856486981271620) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 112163071557672) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1117019164310962278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 7010429355525432049672) (lf 3482023) (lf 3482023))) (node (node (lf 5972959255) (lf 1117009265149542484) (lf 5972959255) (lf 5972959255)) (node (lf 11953868503918561476612) (lf 11543756854) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025162959) (lf 8412724221582542372950) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 8781343810401557757964) (lf 3424567) (lf 3424567))) (node (node (lf 123705863938193) (lf 112160655638568) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495237412451287052) (lf 125356808634422) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15503777959) (lf 1103503963624030216) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 8191327227616722354196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79174032212100) (lf 116557292929064) (lf 7969786163542802956324) (lf 79174032212100)) (node (lf 792728653582860428) (lf 1080989265364385892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1117010367815286870) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 134702523875376) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 125356808634379) (lf 8781587032269226901566) (lf 10805715081)) (node (lf 105015911276699) (lf 1117004865827602472) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 8486466156383682871372) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 828752500516749320) (lf 3211535) (lf 3211535))) (node (node (lf 10537361555) (lf 1026943867054456839) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 12886311018) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 1117010363788755030) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 6051207677487115059220) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 123156846313568) (lf 15235063971) (lf 15235063971)) (node (lf 8707800064226900869260) (lf 1026932871938015286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076604459) (lf 1103473178103300116) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 7674593214670058078230) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 828759098526138390) (lf 286725)) (node (lf 15235113123) (lf 136350985846904) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 963886874261880886) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164155175485482) (lf 1103490770289606676) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 614411) (lf 123151745089543) (lf 972878685588357156) (lf 614411)) (node (lf 1433647) (lf 1117019161895043174) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1080987068354396256) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 1103496269726875696) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 131953878687856) (lf 8781623065464292442182) (lf 14027202705)) (node (lf 104466155389082) (lf 1035944469373550632) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711885015) (lf 9150593979034708475980) (lf 16711885015) (lf 16711885015)) (node (lf 3211543) (lf 828753600028393480) (lf 3211543) (lf 3211543))) (node (node (lf 12550627475) (lf 123154362876000) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 1026932876770050124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1013431976714764496) (lf 1026943868799320160) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375437) (lf 8191029990041315360788) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335431) (lf 10470088758) (lf 8781587010278994346006) (lf 1335431)) (node (lf 56627600613411) (lf 123157785837664) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 1080987063388209206) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574767) (lf 134702523695130) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835717) (lf 9060728872) (lf 936849888703545382) (lf 112711552835717)) (node (lf 12819226795) (lf 126455380754472) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 112163071967308) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1103492972534120516) (lf 2039929) (lf 2039929))) (node (node (lf 172051) (lf 12885770251) (lf 172051) (lf 172051)) (node (lf 106115691323553) (lf 123153758814248) (lf 106115691323553) (lf 106115691323553)) (node (lf 122060556353690) (lf 8412679184486756958292) (lf 122060556353690) (lf 122060556353690)) (node (lf 3227943) (lf 7969849198544423469064) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 125352782102539) (lf 2214846487) (lf 2214846487)) (node (lf 1777863) (lf 1080981569856733270) (lf 1777863) (lf 1777863)) (node (lf 15504007363) (lf 125352782151780) (lf 15504007363) (lf 15504007363)) (node (lf 3162463) (lf 8781388850795878055956) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630618117) (lf 126454307012619) (lf 7674593220167616217120) (lf 4630618117)) (node (lf 26940786663461) (lf 12886179966) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 131949851967542) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 1103486373316771876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 131952938975243) (lf 999900284157935664) (lf 1433745)) (node (lf 106114751766673) (lf 12886425640) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881943) (lf 1026943873228505184) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563509310) (lf 1103512765085892696) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5838725143) (lf 963886877550231636) (lf 5838725143) (lf 5838725143)) (node (lf 13624729795) (lf 12483657782) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 1026937271729553492) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260721) (lf 7305577262904345001996) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 8456585223) (lf 12819095703) (lf 12819095703)) (node (lf 13893214411) (lf 126455380951142) (lf 13893214411) (lf 13893214411)) (node (lf 13208400242012121219142) (lf 1103472077786349576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 999900282278887444) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 9060139048) (lf 8191237162221244547104) (lf 188423)) (node (lf 837765199679471754) (lf 1080981568782991446) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 1117004870257147980) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1103500667102363686) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 131950455947318) (lf 1071965575314260038) (lf 5435957261)) (node (lf 34638307581975) (lf 126456722931752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 131954281267312) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 6493929528659879837704) (lf 3211529) (lf 3211529))) (node (node (lf 5972959241) (lf 1026938371845161046) (lf 5972959241) (lf 5972959241)) (node (lf 117111747289283) (lf 125356809224292) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 1026938369899003990) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7969741114352389636108) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079196) (lf 126454307012648) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713566560397) (lf 117660629778486) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 1103472078054785036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441009) (lf 828750302432985110) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 7969786155846221561878) (lf 548875)) (node (lf 6778298403) (lf 112160655638582) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 116555346772022) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 1103512760522489876) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 125351036780551) (lf 7969885242734605287460) (lf 1663115)) (node (lf 7449485359) (lf 10470015082) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 125356808683620) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147495) (lf 134702926594110) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 112163071557643) (lf 1812111379) (lf 1812111379)) (node (lf 69823216672815) (lf 116556688949288) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711950553) (lf 8855464088253328293964) (lf 16711950553) (lf 16711950553)) (node (lf 3424537) (lf 8781397851398063046664) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682651) (lf 1117015860944044043) (lf 121506840682651) (lf 121506840682651)) (node (lf 14430036163) (lf 963886880033259604) (lf 14430036163) (lf 14430036163)) (node (lf 1013430876934635680) (lf 1035951068054077536) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178833) (lf 7674566191972782178324) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 12886179851) (lf 7969732114849716273178) (lf 1597579)) (node (lf 56628540137507) (lf 131953878859888) (lf 56628540137507) (lf 56628540137507)) (node (lf 8781650092566125297862) (lf 125351439925302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1103473178908606496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046280383705464964) (lf 12886310919) (lf 7969849215037097885734) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 11543756840) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1035944475413495892) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924184) (lf 1103512763743715396) (lf 25233924184) (lf 25233924184))) (node (node (lf 696341) (lf 136352327729163) (lf 696341) (lf 696341)) (node (lf 106115624272032) (lf 1117018059967332392) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843421) (lf 9150548947436481200212) (lf 1843421) (lf 1843421)) (node (lf 3408169) (lf 8191327221019652587528) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 1080990363466727526) (lf 4228112411) (lf 4228112411)) (node (lf 1777861) (lf 123156845903968) (lf 1777861) (lf 1777861)) (node (lf 195719848542276) (lf 1117019159479009382) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342687) (lf 7231871355800711905300) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 10470121578) (lf 7305703374689027883040) (lf 10000343173)) (node (lf 1333091880732508196) (lf 1117004868243882060) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 132506252353743) (lf 123158188736608) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194349) (lf 1103496268921569316) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695883) (lf 11543830654) (lf 8191327243009885143088) (lf 1695883)) (node (lf 864788446912544912) (lf 123157785346088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631495) (lf 1035953271506518116) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 7969624018563054534664) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1008922874092453972) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8338874188302428700867) (lf 117659287601206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393488019486) (lf 1035944470984310868) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391797) (lf 8191020978444014092300) (lf 3391797) (lf 3391797))) (node (node (lf 6509830175) (lf 1117024657037197323) (lf 6509830175) (lf 6509830175)) (node (lf 1679437) (lf 1117024660526923888) (lf 1679437) (lf 1679437)) (node (lf 15504007367) (lf 134702523547656) (lf 15504007367) (lf 15504007367)) (node (lf 3457383) (lf 7674728321559367811092) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 12886007848) (lf 7969741127546529169444) (lf 1237127)) (node (lf 95119232770189) (lf 1035951070067343456) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 116560715661396) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 134702523826218) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 8456159243) (lf 1071967774337515594) (lf 3288604689)) (node (lf 1573049) (lf 954875276826345512) (lf 1573049) (lf 1573049)) (node (lf 66526963769431) (lf 8412670172889455689804) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 8191029983444245594120) (lf 3178765) (lf 3178765))) (node (node (lf 1261056276323008520) (lf 117654858416139) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13758931077) (lf 136351925502072) (lf 13758931077) (lf 13758931077)) (node (lf 53332287299617) (lf 1035945569153761366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227973) (lf 882806691430170636) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 10470015016) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 12885770294) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974503) (lf 1103486371706159116) (lf 1974503) (lf 1974503)) (node (lf 3359091) (lf 6493992586751244533782) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 936849887629803542) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 125354795368502) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 1026938369496236086) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 134702523662358) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 126453166161960) (lf 828755801064947750) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 11543167016) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1117019163908309094) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 134704134553680) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 117660629778443) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 1080981565829988392) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832787659) (lf 8855473095452583051340) (lf 14832787659) (lf 14832787659)) (node (lf 3244315) (lf 7969786148149640167432) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682637) (lf 1035953267681312868) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503909063) (lf 116559776137300) (lf 15503909063) (lf 15503909063)) (node (lf 6778806339) (lf 1080987064327864416) (lf 6778806339) (lf 6778806339)) (node (lf 3375445) (lf 6493992585651732906004) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 116558702665812) (lf 7969786158045244817434) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 116561118724180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 126450951569462) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361574202983892762670) (lf 1103490771094913056) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385031) (lf 117659287601163) (lf 8781587019075087368230) (lf 385031)) (node (lf 62125695639569) (lf 116553870131240) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151174) (lf 116561118478420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 1103512763877933126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 954875276826345483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 1117019159478976552) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 1008922871877861460) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 5903624713299868942348) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 14564335753) (lf 1035953270164340836) (lf 14564335753) (lf 14564335753)) (node (lf 15906676933) (lf 131949851967594) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 828755799856988180) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074117765) (lf 136349911810059) (lf 891813892027105312) (lf 11074117765)) (node (lf 1342097980609806346) (lf 1035944472997576788) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132506252353741) (lf 131954281758832) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177937) (lf 1103475378334548006) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433759) (lf 112159246352438) (lf 972881985465417790) (lf 1433759)) (node (lf 1080969475564863632) (lf 131953878499368) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653068439) (lf 125357211500644) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326211) (lf 6124985639985762959368) (lf 3326211) (lf 3326211))) (node (node (lf 1543675913) (lf 116555346771979) (lf 1543675913) (lf 1543675913)) (node (lf 55531042086981) (lf 11543593014) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 9150666041026793046100) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 828744804203675660) (lf 3522869) (lf 3522869))) (node (node (lf 123705863954589) (lf 10469425192) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 112162668904502) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1103492968507588616) (lf 16040911015) (lf 16040911015)) (node (lf 3457387) (lf 7674755343157132083220) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2751537157) (lf 112155286634507) (lf 828759099465662500) (lf 2751537157)) (node (lf 130304007577765) (lf 123155772325984) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1026938375267713110) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 1103500667370799146) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 117660227526742) (lf 999917876880851032) (lf 10805715085)) (node (lf 16644571321) (lf 1035940071326973992) (lf 16644571321) (lf 16644571321)) (node (lf 6510288981) (lf 954875279644983372) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 828750301493461000) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 1117010363385823243) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 123158188621920) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401054597152) (lf 1117010363385987158) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 7969849200743446724620) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 112161730035788) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 954875276826345526) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040037) (lf 1103512759985618956) (lf 2040037) (lf 2040037)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 10469310471) (lf 7305766419586253045782) (lf 1335429)) (node (lf 1026915284114751620) (lf 136349911810102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 117656200593462) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929839) (lf 1103496267982045206) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479126669) (lf 131950455947304) (lf 855785095410728998) (lf 112710479126669)) (node (lf 11879702695) (lf 116559775957032) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 131953878614128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 1103489673596534846) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 125357211607140) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 1035951066443415592) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967005339) (lf 112158642618444) (lf 14967005339) (lf 14967005339)) (node (lf 3277089) (lf 936849886690279432) (lf 3277089) (lf 3277089))) (node (node (lf 990878240020267148) (lf 1080989262411497483) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630405) (lf 1008923975818674262) (lf 1630405) (lf 1630405)) (node (lf 6913024035) (lf 9150621013826612281444) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 7305649324896429572116) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 123155772080139) (lf 828752502127362080) (lf 2483101701)) (node (lf 1035923583015338118) (lf 126456723374182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 131948912394294) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131957436039342) (lf 1103473179177041956) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81605370723245044590002182) (lf 125355869397092) (lf 891813893100847152) (lf 81605370723245044590002182)) (node (lf 11216124826914795094032) (lf 126450682740776) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 117660629942358) (lf 119311441748167) (lf 119311441748167)) (node (lf 16376496348) (lf 1103500669920936016) (lf 16376496348) (lf 16376496348))) (node (node (lf 116558702747780) (lf 112157300195339) (lf 116558702747780) (lf 116558702747780)) (node (lf 13356277955) (lf 8456585256) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 8486529211176512684116) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 6493920523659648335884) (lf 3326251) (lf 3326251))) (node (node (lf 14966595743) (lf 131948912394251) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 125355869323364) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 1103463281693196296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 882806691967041556) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 11543052295) (lf 999900283084193824) (lf 13221798021)) (node (lf 102816082665643) (lf 116558702559316) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206673) (lf 963882482926272588) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919390896) (lf 1103489671985922086) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1187857) (lf 125353386082358) (lf 972885284000301124) (lf 1187857)) (node (lf 12550824083) (lf 116561118134312) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 126456723128422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 7969660047360073564168) (lf 3514795) (lf 3514795))) (node (node (lf 5972877321) (lf 116557293273172) (lf 5972877321) (lf 5972877321)) (node (lf 11953940561512599404548) (lf 12886425772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025162911) (lf 8486511197877514797142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473719) (lf 6493974566855176880140) (lf 3473719) (lf 3473719))) (node (node (lf 123708011454621) (lf 116558702215208) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920055308) (lf 131953878499382) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407143526599) (lf 1103512759717183496) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 8781623037976501747732) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 116557561364520) (lf 855785095276511268) (lf 1138699)) (node (lf 1062946280693907620) (lf 1117018062383415396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 117660227453014) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1103486374122078256) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 126456320548966) (lf 8191291225207982391364) (lf 11879456905)) (node (lf 105015911211163) (lf 112158642372648) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 963882477557563468) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 7305649318299359805448) (lf 3244303) (lf 3244303))) (node (node (lf 12550643867) (lf 1026943869403299936) (lf 12550643867) (lf 12550643867)) (node (lf 56630687883331) (lf 131954281644144) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025113761) (lf 8486529217773582450784) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162443) (lf 6124994653782087483412) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 125355869569124) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 1035940071326974006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630363545429098570) (lf 1103478675661520916) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 7969741119849947774998) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 7231916392896497319958) (lf 548869)) (node (lf 8338730055520019054755) (lf 11544002686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1008922871206674486) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 1103496267847827476) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 123154362794024) (lf 999900283352629284) (lf 1155211)) (node (lf 3288719403) (lf 126454307209318) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1117015865373425760) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 1103500667773452336) (lf 2007253) (lf 2007253))) (node (node (lf 7674638256168252833928) (lf 136351925198968) (lf 8781623070961850581072) (lf 7674638256168252833928)) (node (lf 102816283967642) (lf 116555346772008) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 1008918475173527628) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 7305658325498614562824) (lf 3227927) (lf 3227927))) (node (node (lf 6862900449933387776138) (lf 123152416636939) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027736550504854511622) (lf 112161729626188) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1013431976714764448) (lf 1035951066711900256) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391821) (lf 6051252713483388846100) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 10469425163) (lf 8191327228716233981974) (lf 1597575)) (node (lf 30239724216359) (lf 125356809093220) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972615) (lf 1117015860944044086) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 1103486372645683226) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552966797) (lf 8456044555) (lf 972878685722574886) (lf 112711552966797)) (node (lf 16040452267) (lf 11543593000) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 963886881375436884) (lf 48934106587207) (lf 48934106587207)) (node (lf 206716307161176) (lf 1103496271069052996) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704425491) (lf 131954281341040) (lf 5704425491) (lf 5704425491)) (node (lf 106115288670369) (lf 1035953265466703912) (lf 106115288670369) (lf 106115288670369)) (node (lf 122060556288154) (lf 8486466160781729382484) (lf 122060556288154) (lf 122060556288154)) (node (lf 3260711) (lf 7969885227341442498568) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 125353654730852) (lf 4228128799) (lf 4228128799)) (node (lf 14564253833) (lf 1117010366875762774) (lf 14564253833) (lf 14564253833)) (node (lf 15504007331) (lf 9150666049822886068324) (lf 15504007331) (lf 15504007331)) (node (lf 3244383) (lf 6494001592850987663380) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630683653) (lf 10469851143) (lf 7969741125347505913888) (lf 4630683653)) (node (lf 22542605918217) (lf 1026932875696308300) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595533) (lf 136347898544182) (lf 132505178595533) (lf 132505178595533)) (node (lf 202317723713616) (lf 1103489671851704356) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695889) (lf 136350985674872) (lf 1071957878195994672) (lf 1695889)) (node (lf 132504104607917) (lf 112162668904488) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 1035951072483262560) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884026638398) (lf 5460866824533992112136) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5838921751) (lf 963886877818667092) (lf 5838921751) (lf 5838921751)) (node (lf 14161600707) (lf 12886310966) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 1035944469642133588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 7453151215494289850380) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 9060728938) (lf 14966579351) (lf 14966579351)) (node (lf 13758980291) (lf 131952938975338) (lf 13758980291) (lf 13758980291)) (node (lf 13208400242012121219110) (lf 1103473177297993736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 1071957876316946452) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 3624206347) (lf 8191327234213792120864) (lf 319495)) (node (lf 97318390292645) (lf 1117010365802020950) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 112162669314124) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1103503965637296166) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 136348502523958) (lf 936859785516154954) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 12885770280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 136352327778424) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 828744803935240200) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323024916) (lf 1035945571099918422) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 125907840311491) (lf 126456320852070) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 8855464093750886432854) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 828759097855049740) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624773776) (lf 10469851176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121509793849485) (lf 123158187999286) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175128805) (lf 1103473177566429196) (lf 16175128805) (lf 16175128805)) (node (lf 3457393) (lf 7305631311597431685142) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 855785094336987158) (lf 286739)) (node (lf 6778331173) (lf 116558702215222) (lf 6778331173) (lf 6778331173)) (node (lf 6375989323) (lf 1080980466318344246) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 1103472078725873686) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 125353386082344) (lf 7969930278730879074340) (lf 1155085)) (node (lf 3154468903) (lf 1117024659453182064) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1080989267377651812) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 134703329247300) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 116561118552148) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672799) (lf 1008923970718318632) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117015867454570708) (lf 9150611993433217990732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490073) (lf 7969759126551875895304) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 1117015862219309152) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503777987) (lf 1008922876307046484) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 1080987063388291168) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 7969714097152671875092) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 112160656121932) (lf 828753601236353050) (lf 1335443)) (node (lf 56628540203047) (lf 136351925371000) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 1080989262411497526) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1103478676466827296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046286980976582794) (lf 12886310923) (lf 7969876236634862157862) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 12482691112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 116561118314580) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130777) (lf 1103496271203270726) (lf 16712130777) (lf 16712130777))) (node (node (lf 117108525670547) (lf 12886007934) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624206496) (lf 125352782102568) (lf 106115624206496) (lf 106115624206496)) (node (lf 1810645) (lf 963886876946251860) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 8781623031379431981064) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 1080990361923141643) (lf 6375596059) (lf 6375596059)) (node (lf 14564237449) (lf 1080987067414872160) (lf 14564237449) (lf 14564237449)) (node (lf 195719848542244) (lf 9150666050922397696102) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375457) (lf 7305658332095684329492) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074084997) (lf 131951865421936) (lf 7674638256163890004000) (lf 11074084997)) (node (lf 1333088032240467976) (lf 112160656048204) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15101206733) (lf 125357211992164) (lf 15101206733) (lf 15101206733)) (node (lf 16175194321) (lf 1103500666968145956) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302663) (lf 11543756811) (lf 882809992917844030) (lf 1302663)) (node (lf 1080969475564880044) (lf 125356808634408) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631447) (lf 125357211336804) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 5534689829625983565832) (lf 3227907) (lf 3227907))) (node (node (lf 117657878806662) (lf 1035944471588290644) (lf 117657878806662) (lf 117657878806662)) (node (lf 1613893) (lf 123156845822006) (lf 1613893) (lf 1613893)) (node (lf 12913288357932668928030) (lf 1080980466318524500) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565))) (node (node (lf 6509830161) (lf 136348502573176) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921925) (lf 131952939090032) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007335) (lf 1103486371437723656) (lf 15504007335) (lf 15504007335)) (node (lf 3359083) (lf 7969876226739257507860) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 12885229579) (lf 6494019616045590200356) (lf 1368199)) (node (lf 130303739125925) (lf 123155772162144) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151123) (lf 1080980471284629588) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 1103489672254357546) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 12886425611) (lf 972891881070067792) (lf 5436088337)) (node (lf 16644571321) (lf 963882476215304232) (lf 16644571321) (lf 16644571321)) (node (lf 6510288983) (lf 8486457149184428113996) (lf 6510288983) (lf 6510288983)) (node (lf 3195149) (lf 6051252706886319079432) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1080981565829988359) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 12483657854) (lf 15369674949) (lf 15369674949)) (node (lf 1585320401457315920) (lf 8855473100950141190230) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293509) (lf 909828289194442764) (lf 3293509) (lf 3293509))) (node (node (lf 2617548835) (lf 11544002614) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 131954281152566) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040039) (lf 1103489670241091596) (lf 2040039) (lf 2040039)) (node (lf 3391859) (lf 828752501456273430) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 972878684648833046) (lf 1106053)) (node (lf 125905692565637) (lf 126454307012662) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 1035945568885194806) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 1103486372377247766) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1207006482650996746) (lf 9060565032) (lf 828759099599880230) (lf 1207006482650996746)) (node (lf 7449468967) (lf 12483657768) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 136351925076074) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800631) (lf 134704671424600) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 123158187999243) (lf 14161191059) (lf 14161191059)) (node (lf 864796144299262110) (lf 1117010363385823272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832787611) (lf 9150621000632472748108) (lf 14832787611) (lf 14832787611)) (node (lf 3277083) (lf 855785093397463048) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 1035953265466703883) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 1080980470345105492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778806307) (lf 1117015861346893920) (lf 6778806307) (lf 6778806307)) (node (lf 3391829) (lf 828752501322055700) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 117658214260822) (lf 972878684917268506) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 117660630351958) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192781) (lf 1080990361923141686) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436235982) (lf 1103496268653133856) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385055) (lf 123156846141536) (lf 8191327237512327004198) (lf 385055)) (node (lf 1369121227842846736) (lf 117653515976744) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103367511432038939215151126) (lf 1008923977160851542) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 1103496271471706186) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747794) (lf 1026932871938015243) (lf 116558702747794) (lf 116558702747794)) (node (lf 5033730115) (lf 126452293746728) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 8855446078252865290324) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 6051198665889813790732) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 126452897923174) (lf 10805829787) (lf 10805829787)) (node (lf 1712265) (lf 125355869159524) (lf 1712265) (lf 1712265)) (node (lf 15906676901) (lf 136347898544234) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 7969759133148945661972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 136349911965816) (lf 909828290536620064) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 116558702395476) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085556881) (lf 136352328269944) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177905) (lf 1103478676869480486) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695903) (lf 116557292929078) (lf 1071961177267748926) (lf 1695903)) (node (lf 1466419) (lf 136351925076008) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 126456722964582) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 6493920521460625080328) (lf 3350935) (lf 3350935))) (node (node (lf 5972877333) (lf 1080980466318344203) (lf 5972877333) (lf 5972877333)) (node (lf 55530505150469) (lf 131952938975286) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321423) (lf 1080980467258097748) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 7969669056758351577100) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454623) (lf 12483526696) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495239061920104516) (lf 117660227125302) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781959) (lf 1103496267042521096) (lf 16577781959) (lf 16577781959)) (node (lf 3506539) (lf 7969930269934786052116) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2751602697) (lf 112159514787880) (lf 7010555471708161441828) (lf 2751602697)) (node (lf 130304007577741) (lf 1035953269090599012) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1035945574522470486) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1103503965905731626) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 123157785665632) (lf 1071975470918910040) (lf 11879456909)) (node (lf 16644571321) (lf 112157300195368) (lf 16644571321) (lf 16644571321)) (node (lf 8120901717) (lf 8265105227498765598796) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 7969714090555602108424) (lf 3326221) (lf 3326221))) (node (node (lf 10671595675) (lf 1117010364661170262) (lf 10671595675) (lf 10671595675)) (node (lf 125907840311429) (lf 125357211877476) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212065) (lf 9150666042126304673878) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260743) (lf 7969930265536739541004) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 116559776546900) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 963882476215304246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040049) (lf 1103464382010146836) (lf 2040049) (lf 2040049)) (node (lf 3375481) (lf 7231871356900223533078) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 10470088744) (lf 7969849206241004863510) (lf 1597573)) (node (lf 125355399856260) (lf 10470015030) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1026943867054456886) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574823) (lf 1103500666028621846) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552868493) (lf 136348502523944) (lf 882806693175001126) (lf 112711552868493)) (node (lf 12819243183) (lf 117659287601192) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 136351925125240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 1103490773108179006) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 126456723202150) (lf 12013756563) (lf 12013756563)) (node (lf 105015844126878) (lf 123152416636968) (lf 105015844126878) (lf 105015844126878)) (node (lf 14966939803) (lf 9150666036628746534988) (lf 14966939803) (lf 14966939803)) (node (lf 3309861) (lf 972878683709308936) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489035404) (lf 1080989264223535204) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277897) (lf 1026938374328189014) (lf 13356277897) (lf 13356277897)) (node (lf 7181459523) (lf 1035953267077333092) (lf 7181459523) (lf 7181459523)) (node (lf 3539285) (lf 7674584206371291693076) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 125354795655268) (lf 7969732118148251156512) (lf 4630585349)) (node (lf 126455045701766) (lf 12886179946) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396716465226540220432) (lf 136347495776310) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1080995317645164718) (lf 1103475378200330276) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 125355869110283) (lf 909828291610361904) (lf 1187979)) (node (lf 106114751783085) (lf 7113981992) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748119) (lf 1080981571198910550) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826438225983) (lf 1103503968455868496) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 1080976068271767563) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1117024657037197352) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1026937270387376212) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 828743704692031500) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 136348502524010) (lf 10671579287) (lf 10671579287)) (node (lf 12175202411205714526218) (lf 126455380787302) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892455) (lf 1103464381204840456) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 891813891221798932) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7231862348606289805445) (lf 11543830568) (lf 1071957877122252832) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 1026938373254447190) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174948497) (lf 1026932877709574220) (lf 16174948497) (lf 16174948497)) (node (lf 974947) (lf 1103490771497566246) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 125353654517814) (lf 1071964475802632260) (lf 1140957193)) (node (lf 417829) (lf 117660629778472) (lf 417829) (lf 417829)) (node (lf 9076770979996205891734) (lf 131954281152618) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 5903633718300100444168) (lf 3547567) (lf 3547567))) (node (node (lf 2214764553) (lf 116556688949259) (lf 2214764553) (lf 2214764553)) (node (lf 13758931139) (lf 112162669690956) (lf 13758931139) (lf 13758931139)) (node (lf 14967038159) (lf 9150593984532266614870) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 828752500785184780) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454609) (lf 117658213859368) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912724082885) (lf 12483280950) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941383) (lf 1103463281961631756) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342703) (lf 7969687076654419230742) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 117653515862023) (lf 882806693040783396) (lf 106507)) (node (lf 1062946280693907596) (lf 125354795581540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 1026943872825852000) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 1103489672657010736) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 126456320278539) (lf 8191327254005001420868) (lf 14026940553)) (node (lf 102816351084699) (lf 963886874261880872) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043093) (lf 9150548943038434689100) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260687) (lf 7453223270889304653832) (lf 3260687) (lf 3260687))) (node (node (lf 102815008776339) (lf 1026943867054456843) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687948871) (lf 136352328155256) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961569) (lf 1026943867457142880) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195211) (lf 6493929535256949604372) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 126455381196902) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 112157300195382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630363545429098538) (lf 134702523645972) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 8191102048734865047574) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p37282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b415b519180da06e48c84741809601b48d447358e821cd2938c61107ed0e5e0388396a4df125c09e519d8ac61d8e23c85288ec31eac3b14725852a019c0d68311233a1c943fa87608f071d943c1526d88a20fda935c6ed0e23201438852698bda0b4a933c03106f14996107911ea4c701bc930c1b90295497e0fa82ab248301bc920525d8372036a92dc1f5043d49661ca84dea40710a49015257854e190237fc4270bc902f637f80bca4ab012c03591a8a4a7013c89852518a021632927c04f22894936082924b883a036a03dc025003a01ea924c45b0b19491e1db858ca32346440a5524580da05348c8c01b232147d615091f4a487191421f52418baa08f291fc7710dc51b4e03180850da6486a91ec7130ee544f6031913ca4771fbc3e452398672484a91bc28f233948d60829230a4671dcc3bfc8070efd48c6045829b01b51be603180bd0df220143718079000a4832917c2c901b548b608081e2a4572ccc59c8627168148a66318c670c4e3182913c06f053a036a901c2ab240548963218440a44706b4040810f24430b94383521f88a6036a90ec0c705a5025601c8094a27b092415e913d2339486e202806306720e0a90cc0630705485e05e86f9100a1e3421f52158bda1902381c7030179484e2fd83c2a25315ac89446d180c61b42908c6f90179483e05e86f9100a1b8c03c520d844208ca905c6b305e11fbe40487ef0cd5482632d82d2a40f1e3421e52058dce1d0a901c5e30c8148062b58440a3ff196c16851af802a02f48d786cc8e771eac39d51fd80da071c262814c8edb1fd43b651fb83ee09fa8fcc651225547de08891da8ef71d943bd51f58ca20b4a8a0c191228146c602a826d03ee086237dc6fb017905c605e91b102e144a605e844122521be28f9c6e70de11f9e03787e684ab020c12a51f18bce087a8f7c06b009a46428a1c06b009a450a8f6c7930eca1bda8f5c73b0f561bd28f4c12d14ad08ee14e823a8e5f1fa439751e78186033c8e151e5872a138a36ec6dd0f391f9e14e87e6a29715c48a586aa8ff71ff43fd47018e0202f23cbc8090f2d478e0ee832ea3c31a542a186c4a3bf070418f519981ea4662405c80d101646028eec41f01b51c860798720a3b701b40e2814a8e67201439951d983e6170c11c51d78fea1c92373c7f50dcd1c1e03280bd0e0e05222c1c1030b0607a28eac0d7063d1bbe40386ee8e7f1cfc15c51cba21e1eea8d1c66b23461eea12bc08300ce07cc8e582570e46474e4038734a3770774198477580ce472a394c0bd01261be440286ec8e43021c02580a88daf186454346d38ef602f436b87028d971c8439486cb0da61b8c3bc91ba8dfb1bf405e46d1817a1be437e86cb0da21b8c3ba91bba37601e28e8c0bd07061bf48e7c7f50ee9473639487ab0ef1472e0f98232a3930ce42598388a37f46fc05e51c781220adc8e2c6ef0e83201c3a051c3809a01ea8e0c08d0832036a383c7070fea1bf28dac1f5236946fe38091bd85761d1e3698746a377001c1c15199810e06448cc51b9855246de037823a8e2f1f6c38b51a5a34a1c828dac5e9043d46ce40287208e27201c3894771900a1dc28d8c713235f201c37d51ad863e0a7c19851ab81860b328d4c0f300f5469e088814a8e131c243ed8726a34b201437151a3901a1fb28d0c6d30e51467e40787d190121f42110c729017a1b4c380421b84360074110519d83e608c28cdc2b70e7f02f439f88050df1466602980a8a32f01bc15487e783ea08ea36dc6db0fcd4656345917d0d85464e00f80330431464607d807aa2231a2c888518f8d161aa28c6c68b0637139435543198636035418c46e190161b843fb86a88ebf1a1c1b4853b09351b7e36f875ea31707fc1008680a2b314fc8ac5189828e461e1158ffca30b12348c1c79d0d561b7636e8800a2fb45f440551818d161b128bfc7f90e9b20243a6517d8dc21fdc355517b81b2158a8bcc68b0d5545de89b8034a2eb1a5c3624757901a1d5a8b9c79710121ec28b8c5310d7945be0a382e88fe31fc4335516d88b219723ccc7fd0f311c3e36e870ea2d70404166516983ba163236cc6d90eb60ba28b3c7950f4320343d0516586060c1416d82628e9f1ff43a75163865e458616582c301b5457e32686bca2bb00bc01885a8a2b714fc04e81db033545660ec809d0335455e34e84ef028e12da8aac66f2241454e1518262a2a30d6c00a8769100a1b228a7c6c10c8e202c40687e0a29b1a9c2b7914b8ff61ff43d9514988ce122a8a3c1f903ee0c1a266c303060e022c0fb82a504c5048626984cd02414516035914381fa01ea8a0c111026544fe099802f043d44f639088050e7d44ee06380d703c5175e3bb87db0e1117362e685d70d0144e606680d3006944de0fc81fb0d0144d63048611177144ce21580da9fa714dc1fe4f859fb63e142588fd2a26303ec897c06b00f51e9640287a483d714dc20041e583d6030c0f2512d8c221af2895c101064e0b4a894c8050f191386150863e89b7138433b84da8b03160435e43998732136a893c69109f21aaa892c611224719c4890c53f0d79447e35485af223b1fe43dec8090f79446e33891198c22445e29b86bca22b178c12151138892117406d51118d521b0c3fb910f901a202a886c68f09e21aaa885c6910d55442623a84770069090e0fe82a30485) (ReplayFast.packedGroup 6 0x26ba40dd325069e0c6c40d892112a2389c27988010f6e14c44608845263f029c98f5325810a0c6c3fc881b1242254427987d10f2e020c996848aa61b14c4053918d82fa06728c2c6150d812486239852f06de128218dc9b90d160c6c4904e2793720214041860d0c0e24e44d789ab260a25a6998933a924324844c1881b13721a2c35584f309da25444b4836f093f11c424f49219036389c8c2892106de128a8c2d18d1371389e29a892192a213dc99548ff88e2127240dc81b267e4c3240dd185264a260c29686bd11fe14b440d807d010201fc490884511824ce40be8e270a4a378c18a83130aae026c06d533fa64a260c29689b90d16021404189ab0c324cec3e987d50fa21fec40987e30d82150432386a7085e13942c25185824626e4345846508e611e44a8896909d2461299ec9ab267718643005339861614b40be8303266f19cc35e533583ba0cb2999c533265d4cc63e78784a65f05f4292532589f24cbc4a8812313721a2c40d807d0d4e1fe43fb88010e9a1f4488787b708e64c9436285710616072c422852f025e04c447f817d033614a4182830305ae19f416d82e3006a082419f88c1135609c498085bd132d4c96997895108e615042978525264a2112997c4f313721a2c3558123010a020c3fc87970fa21234996c6650c0626aa995d17913714ca63b5878ea64f1fe435552778a621a1493b532582fa23fa991c7b10f661e5c3fd848d0cc21aaa990c4f3091a122c091834f263f067c20081cb085e15d298ec4730a454c6e04280830c0148be160922ea63319b435e531783b6075406d531582020782989c5070b094c46163832ea61f0b1c32e530d935e4c2e30588c0a6130a9c983c1f704c54c16042807f25f94c0e4d59301810a020c97b52ff8ff61f4a97ec43707b14bee15881cb065d4be60e5832ca5ef164c30151df854a0bf48ef52f580ce1de48e791a10dfa002c11952f3810e03d406d52f180360862977c5310a5148ee91d85c6a5db015c05552eb80b2087a974c6ef0ee53da607580df01d23da2973c38325cb48fc03c52e3837a040c92545d780ca12cc3f485d702914b86342821ea5bf1c043b08310a5bb038c1e9804501254b6e29c819ea5b30a7c1909208a5af012c05552d5883e18ea969c11924c14b462af84790a454b3e30883fea59b031c062863ca59706fc0a552c988f214b42aa8522a58f03940229290a58b1b8c03c52c383720c940f44653807a01e22efc2a10ca517762ee85df0d01194e32982d28b5316a434052c1820246640c8805304ee02ac09e92bf8a764af634386bca577021c0ce52b98a7a1af295bd255032d4ad6041829102e14ace8d28232a48709dc9215209820a4822958c427072d4abe204877ca55b01b40e280daa5571e4c22052a9838e052a953d1db003644ba952c2a10ca20b4292ec06d24b9196632c86bca54706b40b952a1862a036a94fc29f0392493294ec1c922654a6e27e84710ebd4a662b6843ca52f0cd41c0529580260e0a949c42b250d44ce1569132a5230f54049528f8ba60e5a32ac6550d794a363be87030dc61dec03c800707014a2e34186bca51312cc0a45287855a18fa8a3d14704314a1619e8396a507009410c528184f21af293fc6e700f149f6027912ea4f70cd41c1527586460bb2921c3f1015948e6156831c8687065435e434186860d04340522380aa09e41fa80aca43306bc3be5213809a44ba908c7b70add483614482452399480609c91d98a7a066a8e6c0e3008644fa8e4c053032249d28e3c0310299470e8e68382a27f01fc8e3472980fe1ca289ec0672419203607892428da710343694809851244f2365c0690d95201e075843c900b102490047fd85160af23fac08524251fce04292388fe30a5491147ed80d247623f4c40f23911f7e02c913e8fbb101c90c409580fe025212bc28f04ad01e603180788463019c1184173810205ca1c2c06907090e0e0348382812301fc04843c1810a0f021c0c06907010e260348388870f01a41c3423580ce08d211cc067047108ce0338232846f019c11b414980ca05221dfc085077d024e03f8092812f01fc04b43d7886e0f5a12cc08304b10f0e04283c28fb701b48e147cb8ffa1fc23dfc7fd0f951d6e3fe875a8e1b1ff438647b98ffa1efa3c3c8090f0d1b3e3fa86ce8efb201490846c9900a1b223b3c8050ef91d563b387548e631d9c39847b78f721eda3cec7b90f391e2e3dc878a8fab1fa43ea47cd8fd21f323c4c7e90f111f063f487c08dab203436a47cf901a1f3a3e3c80d0f8d1d963b287de8f5b1d943d647938eca1e4a3d5c7ab0fb91c7e3d5871e8f531f6c3d4471d8fb61c72366c8070d991dae403876a8cd71fcc33546d58fda19aa00ac6d500291b3e36780148d9b1b3400a46c98d92005291bc067246d08ee037823aa2a7022c8a951358c1a44d2056c087015944560379114879702341e5423f80de08fa11ec06f04790906037824084cb022c13242638116098a24ec6870939052e036814a82a301b40a840ab810e02aa054c087015102be04380ae829f01b40a7414d80da05322dec6850b79128e34384a2893f1a1c24f449b8d0e126a250c68709411ad634186b4830f02240c3424380de090a93cc1b9234f01b48d352778c1a1af293ac0f5010e02ac054911903c549860369260a4e7184413e51a98516)) (q (ReplayFast.packedGroup 6 0x4f242b18f20a9133c7c0ad8ee6a90b3e2ca428ed900da01aca43c1531dcd52160368f8b00d63bd27c5cf8b02b2057c7c04f8b9f1605547f2548384721c240a454818046005c09c547f82b24172a3dc0d3019e14142b1947aa8fb3c8480c81551f8951ee35983b321e151e687185c321f14d369a687aea8ef1b14908d211102951d6299817d033151ce13382cc917b083c45e547180e201b403590131e36056482a546f9102051c432546d80de01ac7829097049641a283ac249048e41d2a35c07100d63c6ca34c2492179519e00b9465804a087a8b3c46728c6459c8ab51718c2245c2a31c12d26855186897945f803a46daa2ec28922791b2e3658232a8b719ec33f8206a88f03940d7929124d6511aa2cc533033d515e0f79455852e08caa29c1390266514629e849aa89f0e0c05d8232a89b10f493fd27f0f21512e06b80c703d1512606380c50c81511e0868172a6f7462c8db4003a88e05cc001800f26f5511e38c87170e761bcc12a800501214dee143937aa88b01940d98700a8870d2c3405441851e08e2a1fc18f027950f628085852706444aa1dc1df2873115c2c45437884a0d2c1e55435825a294aa19c12d106150c67ce8fa109623deaa17c06f047a00ac06d542d8ff21ef42d6542b8d1a1a9aa14c50b0ebd199e33382e2a84f164c2d654258a7216228bfd4250f8216bc32f86670d5245fc17154258ea21ffc17186630d51508e0dd9370a84317f48cf86c0a83f083c17187510ea61f043ce85af0cca1232243c665090e16c2a0ec19b0332014c056541b8f161f0aa0cc619265b164c99685fca82f164c3dd87cf0bf9505630b85990bf9504e30880a704fd0dce1b183730069499e00d9266a8230caca07c2b10c9150363dc87e4a81700e439452b3a56601e2a04c5052791501e04680890a66149aa02d2a50655500e0a39018a80300ac8db53ff8a064f229f0c53727c14ff6227858ca7f7443c36153f98cd64fde3ce848aa7eb021c014801901124fce09c819ca7e314fc1fe482990520bca9f0c60927c14fbe0438019011600ac10f8280a7db021c045827f04f6183c40153eb8a0e126a9f4c7c10ea14f3e043808b058e4f3a9f3c6bb04fd4f56043808927a949663519258a7cb14d427d88fea7c718cc3d58700a7c30234043845507f94f7e2c985aea7ab14e40ee819a90534f5441453dd8a661af29ead201064e1a0c9ee853d0d7a22ac00c802b27aa183c10f53dd810e00a400c808b011204e40ce86bb04fe22aa9edc08d011214bc9eb4835825a20d28b7c69d22dd4f6623384eb091948060438029003202249008196a7af11cc29453d5810e022c044827b05020c9c9e9c6bb0335172e2e58680a7a34b8414053cf8c1609fa9e6c28110070064015821e8dbf1a4436f46d98db2204236fc2e90d561b7c40153cb811a02243b153c98d421ad29e3c7cb10214f1614e93baa787015c05653c18406081434053bf8d02081418353bd81060a1c38053bb83ea08f2919c5630186118a1e1c40d06720e2491983c2a77315ec2b153b7820a118a9dac06703de1b229d9c4110672170c1c453b18b860e1a422c3cb0a6221129d7c085081e1df287fc295036a1bf2832c053275d418e83185670ada4192831d0ff0ad6418a9d7c0f704d202b29d6c1c105fa061a9d5c6930d854ea608093a78376036a9d2c53727470f8c35e53a18cb60c9c167539f82024e760de80daa7370a6c131480b90161fda9ccc593223d4e5e88e86a8a70701b49c1532f88f24cba9cac5930b614e4e9b880db01120c1a9c8c3d1079e3d0a9c3d38705e94e3e97f85fea71b19249c5c6db0ffd4e1e35081bb270d4e267a5815d1e614e1e0f48503270b0bb435a538380e2136a9c0c10301ea3d22972c40725ca0e1a9bfc3d101251cf63b2873ca6fb016409c537b812247ac12a5379818a07a29bbc1ab26eb043c0b95373a3e602429b8c08b054a036a9b7c10b021e3cca9b6c3f1015a182c231536b8d9a1b929b4c05d0b72087a9b3c2c50c224d9604f827e8e6b0a1c15b873504a947168e282b8a6c713249b0c1bf023205329afc1c105fa0a9418b535d8bfe4d6e185825306010b5613b80f701590b3e16a80c5059d4d6619681930d794d5e0ca9280a6ab14fc053819ea6a70a7c18f5349a6920cc29a8c42b09c14d3e9a185430f2a4d3688786c0a5f30c2c97c534b886e453a9a4d29f0b194d1e4d784e70a864d0c1858797065a1ec40e58570a68b16442d7534388ce139c24653418b8e4cfe3e387ba935f119c4d7533d8f7a16ba985c4e70a8647844dcc57113671edc40a49af89ce47842468799102126ae29a849a908b11e4292413d8226061a09bc13d003604da18dc31b1089265e30c86c292a30c2c8f048c188e61d7a18dc31b136614cc34188c10d7924e6152831c918324e44cb860f118124e698589af0a6626e40428083118218444d5893926761f5c3c589509307155c1e54951863626cc042807f260a0f6c4c1834f06aa2544286933988e6126a985c533063626cc341930b0d794cc6215863ea65b16b4995c7b90fa54c9607c80aca60714bc239849c86370c6c3fc918f13710c6e18d89970fa24c0a713c7970f7a16b4332848a903711cc250431b86361fe43e8881b137202140418607267a26ba40dc81b130614b4490c6850d79206e18d87f90f0e206c49c93050be6) (q (ReplayFast.packedGroup 6 0x10bc44486191172264a444c93712fe164ca8e8888926f150435d88b90d82525c34b8695126e22c42c681dd104d24de2aa897491731aec49b885b06aa07744af85070b19208e35d808500fe020c4678823115e186499d87d70faa1e2c409930507b222e421781dd0b1a16242868541292e2322a94c7fb0d51549e420891b12fe54960ee9424aa4705f4a7c552183ea46da49bc8cf0c1e2692458c50d12fe0d54285894a90c32184307860d1161218643089370c2222fa430c8610c2224f498085930fa61ee4a8e887490c3230c98085930fa61ee4a8e8860aa3f04b49ec551d841e16baa8dc4fd0935546614e8240aa2f093c9a287bd0e595456017801b043d544e0fa823eaa23192c9c586acaa1f03a4365538786464e1aa86c32729e1542e19a8384aa131094153863a8d972064365544183e65102a83c05902754e561aa9394aa0b14d424e55038d321a3c34a8db09a274d142d785931a2554061838267099944ce03580f3226553fe2b68440a9fb07bc14a8230a5af03cc96b54fb93ea27f41aa89f6843b099c2dc81f7043953e623985248b4f169c01a54e18d165382a7bc337079e0efaa6ac307063d454e0fe9152a0d741ac12494d4a9eb274c10789fca9e70b3430582d2a9e304040f081e9059a0b4c31cc539298518de31b80d90c714d062c893450c3e4d02a77c29d04794ca602b80a88ed70f5402280e5080e0cd499492970ee6473c3b5879106b613d421e532987aa011407284eb09de0d6c994843c821f020408781ab235d53b627584ef09e234e2a75c335080e0f5402292c70e521bc40a294e9a39e0e02a16c68d0b2250b43544949a9d225242768944a9d313cc2748960a97352e435454558b865152a73c53f033d539629d84a0a9c719c433684e2a9c345f4360545d83de5172a6fd1a104654ef612a873b2779537617288d8a9b70774a1954d98d7a195c16854d78a620ff2a6ac24720f14a0e00b9282a9a703840495447808e511aa68d38b0c8d52963ff86ac87e70fcca5254cf8c3e1712a66c68f0d55532e9c5918ea9930c9c90454c783e644f23bac28f0ee95316405918ea987182c35e545d848a5172a60c0d101820b4aa5fc023002e1a1c09c54bd848e420aa5dc6a729731b543fb472f8ea21cbc12754b78cf619d426f54b58efe1c8aa59c6a3293152961fa86bca92f1a2c36054858c22029c20049ad8d7a034c01389aca5cf14bc35e4f1982a615c2785c80103961edc2b849ad8c120f2a46dc50b02712066009800525cd10ee2c885ac84530b1c198414180da01aca42412791b6142ca4b81271e1617d446d86b30a0a17dc2f783ad291e253c4d69493087610d4a5294ad296620644708229044a01b403580611dce3c640a2814106b20d4c8d754b380da01ac0a38ee6a94b01b4035946f1dcd049e78594970bea236c272806101d652942fb85ef291e253c2339493296600fca5a881710ca223c449807922ae0d4c11686e30f461b243cb8127268552d64d68467295a0924123916711c21a649a287bb0f7a1e843f184b50b8619224d6c9ad1139253e4a7887aa967119c245879b0f2a1f043d0915711c2219446e82472689529628288daa92f236c359949700de01b401180171fea055409c8fa8a93b1b8c3b88380a92f01bc0358f04a91b087ca45c60f0d79236e2fa94b3292e523446d806f002e0094a45821f294a527483683270496426aa52c24704925294193907aa967236c785842f00e201ac44383bb0bee17d42f7834f113a223c44984370b2221cc2d683690f8621ec3ce94b1825a124aa4bd48d11b621b406780c103d2005c012949d048e5244a52548d91b60344060806f00d6005c0128f2d1e125234a3d94970bee17d41698f15043e3c0c122886ca92f01b40358eeb0046005ca4b946f293204e443d812d1db9525e037806b1e1201b47758017004a17d410f8f03048a3c541908f2505ca083c46e549580de01b40ae81651fc5236e46d86b12915236e46d94970bde5254a57948e935b239411589ac9fd712c47f55099841e2462835d06b04964262a57c6a1293152b646e822b132952ae12282471e2952a690282b8a94f034c067807100da419c2b154a580da01aca51cff11e06056481f54a18492058c7ca549f9dca055c76b549d80de01b40358f0929373ff40ac904691b7008c00b88db293204e477cc06f00da01ac77c8ee302c63df277cc06f00d605740ab8ed492cb0b641078591268a1a6c8d148db8bea259400b8025043e01bc03684ef11b6221c4be8147041e3faa4b2c017004a087c037806d00d622044b2820f1df205747f5549980e201b423884dea92f17bca4b949909ea253e4a7822b11ad526646d822b1301525e44384f510f551ee06980cf0d42158a785cf0b28f6034c067856300da01c4350906788f2137a794c4730a5e0eac24d4f0ba8f601c4037806d002e009426d8f0b1dda3ca481390b728de091ca4890909fff05648334f2980de01b47948fff1e1617bca4ac4ef2927236c4c0822b110d3ca6a3d8f0b02ba3bb6038806d00d63cb477684b11e513c2ea3d8f0b00da01c426d89679102236411585ef12cd3c2e036806f00d642dc785815d1ffd52462fa821ea91f259c46c822b1101523606980cf2919522e06980cf00da522ca47815d291a4062a47c0d3019e43d4a46d3c90ac5522e06980cf00d6) (ReplayFast.packedGroup 6 0x99400e813890774cec2c9883a84b75184a9594d3014e14c41e283c704a602341de928b2a5e07740ec81d3246254a4141825b041244940bd952322fa085c02e89a91fb231cc6348c710d164e627ecc0a7050608249458fd9190e31fc096917e9fb33f64279931f025a4c8a7eccc910b2654b47ec8602aa5b13d498f49a998da54ac87e952d2a4626a435e552faa56029c29893552a46066aa96d52b054a54a40e081d3033554ae01280d104c9548e0bd81772a52096c14d952322f954a613280db03ee549e1628282aa47016414154d3a9a644962989124a9ef03540f454d3811a0f1c1e29461014e05ec0bb94d304ca45f414d828300ba11444c949a9993204b44d454d3804a07dc9178282a8c314c40be9125a24a149290ad4cf0c09382e30b8d4c9017202c35546058b32189c30241818302382a8bec26501a200d2830c44f0a1a1612705c5311c0314946f6c6710d79378630c9194946345f48f04a25a6761864427c7d510261b0a0c0c84f030126ee3fd918e909f213c6f68a250a620f14a30808d1bc226ec87e86bd0d0a1a0c5138a2b146228bc2c989a90d160b8488f49a99c16380435f8e0c909f0f141e3808d109e20ac12f81850a624852427c5310d7a19b429083c504a602341de943b135201b403884e320c21a143418831109220fc42c884f10a620dc412859326761a2c23382d9299f1f2c3e954af8c3e4eaaa30cde108aa16240db8187005e008c1329231054e1972a05c1b701b54eb6a9487d2a0c311541639060a42b26a401a8457013e1624200810100ba0a0a41dd32b0b5d114e345911e8303114c0c0808d078a37844dd853110762882831c1fd0546099241dcded1bc21af4341868510760a6c1328025246206dc7c6c2f3065938ee1d18e398bca17e26f6c01d0036099406a81869bc303140618265005e061a512c113027520ee14181f7043d114e0c08531078a0f1c046818505fa097c35e883b135200d4229836d080120ee1e68017027620ec1ef807100de01ac0308a252866382c7008e031bf638146de81b5008a0a5420980df0e512896037806d1bda37846f382e5104920ee037806d00d601841e6883b2866382c7038e011bf636f420480e5036a0a54a05483b9b76377c0aa8de0830314c41e283c7011a0f941f080a5013e060441d8a25135309740c180da830306044d48a22938f38e42b3856d1c7526ee15293ad0382008c06d49a9811a061412f883100690606490818092d73e3c7eb856b1fb50606134896b004606140c09371295e28824b5c13b0d7a41848318a2121fa19bc33686830a42094c04683bd04ba060c06d81e700da01bc0388f8d09c617944b589a90d5a1fe43e886030b2628ea4d4c68310a525ae4d489bb138e25ac4df861f0a86538287ec2a70c79418e9d69461065d418632e8f91854e48527c6c4e51f1a159c2b6906309123e427c6cf8d21fa15a483054af83c60cba71cce390ad63b0aa42c2ef1d2d3f663db87d69f1b12247ec85691f1951860db81e2a89b03aca2640038516000a95ac1ad256944fe071913e908b109442253d18d6e4f429f5c693299d43fe03390fea69f1a549a75233883a48ca972c0eb25c9175e0d985d6a773102c40646d381d61b4a404c0e9101144ce0439132a587040496153b18086024a9d4c29d28c14db60d78172a65f10549d8529181ca4a42982c29f27514b2e0de93b8a3ff04148ff52a785220952402c0ef10091ff607687fc8feb10443fa47f3881a1fca3f6c2930fd91fa603487e8a48714d49f548b38a6622ca91cc52f2a4547e60ff823e843b017410e5033880a53da818c04129a5264e29f948492ff0a848fc4975837205324b6c1c92471257e299932e92af0464965494b81f2490a49bc0fd254d025606f8094922b13fca57491187d209c43c4c789118a02b2481c3cb08e60cfc25048c5803a007c45fc26301b20f2a45ac5c30d9522ce0be852691631aec430c17d1047149433f83068f130314063826300660f2a3c2c7850f111ed621582a701b51e263c488610d76021403f87b5118a181c45f93010fa61f5c3fd878b07b60d3c1aa88b308e6126c27e850b116a443446447b590c21aec042807f0c1e182c4ce93010fa61f5c3fd878b07b60d3c1aa895708e6126c27e850b12e244344e64789937a182c461478590c21aec04080850106208c4888541122a22c43c28789221e1ed44258903118605f449b8987086e15cc0e5819b04e2026c05090312066108c9b649378a821aec2aa81dd139225b40cd869504ee1b1418591e2917310dc2b748b19046021448a88610d7601fc98283d9130e10bc45888b90b192446488891590462492488c82310c224444c393050f0a443c48a89030d7605f499785250cfe0c0c185896d23c2272248ac8231095244641186bb1162161c45cc1dd109522c6411850712aa143428089c112da1b76a8f86dd22192226461860f1331208e43086bb010a01fc411860f126e1f4c3eb87fb0f164c141ed83d9069e10bc444952706aa244445c899312964ce427288b122f2263245cc6bb117216242c281dd09ca14348bc885492231aec48b93131221222643088230c1e24dc3eb878b260a1f544098541111224c430c86c1122e1a542aa8914926f0214041930126762692444c8611046183c042807f0fa61f5c3ea87b90f16204c98283db07b2)))) (q (q (ReplayFast.packedGroup 6 0x3e942e18f9c890b03d405441818302182c30488b1090a182c4fb49f981fa4ea2242c1810c12182c4588a010302182c30488b12aea55dcabc8a070302182c24285eb1409121e90a87c2890b0604305860913de1a5c16c83550b264d9c24284870f761f0c36a879d08ca119c24989f909ca552a243c1810c16181c8f8448586aa164c1708487272a12148d155798302182c30488b113e955de0c0860b0c1222c430389fcaaeb181c30583bd2aee55e44ff9575140d55ee1078aacaaf3182430589f4aaef181c30589fcaaeb23143e987b923e155b62a186c091631aec45f88b0a8771f1c3fb53f38b221a3488f45e785b21a6c36a4181a876179c2988181104627da302c7d125ed0dde2988605078a05f443085250cf619fc26683030b7a0a941f2837704c6066c9f98025284550ee2f38531124250ec2f381810a62208c298928b140950ee2f38181287614c44118a00a877179c29883c503020234aba84550b0a208c272956d08aa162451d883f287555d62f385310302208c298957513f613ccab65575904627f2ab6c5930d5a1fe43de94f50b5d4fce04e93f2a8771af4a1d867303ae458406d865d062655b2ab7c4550b1155b61538300a8871a8c1ca84d8a6331f04a13517d8d1a1aa22f3d31910c206044fb931910c20604500818126322184a2185e70be2281434286bd0a320c141858a0722fa27faa21c181263221849b3956d13ea27f45028a0725161464a21830513de203c18586970d86189c2f589feaadb21844fa89fd140e53ec345942d13fe510c3fc86ab09ca13a4ab789f8a8871ef48f848618a6621821a4c349288555ae27484f31ab523162cc86270bf922fe45f88c50f1255aa98cc181263238044fb556b82fa4fca98cc1810be6094c1de8e01140238044fe92f70fa61ee44fa91f1a9ea4e52519d3190bc922fe0178031117d145602a80aa83030604700851514664a2c28c8305060e0b6cab5957723e20c72ab5c0c301ae0f2c00f80ab050217c410f4a3394660604700851523e228d2519ca330302380428a91f1147d28ceab681811c0214548f8957526ce29145218a33147226ec33686851476164c1aa956b09ca13a426c8a36aadb14540c08e0123e21594ab65577818a036416083cb04fe007c05551f1858e096c13e827f0796015401980ab018a03e498791f10c8155d633f8521060d55b62f9956caa7b54f4408556d9c0228e47008a3f1c02290c0c08e0109e628ec5228a330b260d54ab5c5ad223a45e290ac79d092526ee29686bc8a2b17cc28a425b8832096a302c481030a149228ac5f71c02181428a8a5704a638041de92f70fa629744dd8a5a8c0b17dc28a956b058e094c0c093671c020ef43028a4b06aa2a2c546868b285a2a0490a93ad8d561fe43cb849305c2121a90ac4e509d255bc53144878d561fe43de8797090e122a302d2f70fa61f5c3dc878b2ada1fec5268a4f0d1613dc35545159c0229e47008a532ad60b1c129818126ce38041de93ad251614b428a85eb14fe29ac50a8a7705b21a5c3138605242a1f4c3ea84670e1a204c52f86c30d42138c1859435027e0cbc27a81cb02cd4eb61298e01077a29f453f93ad2ae717b453b53ad8d164eb2ab8c419079555be23c954aaadb0d549ca83db0412023c14153ada75a1812ab5ce01146a094c0c08e01077a28fc51d8a3325ee1f4c3dc93952ad3083c4ec54659b06139c6b4514986aa45229b3c34508420f2a9b2c67f06053806299882382fa38020c0c531030221842988921011a06041e383c50a62208c9b38183030a20ac917936528ca09f413f81f907c20c04156865ca8cb48bc01a80a504fd4d9e29883c5011a1af416393670ce219cc13e827f0a4a0c0405281830626519406d5365a45e4d9406d43e787ce1af218dc5e90635559e29d83df2671559634f85e4aac71a8c2f25561811a442424d849d067e04bc01a555f81ae0c72aaec7d30f72509aaadc1130265556629d836902661282aabc29b04c9555616c82e2aaa70bdc72155518062007c09c554f82ea066a990c53f0ff220043cb87b7264155361d68584aa971a8c26c54b98b321a34a5c55498d42136290ac5990d264852aa3c4912a8b1e743e155438bd22a1aaa0d52f2a7f26ec408553d8ff645e2a9dc61f232954e6334848caa6f109431e55358ff21ab2a99c7d12a631f8c323552f8d26187c360552d8d36533aa95c5932a3954a61079344aa474d1432482450b8d50e6a1c8d4ea9a7041416954619f8e19147e054398c3e351a9ccc6190c4e3622991c6190c4e352298fc03505ba460e23e8680a2fb189c888512586063f6618594c498d3389c3fc4c5381e2485a4d4c59324c920ee00f821e8c0306dc197425b884a19720c0c08d078e0f142988181014e534ca30825b135205ec0bb86012a56029c0468c5318d2094c04683bd041220ec0fb821722f9180604683c70a62029ca3089a902f6096ca698253077a1804141820903ee45f410b8c531077316462a883b189d180604683c7078a14c40539461135205dc12d952b29a64a2c9188101020a4d5420081231fb20d3c12983bd1892180462c861918a91e668c184928c03315c3008c4d0fa61e648924fd98d7a1a147ec8c96a24b13cc2494fd9991a2b4c107917e98d30a0c14d9231262e50e24d4c19d0a4a12044d4828303ee01648be49a98536) (ReplayFast.packedGroup 6 0x257c23c93bf0a82157c2b0919d05ae0b7409383bd06ca1af40a5893922b20fa406d819d0626048c182825325ee1f4c3a7959105c50d964af868308f205f435093bf05ba157c2998561233a4f2caf380c52b8e052c363836512711b1e0f495ea8ae714cc0be85930c0a1a0c1bb85730d7a2e94afc861308ca19ec33f91592b9e0c0c183958d06160c54189825322a6009406d83c51166150421584272aca0f643639379185235845aa87d287b34e641ec8d94979f17dc3094ba582fa57e433f958d08e614cc5d295ec96ab0b6434e87ca89ff13fc47f460586ee15cc5aa86a10d0605f429993cb12be11e435e85410abe158429493bf024e0ef416b82dd029624e48ac83e307d2036cafe819b033a0c4c0e58123060a094c3028bcf176e2d4489a933b233e2eba5e7cbcf25ee2e5455384f5283d2f3e3e987d70e9e1edc1718571041e13d454e4605a2b2036c189830504a61a0c35e83e90336072c1f195fd077a2f2c5de8b9b09ea15c430287b092731a849b383cb09be007c27f893896ab0ddc5aa8bcf177956668ac82d0979f0ddc2b995f72bf219dc33f8473090205f4ac68025003a0c0c189831506160c1c29995eb179e04e40e586b52b3213944598541137326e436255ff8c321b04a67d1cb27bd2f3e181958d064600bcaf54bc189ce45225d2c53f2b092d562b9817d0a6657e4232867b0cfe11ccae783070606563401295ed062a0c2c8a9825302fa14cc8ac958526e20f144598541253a109cab28bcf17822e8c5aa8ba5177e1a5416c880f0b221fba5e0c6c70c32189c5e046c7a6f2467c3634bcf979e2f2c2c98bc516b61a6c30b82d9299e4de2afec53d2b410d96350853f0d0611c4ad0891502620d949df55fb82aa40329a6c6950c324d342b855f78d2a1a5c60a55c7833256cc06a81bb22c9213e42793798b2617fa5d2d1e1174a52bc5d045738d0605f429993790ae61a844af84790abe14a49df83cb05ba007c19f95df2b4204e29bcc53302fa1a0cae386a12796257c23c85610a824bbc09383c7277e56e405195e726f2066a9dfd3bf2b19571e0be95f70cfe563400e848108e614ccae345738ae657e245fc53302fa22fc29355f98a6605f499985292b3a57522b9c4730ae557de0be92ef26660f14ace856286cb0d94adc55f58b321a6c30b921f8456171a221c443243d57ce1bb8b7682d7051c0b555f18a7a05f49eb540985da5022af7d5450b6557b600e802f127157ae0cc819b2bd3014c09c55e5818e158a4d7cbd1135e2e9aad5c10303d24f6606b84629e334f6478c84b6ab4b1864ad153db877a0d3c1fb534b803a00bc09c4bc78a8654ba3f5c7b70fd515ce0be85330ae52e1e1e5801f127304e4aef4815860e24e418145738cfe1204ac6801d2b8d0dde2fa837687b3185c6c64377ab2a4f6caf2817d0a660ddc2a08b8717622e645e48b8917a22f345ac8437175e203c40a87870f6e15bc2b984e703962e9c0cd8479011e14a41de83d8975f186434b86c0970f4f6c1bb85412b2a57945d7934b09e62e1c5e395a50d221aac3fb8801221e1edcad7856f086e2e2aad2cb492b562d6a5e3cb8716ae2f3c34886ab0fee443c98c95a4970f564c5e38b87086e45329a5c541172a2e6c5c18b970d164d2a5d7d3db06ee1504af28bb3175a2ebc370c68b0dc256baaf3c31d22c957962998920abc7108c1e5437782fa14cc1bb8526abc315044af538bab3e4e2ca15473783e21b3c39b8254a73707dc9cd47698d921da41ae55df8332067407a80acabbb10dcad6538fa71e1aa2aedc4f91a75576616d8300abaf0b6434882e6873349e41cc55c78272571aacec0c92b39575621185628043022401095c0aba756e41804207804a081c13080daaba3150c8b355cf811200acac655cd8d161a443468c3aa7b70dbc9ed55cb8b32185c2ff53db8a7a11cc9ed923902fa126c294959d084613f42b155c98c321a5c8a755c7ab660c0cae2c1bb0331570e14d80f705a157061818305011656e2adfc08901160c12adec0bf019207a490055bb82f25632adcc2db05ba00d295dc089257556de0f4819aab6b036406382d0ab6706640ce80f503d156ae30c84372b5556c619f83caab5f1864a4b551b88e214f4a8d54d1a9a245e29aec5990c4e4d749d5534b8c324d2aad6c6190c8d56ae9089496ab5311c4a8d55a783b20cbaad2c5e91781568e9c6918eab4311c427f849aab3f187c32349218c0e2482acec0d503924592ac3c2532b0d566e2a184ed29c15666299819d03321e241e292f2ab2f072c0cc43778a66218445f860d06ed5656342860d224155262389548ab271a2c3488c40ab0b1824945418183025614343852f0d7a182c91c8a00ab0b17dcac25591841e2a82aa4c4ff2a91563e1078aaaab1b0c1c18182a504c5562e85282491e39562630492beab0f0c2c1825585ab0a060429786870d7a182c91c8a04ab0b0604343852f0d7a181c30592392b0a1a2c4fe859324ca274aac2c52f0d0e1af43059239140d560e88e86a6ab03499454a557f8a5e11cc02e80590941231631388c5233e4eaa987c60b261d55f61078e42aaf34e5ca135577918a467c98c53f7a7ee1f0aabac20f1531552e33c94bba36e17929d4c12d09194c6631386930d81485616c94baa3e349945504e2786aa389a7d2c35526321e6c2454ba996b6051c5d448b19f26)) (q (ReplayFast.packedGroup 6 0x2e560518687040a14e48868b95014547c6051850704092e8e1298ba2a2b705f429443f196fe17dc1f88b7e93070814239817d2b1a00cc4c14b95840a05f491c83032b1a0c1c8ad8b950aae00949b8457383aa062440a43f18ae60fc433c9384975b0fac2c643f1840a028c29c928b0c261a1c0be83f0930714e491c89830a512e8e1de8602970f0314061831c87e3081429c88152b3a07541f84461889a11849c94b818b2617f22b9c205014614245bf40a3840a028c2b982dd23e115ce2b980a29047113ca92457382fa15cc5d640a39046028c3398b55170d0dde0a390168147208c33983770d4a081429c8bd101464432411cb8110462e8a935c29f063949469ad937897030ddc0be830306162df45bd8de11701233630c938d22f10fc61f8819a86ef081446682dd06ee2dfc8f8c1dd0a7222ee0be95ea87e314e435e83f12849028e16e86730cfe081429c817d266614a42ac808d078e0534af380d12b720bc4af58037014615ec2be8f73274a43bc80b903721ba4a44935937686ef22ec1bb4b8785ba19fc102853902fa4ccc2948557170d45d60ee91f09177081429c88bb22e947c629c86c6a2eb08148a9c6790a1a4e12886c6130d792f462aa895e979f077429c925097971ef4a9848cd919a2e8e102853902fa2e8a1bbc37704092eb61028539174757b4ac648cd919a15cc5bf4b9582ea5672411c609040a05f441180252b1928c634a86971835208e29c817d10460c0c183915b0aae15649b848ff8efe1e3a466c2050a72111445dc1dd0d8f14349fe457382fa0c0c189831508af573c102817d2b1a456c01280db078a155c45944458ae6081429c817d102a0754af543dba3464d121bbc539179e4a2a1b2c457088a036a103c53d09390816103820506ee2eaa102c8bb119a14f41bb86c7040a0b6c33c867f07b6081c1b2817d12be14a42a0855f22a604c49858ba3177923361bb83db040e22fc1bb820707b608145de88bb12be150434586ab0a6605f416e88cc917745d4102c20511fe1b1a102c6c7040a22ea4dfcbd1221922ee1bb820707b622ec0be830306162ef43458a31173d22fe2798b90917755ac45bc4ed1a491b1e10395f287b70ddc10383651775081e3638bad0d8e0f6c16e82db0cfe081c29e88bf09ca127424d8131116e22eca9e48bf917e4fea103c9bf040e1b1c78c49bf840e22fe36383db0cfe05f429993330a5215041de8b4f17661a44ac046c787b60b7416d867f06ca1b1c5ca853d117e139424e849b026213e44e189bf2a7922fe1ed86c7172a47c433f93330a820d94ac995f90d5649b445f8bcaa3e31b1c1b28bc8972b1b1c10391f109e62e528f8c3db0d8e081c33f93330a8205f4299959305ba1aac466c8010f6e15c40e595ea8d8f47c49fd83db05b619e433f817d0a66257c294855f0d8e454c09888cd26171394a4c9560919b05f42998529077a257c2a095870a66233498546c78a660f6c8f8895f0abe15842a093cb0d8e4fec27c9596ab7b4584198559782fa14cc33f8529077a0b74af581cb03b215c43d887af0fa2443c97b8253060a0c2c1899181119a036aac3c68b2b031aac3fc87f70fa2443c97b958723011b1e8f886c707b554f61b080348d8f49b436353fba3e2081c29e83db05b619fc1b2923902fa14a42af9153026214f4463930b89fa5582936d5bd0a7a0b7416d867f247205f429485612b8e579c09880d1018a00d40f483c7015a066a8f8c3db22eb19fcafc51538a7a12840ce83e512050f6e1ed8bad22ea164c8a9517587b60d945d851658d461a042d3c5a50b4d4566304836924d9454e1ed91530d1647c28a9c3db176523fe10288fea26b05f41814f1989ee2e3a5e8c7f90fee20043cb87a10f6e3c625d1c68b0d4e22fe3fb8801221e1edc8c085710616072c7c6480b8d16202a1edc8bf040a0f6a5c4d3fb0b5d2d6614580f123350f6e47f83da899b189ca7043db899a0f6c0be830316b257e4185846517122e8c5e6d53d23c12e263458593242a56025acc4ed09e62e3245fc8bf135f05f45ac895e917f23fc0be85332bf20c0c18388150ce256740dd8527117e066c1f486bc899b2e244d78205ab9e05f4266958d060e454c1024b8982fa081c40a959d24712d662b08814935f081c47fc4732bf1232e27e88fe87b7081c5cd8bcb09e655ec5d24207abee0d945d88365226a5814103867f0ce619e433e8b5906ca2f242c988cb17a205f429995f9266614a42a0959d0abe0ef4abb8bc307b6459418282a704a6454c8cf85e5179a2d549b343db9196231c185831322ea036c407915903b21e1c5c4819b06aa023c1ed47cb85b21a5c3e5420786ca232c0be853306060c1c266958d0616454c4d7820582fa0c1c102803306060c54299895f08f2157c294820722b20f2a4d7cbd1135e2e9c0919597261558161b28b7e8d8f14cc0be867f05ba57e499993cb0ac2579c06286c6ac071824200519f8c322ebc8cf85feac03119499955f786ca0ddc5dd55bba3da10f2aaec0f10e6952963b386eca7f71f04a5253bf9c4e1fe29ded55d26f12e965d286aca7330a1c9de52158d22485289ac365173144761708d958d4e2e9688e93de96ab18248904605ab4e036a1b2c3770c0a0d945d54939a7f61f821b2c60506ca2eb23a7c0bd0f5215322b9c02f2b750d96302868302fa14cc2b986a12796) (q (ReplayFast.packedGroup 6 0x26fe3448467137d2eb6a61820490b3018442c897911ee018442c85410cee252242cc20b0a86242c10585430a8219dc42c49ad92162166999885892934ccc41b44b588ce12d2482c5c329c1236603682e520311abe03088d90d5e082c42180d3019e158c4b9894912b2008c00b81390a1e04b47ed46af80c2082c09386af107e1a7c0378023002e24144a2948f027213d40968fb2920b01bc036854311f22eb44db88fda30e229246cc67711b251eca14867701a6009c29783cb0a4523e6038806f0a8612cc25689b7114a08ac85848d980c2034c067806f00da25cc17988d91fea158c9b548d985e6227c030806d00d6005c01288d91dce091c4738fef0456087c2f489b091b325cc0a388e69093194431f4843939e150c4b9483f91b2150c475406180c220fc350867701a6009c94d89071092214a41fc0610d4619dc0698027107e4a6c47e8849108520fe03084fd25364ce41a7836f285a19dc069802711f220fc424c3cb22b5130e279914a80c3082c261806127061504344806d00d6008c00b84f902721aac7858edc8987033c03086a10cf2082c060806d00d62564a40812d09ea3b744838fc3270e44d40f140618d42130c030890712be214a030c4c30d421a8c42480612926130c336867712be14cc95089ad1209524e01180170276033c06081e312030bcc0a0484991fa257c421406189860184485895f10b1018634484e50d561fdc88787ff0db61f343fc87d109860184a9d952f036a152c424895f12014ed627e9498a6d701c403790a1096642a2962cf050b863c6a4c5c03d276a4b12443d36b00f1082e105888692fb14149c1420b841625f42fb898a93131ef43e89345130326249bc497d841617cc4c0897c93130824129827c930326244c089918b221a3493249898bda082e10580d301a218f24c2c2b10655082e4c4820b131626142fa897c930b26442f789812926083c9a049618b22203c40888130f7a1efc36d952284172624105898113221a3435487f7221e1ffc36d87cd0ff21f44a9794af036a01844c2854b8c3e1a34a0a85990bfe567cad1840f0b8e07ccb15420b931201c403780610bd225f44c896292ac625844c2918f0fee443c3ff86db0ff21f443de868b0b2618644cb95af27be568c2ff8647036a152c105962b81e24e62b14c68b00de17a44be806b0b1e447c4c286192b46092c1228f0cac4f0dbc99c4949894a25244ac84e7131558962f193faa0c314dc83053418d264d028e4c6b723914aa605392a88d8f14dc363515b8a66456a8acc53b22b144ce0e49132a763038c9d8417b8a6605ea99cc52f267153ae0888974a9430194a7543fb848e52821fcc3fb0d760fe28e1c5c323865152b11d0370409588616282bf01b5587e3de85b2ac3b0974182561b85424e7ab0ccfc31e3e055480b55278136549ab0bc0d501ae18f2adbc089010e56dab0ac087011a0ffa010c0c901960c74010561381e602b2001c0e300054b4629992d0ac23057c0a98ee4a79714cc9e552db83ba4b6a968d2a10a524b440e180daa9ef0314a7b5503833e066c089937ca7974f2ca2480349e2f42741238f16a4a3540c928481583762052a43c4f919d53e2e7c58ef5290e3b621bac3750801583e35f907ca3071a8c8c1560d8112022c18355b7817e0324adb5605811a5812b05c1c9060549b620e856282f705ec936519da33a149a166c0d9059958261859110a35703548d542cd818e0b32978c02f25e1581e79690b704924332b02c33f0069424e8498f2f048e42e276ed5f31f1e3b740ac8f82abf32c041158d32abef0b1c14155f3abda3bac0af8fe8abdb054c0aa8ef6abcf0bcc11455cf854a0992ae3c5fb04b1567678f90c30492429aacbd4a72705564e154823cab0f57542945581855a1902ab0c68527b94e9607b93a4aa7f0f1c1fb54498a665122a9ed0d521ea1afc87b5449890205eca249531abc614a2a24c533254214941e5817b22714e160bb8524a0eb4e1477d907520d14ff608e8680a74b512432e50d3a1a643c29c2d3a527094fee155823c8917198424553f1a14e42141238f1ea1e72fb43138beaa1a743cc35f90d2a74b092c1228f04975b25742738978971b2eb45c6412f8a7a442401a812f09394e4e05393f0a70b425c83a8f10a6ef016c09c530b8a724a2a518c68b14614b3e0de8562a55314fc96752a18a66148a47bc8f70a8623d2948c09b033549b62408524a4a31a346b951f1aa7e525a8a9c313254140de29c86bc9ee7026c162827e971b2e346594bad89ee2eb21f8c2050a72028c27283f103ba4ff26bbc619229d34a69288996994f4994584444589ee11125d6c4f1194d2e9e6aa84eb1aed2e362758cc087e3028c27288c107e2028c4c1c4f716e115ce27b84f1171911162788d2887e32dfc05184e5040a14e494583f1088a14e433b8679093a126c2b98bac888b13949c243f1840a454c22243eb973213ac5d340a3840a14e4051868707e21af41f586130a0e08140ee853924910fae1028507040a14e434386bd03ba16341f5933887e3028c1f88983040a14e433f91f10936127435282f105b604c41b482dd06c244e41e590e924da190c22d924921de06240c89279080a40dc7b9901726ee03941e8871b0f2610fa936c687221b14e48864b9589be4aa426c498381461a1c5ca8b55130535e6345868f1af1) (ReplayFast.packedGroup 6 0x49549298de5076e0ea4726876b1c915a7e34182f71c2a38c4b1c8dccaafb048c34286830d0e5a7cb5082f7091238c46e68b0b1a86494cabe5685825a5a12b50c6832d3e0bdcb4d569f83ba4b6cb4ed2551b855a6e74783b11b995a6621b83dc8c0b5884302569787461612b4ac0f1056d5a4e17093f2a5771a1c95d8944ad0f07742c351a3a34616b22adc6b90ab6036a528c6872d0e13dc52854df8ef207bc14494dead230a5c1448e8aad1f07bcb46c289046538de27289c71c6e15a42b68ebead170f941bc5689873a3a3ab43c68314cd50f63368671037a06e426e455b8ab650f2b42c6830d0e296ab41c12d14b520d609186b90d0e20d2b40c14b2cff00bc11e52bb8cda19c4036807109bd20d695d883491c7011c471567d872a558aa67d4cf132d487e34d921ea71f166430b938eacf70ac44c052b98d0e4ae2b3cd6370bc959de2f2918b237159d612f8306ace703ec0f1561b8856586ab05c1c32c1559c625f937aac2707d497552e78d0e4b9a944c53d2511012e0259612acdf083c54b566d80b6126a2ffc6190bfd59ae34886a8acd310acb275667a3ae1d0c15b56658226045c29256638c3e1a4c8a74d4b9ae213ac6a55661878e0d3245ac4151169177e19385deacbf037c03c565d834e03bc381565b854e09920b7c25302de0c1463856598b0a040c2c356579e863ce47a29655882a07bc19a91c2aca70cd40f98415238559461078b50a803500406d564f855a18f2a44d48902ca056480b564da5e204ca46cd64d02ca2362b26cf0302b63b82b25c02f02654af629a92bcac9307f49205205a40a0ada2e7c5cf0d01591e14a877cac8b0ce42068382ac871064ad85641877a148ab08c1c702a1238647096111dad1cd60f88734ac7f054c79f563d81060a1c8cd563ba1420b94868563981f606e40f4563783fa0a8c8db5635936e090408e80d5029558ce12080d502a158c614e82d2ac5f56ccb16c1b9033158ae0268138ac5310841a28396ac0b4bd41c195a3801a004c89e559f854248742705559867e578aa9dc417081615ba31ac4170c6954ce032806705d5548e305827c8c47188c2a386c0aa1f04440a754f985560902a6ec1c502a152a63cb951ea92f03a4a548078a91f101421f4bcd89da2f32a40c95709c551fe34686270d814f1e33d85250a520d2caf146c5a78e1b1278cc53325152e665cc84f5176115ce27c8f1887d715cc1f5547b8c32525c5d78c26a85318645e593dea81b187c9a290d70f7a0c2c3f19410a807191ca0685ac930b44444c295a2a6d71864abc8b81079e191a4c2c30b13094d9629d8400a513442424d4b59881206d45ac524b8f9a204a907c1b5061a409a8f0c615261d461e23e84dea1af52bc8e593448a9718643458599231e44448f887f90ffe06d43e887cd0db61714034854aa04f03c4204919a9303164c3e087d5130216ba7ffc6192c120cbc15895a29fb754cc2fe4f8580ba5812785c2892a1d3bb63de87970b660b8424849bf80c6483a4dbd18b047d1d2607882b9087e1e4c3a449ad872e00cc11f498b88264a5a4bcc40709624a5a4a4c0ff00d60724925490581160a8c06d48fd881a0ce41c043e188320f84055801f079523e60d9928891c70cd4244835a91c3057c0ac8f7e91b714bca7c48d982b23fc2468d0a705ca4352429c0e900f1210e2a085708b43091c4c5458f804e214c42188d10b1e1a94179458f89ca082ca6687f7221e1a9406980cf0ac6163c46c850f08e626b22c7c4e50416034c067856311d61a3c038806f0a86538487190a90c2a241447085e50b42163c47188dd0bda18649328ac091b301bc2a188d923c1234642988430d4a034c067856311f2143a421c853108625cc4688023002e236a468c84312e6214c468812d0a162512468c84312e601bc46889671f51234642188530d6625ca421c8d110a6082c03688fd028e210c09385430a16257409686b31f01210e47e814701a6033c2b1820b00da210c179901891fb239c105883f024d2346429820b0046005c09c88d10a16210a468c0d3019e158c09382f311a11b6634a86d923c12346036940311cd214e013820b00da01ac42988d111fa2524277961892931ad44b948fd80da01ac27c961891a3082c46884ef11a2082c429930309ea2512468c8d110a6034c067856300da01ac47e9303128a04b47c18edd019e030403781e9025a0c8c7e494dd1f6523f6105807100da150c776902702aa3e12468c85312f2082c27788d1139e53343fc879728c64c0c4ae48d192f2082c093883f0bde2342429c0d3019e158c011801710a652040999239121523d699988f382fa4d92429c023002e214c09c48d991b242a2429c0d3019e158c47a88f91dda049c239852f0a4a082c03688fd10a623cc0c48fff204d23f677684ed08e614bc292806d204e008c00b813303123ffa47cc473129123d623980d3019e158c1058543129123ce277820a91a3150c4db806f00da23e447e4859841624ac09386a1125e150c489422f845e171a418d01928fe3c82357d0d70b864342030c41503de470a013c20b0d5e13e441880270d5e1a9403080d3019e158c42c806d11a223d41799402804f034c03080cf0ac619dc2978523004e008c00b93332ab20f2a418c0d300c2033c2b1885904161abc33b89bf11e64ccc41849bf8cee26fc4a4c94911e9))))) (q (q (q (ReplayFast.packedGroup 6 0x6e41dc864501e220347a584411faa15942b381e31e9a147c288819cadcf0cd47a156e591fa491625296e51e6206e492256e589625b82b71c4ab2dc30ee47a553a381d601e29c3c4150fba486c1c393871e8e15149d18f4c8e7b0a4c12c873d0c61531e04194c6adbf09141248f371d8e5b76b5596d3876e3d22b55c5c3082a03c432296431d8e0ee49298f4b1e6a0b243c891cf07060e1c19c938709563d1cb558f4cada3170c20a91cf23ae0e0c0099454ac8703c414b824911690f7e1ef9642ad9f06f47a64949881a101c7a38f49011a2522959c28900ce1cfa000c00100164acab55c1a30a3e3ccab12cddf0d794e8e0d0840727460e0c8e78791101a0f34af1851f00623ccc0d5948582963cc29d1cddf06660cd4af18f430a624e8a9e6d2ab1e7d4e1e1468645001a03c42038069237d4e16af18f4ca55706849558f3524c204640a88f33035a3d041918b87270d4aae0d189571e6524de1d48f4507623d0c041829700ce170c20a833523223cd449b8f41076e0e0cb558f48a4ff07c412a45cb8ba2172a263c4f709f234c225ec4c7097a1a0283bd05b1dea05747f24f7982ba058c0b28f78973315cc5cc5071825a27da837c53327093f369c88fcc9fab41bc7ea83d31e9141be1ea83cf1e8d39b6736906f051641c2736c287052241da2c1c0eb24fe523a160c2c705825b041638583077252122c1c2c70d060bbc2c18e31232238547368dff00d605bc25884ad1d223a640de8427279939b69558e6c8b070b0416396c10772160aa7fcdd12d1637522c1c1cb25560b1c2c186872c5653fa2f1c4290bc5496e342925a8bc758942f18033072d53fe35c868305ee493cb668e9724925b1c7214e6d8d0e58aa2c1c2c1058e5b02164c40729fd0b0634182c705ee160c13492ab0d0e0b2416082c72da204ecb668e6d02aa3852736ce6d010e018c92e81b90806512c0f0844d03163a54712831d01d60434b67413b832204eab68c58325561a1c1638e312bd2057cb66569b85c237fa2c1d69b01d6182c2c1803d0d060b1c17b96db01221bc43738079048e3964b61c5ed2d855a6e34182c705ee196c74a4583ada20b1c2c196daa7a301741bc45838b065b44b69826727a21a14401969b25560b2416082c70c865b7cb6e83d52db31a0cb6c56dd81d61a0c34380950dee0bdc9be96dcadbf03ac34286830d0e01741bc83cd012a1bdc17b93772dbb5b343c98155087e3854201925c8b075b4cb4d92ab058e1a0c34382f726fa5b3474a816302aa3a5c2c18e14adb71a0c17b8deaadb30bdc747413b80a604eab45c0570d0a1a1cb4556d7879e523c2fd96d58f1e1dfc1e0568b867e5a2ab69c2c72aa55b4616382732aa71a0caa9569b858e5b44b4d548f879e523ab68d2ab058e1a0caa9868702be4df4b66569b8d060bdc71853cd8d0a0b24305922f2462021c9e652ab8d060b1c17b96d12d36006c011802905925b4c91792ab01d6039c06f8e951c6237ac223819101554aae01180292da648bcb6881111c2a5a6c34295151c8600f416482c72556056471852ab8806190c96081e91bd6159422680911d2a4aac37b56d3ad361a14a8a8e43007a5b440888e15004600a401786870582035c0ac81371c624c140c88e8d1bd646dc06f80911cb21bc412382e523ae53f2b68d69b058e1a0c17b96cd0cb63a540758063021200a435c82c9058205540af8e151c62046492e81b91c4a100c0f0819d04d239b418e96cfa56a3a322c1c1b90b0552163419484ad9b1a0c17b8dfead970ce42d056c7a57605bab4dc01b05920b1cb6352bb8d0a1a0c95d969b09d2360c1078b22a5771a14341868709ce13b495d56c99d2212cc74c56c7a25e5b02b62d1ed087d5b0e12193c505015b0634182f71b994f46019801f27a15afe18381c106015af60968a54a7df467406d4963823e061a4a6c60b27dd251e4a384e909e6258a4a3c94709da2532b5dc4370ae95ae623384e909194766043808923b15ade2839248ab530dbcad44fb59f823e5c7dc8fb52d6b03c439a56b3811a021c1b583f8a33b0334064808d01124672890c61122415ac601c913ead5f158cb56c52d0a515aae3bd965ca47b1fa491e936c8e5f1cbc17156a98c164a2aac1d583284d506620083fd069e0ef4a0c56a7ad4a097cae956a5806a0614ae056a3878a155c29156a18c220afcb108365078a3f4ab4fc2812d0b03dc055548b8d0a522a41ac685106950f61aa9426915714042aa8584805719cc015808b0032021cb0693d11155506e07580e91d0908d60f7824704694aee6a1820f1615379653f820f13d92946ac88baa87bb0f74a0d85b2906b09cc10d455b8d0a1a1c54e820f172105be341816102de0bcc718416f89ca05bc27b92bb09f2058c0b0883502461adcb42925524a603ec6f2969b2d3e2944a1e855b03c20364b50962105055a8634294f4ad3f495434181dd2d420bdc6f583b707525a7674a876b1d215a6e34286871a62083c5804de581f63794b51568582c655f634182f31b9905be0b1816102ae048c34286830d0e5a14abe812d1616350c107969f2d3a07640b7969b064e5a8c6e88dc50436017410f803303ee504c1bc56a3a25e494c0288e46ad3b1ae4b4e819e82df1a1c34186851a862c2c1078de51b9a371419196a3031646c46e0816f1b915a8e34386830d7206740be8c709bcb) (ReplayFast.packedGroup 6 0x571aa64c5c304863ce22efc15b1e950c2607580ef061101ee03d8f450bbe0ea476345df8bbe53228ffc39d1e85177eb94807ba3fe3d2403d8f3900ce068406b80d5080e5b3c79881c5037e071c0dc8f411e663d3479a8295010203bc37e91cf2252190cb9084ab1e96177c7a796e70b7e18fa2efd7310bbd5c8603d8f392d9e3cc40e28f41052a06840df8f33010247fc7a481b91e6a03bc0e38f4d00ce44a432184070dfa473c06b80d52e415cc68ff8f49080e5b3c79881bf1e6602040d0807b1e72019c0dc8f3501de07147a082950dfa473c0e38f4d01ae0354894864307723d2c2559721870e4cbc2df863f1e9d5b861dc8ec6ad9f5c8479a81591d8e5b3cb705721a3fe3d24203807b1e7220340db81bd03763b1c7998f4d1e8203ac25987f0ad9f47fc7a4840700f63ce4258815b1e6a20340db81bb1d8e3ccc7a080eb0fe147fe8ff83b71d8d59c61d18f44acaf0ecc7a551ff87665322319c26723fd178607680e906133cd44068ec680f70c2403d8ec686130c2406a8ddf0c6653247a782412cae1784b38430986125cb479852418bb608f2184c3091e9e177e3198ec686134904061801d225e3b1c2ef8f3506125b3a2efcec702b23cc2184c1f51e6e00f40fe8f3b010607fcb9081a101863cd40db81bb06123d0479f82912e62177c7a480eb2e6710244df573184f62a5ab97c4132e4501ee06a91b7018601eab90c0c301aa46dc00e81f5225e3b1c31997211e9d5cb64068f352e57056cb70524181aa4902b90cf3704965c8479e57278956262c2a887a90eed18ce31994c99e964e240b281b91e6918cea6486331e69532606a8ddf02b23cc4a648f390482595c8db85d9097e462aa64d72702b23cc41d28f4501ce068403181c51e820a640df8f3301021bf48e794c92dcf0eb4b738382a993170cb944633ae4e03540dc81b7037a06ec7988f331e9a3d043198f3f1e7253243f884b32e530e947a25727882e5c9c7a681c727115c9e20a840b1e8a5c961d08f488c67056479a8f3f027e4e2403280d50c66532607480eb1e7a53247a4572389660e1a319c1bb1e820a640de8f4d0d7e105c0db8f330102068406a87030eca5c8c31985bf04815c8e06a864322563cf432283b31e915c8606b80d50ca25c7e2ea863aae3b58dc0418f3aae37099c168571981d626fab8bd12f1d8d5c562148396ae2707140a6570f88463d32b2bd1b7005e053a922c10124b925e6202833707810b264068f3501de0dec1dc83b11e963d0cb2b8979059219144fc8f3c92f3012419a840700d21e448e78979252e0e0c79884a5095616fc7a68243038e3cec04181f10d9e04240a6480d87523d144068f4f2e1e49148c88f30ae231304965570f9e7e25fc79e54838b7e0a8c79d80652dde473c2ed83871e894dbe1518f3b01060a7479e82ab1e9e019414280f10816191438186fb0eca1c4c31886330bf61afc7a38f4d0a3e3ccc9b78172801f06c403282e500121bf438391d7001e08e2004c0090016520a629c64518a54ff608d93fca34b469403c570d9d8e5c2e080970982b23cd2b83c15929095c1625284b324fd4b4e0d981af03523cc479992d31e695c0e3b8911504863d14b80c5bf070d5bfe2698f4ca253102489456fd87463d22b7dd3c104c95be68cb8f36909316fc42456f780d603f406d56f5834e0a2c3be56ef81060a4437e523585120a3c79e92351e7515e620f85790ac55b8e203840508163d147a38f4f0ba658a2b24c0ef00d21014042806b2dc63cf4b2496ef0f221bf40d381a9034a068c7a08f4d1e623ccc08c96f5059247f47a556f58112190c3228f4f259a4a72b71d6e31e9a0ec49c88f4301fa03bc20283b9225e3d2c00d92990f22473c47e8979094a3cc4b79c1c702995b8e1d8939101de10142b5843d0f22473cb7188fcaddf473c47e84a52de606940d196eeade759240348085080a03bc3be878d077203bc2028f4b2de64a62b24c285050e0a241468f3b1e7259247a756e58512101c03480f1085610947a68f47010a5b9479a81a90ad61df43c68407087a5bce1d89390adcb021420380692dca473c37e81b3035e3cc49698f32ad0301a479e80f1049600f403c86e30ee25a0479c82892c863d3c21584251e9a3d1c9d788fd036606bc25296ef9e624d8479956819e7a03c4125803d00f21bac3c986e90e8e1b8c3b896ef0b7e5bc47a7842b084a3d347a388fd09665a0479856f19e7a092c078828d0c8a0ae2b77c40301e2486c7a384251e9e19149c3d38708815bb607d93811d8e092c9c2c03d27454d7e1908f3ea4ff05347984949882625247a65245a48a3ce4144806907720ec47a58f43066a3cfc92991311e6e00dc1db81ef048a3d2420380f112f2043c3b987791e66474c8d0823105ca3d0493f832326be3cea922c80d1e9e0aac2ea823d003a44c2406c615101a3cc492293851e7949161d88f43082a491494b8779234203ec927912f1e6e0074b76829d047a17b48958f3eaddb377c79c82970b8607bc11c8f3f05ca0c9c7a0829f2dd306eca78538581f644bc1d88f43248a105400f83b91e960edc94b8f49239e19140788791087e11041e68fd50ace4e12406d6d31e9e03ec0dc8ddf101a3cf489880192dd20364a7896eb864e3cfab74c06b244e48c479c89371e7520367a78415248a03ec1d88f43066a0e048e78791085e)) (q (ReplayFast.packedGroup 6 0x1764391812104b23cf414e8f3900ce0464799829b1e7607cc2ee808101661ce437d86f91e8a515449b80771d8d1be609082591e7a0a7479c80670bba046479980810166176439c86fb06125bf22ecc1191e66177408485cf8e2605ca12cc2591e7200bc08d811d1bbe08fc2ec85ce84b3096412496df0f023b1a12cc5e10bba0464799808104b23d3420b86f91d8e1c9c3c0c3a91e891c9e2f085c328ba5b7479b46f98bba019c08c8f33010202cc37e91cf0e02468403d86f91e8a170ca2a80132dce0e2237cc5dd02323ccc04080b3137e00fc8ff425984b2102c20a878084b3019c2f085dd024204647998081023a046c05980310e021d1c8d082591e821be4763880d1e6a1ff432296d28df3177403381191e66020405986fd0242036401886f92da23d1237cc4d3072e16fc37c425981b20a9479d81f328aa09647a245dd8242036406281191e66047408d80b30062008c01480b1035e068c0d68f4d1e6a3d0494e880d260a0aa47a78ec71e7a3ce41248259116a3d1212ccddf04b1048608c8f33023a046c0188ddf0e4e58147a28121035e3d3412cc4d30b9a0e5a090c029004601ec39380db02423cd49c092c31e9e491479e86450816096406e80b51e7204647998081256504860908f4725863d3ca8081191e66068c014802300f61c9c06d80dd016a3ce403385dcac0b4b0c7a782590052008c03d872701b6037405a8f3902323ccc05985c3082a5abc79a81a32c095abe06e936d901a22d476347a9817a154e3d4855282434b0c7a784110052008c03d872701b6037405a8f3900ce04647998081023602cc08497411e8a4db40909714a6db4b0c7a78411077a00a4011807b0e4e036c06e80b51e720464799811d016604249b696af1e995d069618f4f016a3ce42e182590052008c03d872701b6037405a8f3902323ccc059840d2c0a068c79a880d0d963b1a9b6c06701024db212cc029004601ec39380db04b23d0405a8f392e823d141d48ec704923cfc79e8321170d5d06014802300f61c9c06d80dd04b23d0405a8f3900ce04647998081016604249618f4f2dbe105479e93051e6a068c0b852c38e4e047408d8ddf0b961902393d2c30e4d5c567a6936d835e02f438b936ca5b3108c7a352c384b23d041848f4925b23b1c07480e71e7a3cd422492c2a5b30c24b694745a5b23cfa393d3cd080602d479c806702323ccc2eec081057b02cc05e8717021205ca12cc1191e66042412c82bd0e2e1774215936d1e99177612c811d0236377c2e5803104b21c6c08c8f33016a3ce4033811b0052008c03d80db0bba0c2c084802f0e2a4ad479d45dd8bba3d34209840f1e8a3d1c42297148bbb17747a284071e921c9c2068f468e4f18ec22c95e28bbb134cb8a42bd84b21c6c08c8f33035a02d479c80670102047408d80b31bbe02f4ba18f4d057a101c2028f451e8e134c2ee9628857b046c12c81191e6606b404080b3016a3ce4033871b017a00a4011807b0806036cba18f4d0e8a1c9c185802f1e92493407f8f3d1d8e092415e86430c7616fc3ba9740ae8710242098781adfa3d1238dc023005201ec06e830901b6107c7a4425982323ccc0d6830b023604240118029005e01ec7a7825901ba0c2406d8f49083610647a28f470e361e043f997418e2a3cea39cc11b0232105c20a84111e9a3d147a381212c5109667a781191e6606b418580b51e72019c040811b0166042401787151e7607cc39c82590bf63d1c0b895018062008c014807b0806102c1e584431e911ce608487390e371c5c0b9471586060992059c0b3050a02d601791b681670a140118029005e01ec79c829705120a3c7a78f3d1e7602cc131922f0c7902ce79c828f1e760a140178265052e3d3c2128f4708523d1419c842b1e9a008c91a8f49051e3cec1448f3d052a3d0405a80b3021200c400d80292b720bf4799936d0e2a1c6c3c190331e86540479b81ef0d9e00f41d88ec6a46b0a5c7a7807b083e48d2b9ac07b0299135e031856709ca1024184807b27125b9c3a744bd8782377c0ff8201097a0ea476384792316135c9c456d5881610bc7a38fd52e6a17ec19b96d4878300cc1cb96292e2a100c2138f471e9e3d341e08f3903fa3cec2fd83a507520e747a58ec71e864e442b383372daa201a1e0c4271e9a100c1e0573f835244a21e0c3a507520e747a58ec71e864e442b38337007e201ca26878f048e1dfc79b83c103ee5cf62fd8f3aae77102c14c86fcae733d040da81a71e9a3cd40808f4103623cc40d68f330232069c79a807b064e05342aa81e88e6710542e1838284ab1b8c39982548c670a6c31957378492214aa64c5bf29915cd6184842f1e8e3f54202843cae630ab4b94c07b2a1b0c8418e51dd854247729d0c1651e6a4e8479c82572dbe3cf29d0c335082a16fc1c191cf00d213949d08f3d01d2092c79b9389232e3d04b1b92ab2dde3cea9d0c1651e6a01ec6ef829d2a19095e4068ec7020a01ec6ef8f3904ae091c79f8f3727420c9cb91c2750b0207a212bc65b1e7216fc79f912b05363cec12b96530bf63d0c1ef8f46ae435c840da81a91e823cd49af829f00f6377ca785721882a0a4c04197232e42170ca8c8f38ae43020c149841500d20c24381877b00f65c82b91c06906121c0c3bd807b0b7e5c86b9183871e625b9e2528150ad9f1fcc79d55c78526) (q (ReplayFast.packedGroup 6 0x564b958ec6801f0484798801b04423cf40078f3502b24514763400f82e205240048f4d0046088479e807502423cc405a8f3902f202cc1d38f450b86003c7a08029101a4e7c19281011d8e108c16682d3265e091c7a386430ef23cdc3d582672e7a18c20b8c14900123d341d38f45016a3ce42e1817900ea048479880b302e206949b68f3484430e9c7a280b51e72170c0048f4d029205e403a81211e6202cc01180292dbe05c40d28f35101a4b8c76396431e91052603a80b51e7200247a680131e66048479880b30212147c7a38085029208847a782ad1e8206c491042218292004c79980091e9a147c7a38075016a3ce41d38f4502423cc405985c3001e0f0c7a085fb054a3cea0a4c0d900ea00247a681211e62042405883090bc23d2479e924505420a6c0a48f4f1e761c143bf82bc80eb02d479c80091e9a0e9c7a28075061217840bc8f491e7a036492282a105363d3c79d85c3288252d415e4075874e3d140908f3109623d2c25280b51e7200247a68023005201d40d281b11e6a3d04406857b04b23b1c7a7822125c63d24b218f3d273e0c94a25422181b24b2a03ac1211e62051c03a8f41074e3d140908f3109623d2c25280091e9a008c014807b044208dc7a78265085615e412c929d047221241dc810680eb0e9c7a281211e6212c47a580b51e72019405982e50442099437e86fb0dce475c11c837d00ea1ff4b704075816a3ce40908f3100ca042411286cd00ea5b8211cc1211e6202cc03286fd23ae473c05a8f39074e08e47a24237816a3ce41d38f4502423cc403280b30b864a540048f4d002608dc799422180123d340098f33044208de04291fe8443088479e80c5016a3ce40908f3100ca02cc00d86fd23ae08dc7a782a71e76173491b4237874e3d1405985c32dbe08da110c0b51e720e9c7a281211e62019405982a105363d3c79d85c301060884a2040b580123d3405a82a31e760aac7a7808301660a7479e85e102423cc403282a91e8206c43818783057b004c79983a71e8a147c3f98f4684b310ac9654179804600a403d80dd0612036c20e8f48801300bc0048f3923723d040048f390df23cf42f081211e6206cc1d38f45096600bc11f9483236d00260908f3100120b9418b8f408013096479e83a71e8a05e47a785c3057a048479881b3096602cc08485d700121c1a18bc2591e7a0e9c7a281791e9e170c15e807b2a1a3cfa15ec3a71e8a0484798810905360a7c79d8f4105ca1c2447c417984b23cf40908f3103660e9c7a284b300263ccc059810900f60a8438d82650e0e0af41728f351e820c94080831702f20782132c0131e6600bc04182651e750af612c8f3d05421c6c0908f3103660e9c7a284b301660424383963f05ca5cc47a0425982423cc412c972d1d8d09662f081211e6206cc1d38f450966004c79980b3005e09240b885c31e9e09640418f3b054e09960c2826484b3048479880b303663cfc1d38f4509660424383815927120b9479a8f410646482a0b8d2f52b460e22009c1711e8200a40098f3d04b2008c03d85e1247a036c09083a71e8a3cc415e84071292177215ec0131e7a17840908f310356020403282bc82e3004c79e81711e72048479882e50e4d004e0098f4f02423cc4011802900f60a8438d8739247b004c7a781211e6206ac04083a71e8a01940598403084a10ac3818f471e9a1dec19c84b307011c9e12c85e125be0e9c7a281211e62008c014807b0806101c06d87199e9203fc2eed3810e3109660098f4f02e23ce40908f310356042415682a71e823cec2ee8172802705c479c81211e6206ac04083a71e8a02cc2e184150026096479e85e10e4e4b0c76382e525663d0212cc013074e3d140b88f3902423cc40d5810905360a7c79d8f4105ca09643f64013874e3d140b88f390b8604847988109004600a403d801301ba0c2406d8f49083a10647a6923d1e8d004e1d38f45082a05c479c85c302423cc40d5808100ca02cc380870323421dec96194ef1e7a5b7ca2a8013028e0e22a77c1211e6205c479c92c31e7e0b94b948f40a98f486c7a352c3874e3d1420a81211e6206ac059808100ca1c0c3bd8701234205c479c85c304714a56380870323421dec11cd2950471175e1d38f4502423cc40848023005201ec06e830901b63d2420e84191e9a175c7a34171805e05c496185e129de3cf2961c171298e540415492c31e8154060b8967ea98f0e9c7a2802f082a4fec7a741718baa05c296fc1211e6202040d580b300ca4b7a961c1211e6202040d581090166019437d8713254505c61d38f451e9e10540908f310356020403280b302121be479e85e102e14ace14f82a51e7a3cec2f08249298d4a7e20585d31e9d49160908f31004600a403d929f020a3d0491382e51e7147fe28f8f468ffb1ff403c493784925cdc3fec0050461177e2609388874f048479883a71d8e0e949c443a7901a0e9c2ef8f348e131c24a20473981b65bdcb864719ae123b1a37cc29d0169177638c873b03e64a9a12bc1e91e69048609082571e9e0aac79c82a71e7607cc08c8f33055a3d042ee810902e61c642ecc73b254d1736124971684b3173c39142578bba048408c8f330102047408d80b31bbe096479e829b053a3cec79c85d90df224dc76382570b9a3d1212bcf3900ce105437d830901ce3d2412b8f348df3) (ReplayFast.packedGroup 6 0x20c147877523ae4684166825701b6100c21387011e9a104695594451e61095e79d808d112a095c7a342cd9e76020c18481a31d8e018c150829f1e9e3d04b9c973a84af174c10ecf4f0bf622620b8c0b31e923cf4030807103463b1c03d923109ae087421086431e863d1c090c03f0b0502ce79e83a300c305c403081a31d8e0ecc059406182e2196c03096311e7101867a281710cb60eac7a18335016a3d3c20a810f03463b1c031838300c2473c3a2825705a63d0479a829b01ce048212bc1710cb6068c763807b1bbe091c16797231e6d018620a91c300c207cc79b86331e7505c61668f45021e068c763807b1e920c2420384111e8e486c8e7879102e23cec0459231244e3ce412b86f90c86194421f8f4f27220a5c382821d048e3cda12bc06d1e62068c76382570da60a543844257834a06c412b41719e8a043c0d18ec71e9210447a3857902e23ce414785d90da61c6e9e68f3082e33d1408781a31d8e3d242088f4724361dcc3bf82cd00f605c43f98f4e8af310447a38f451e920b3403d85791e720a74934942e8af3043c0d18ec724361dcc8e981f323ea571c7a744119e8a3d2420381a31d8e0c24166810f00c6002403d808d244e3ce420885790df23cec16991f51e7e0a7c7a78f412e725bbc8e791d7070e1fb4252870785ca49fa37cc07b298248c22ecc40703463b1c18480631e7e0c847a0973905ca5bbc8eb94408af3068c2bc8ec689af0a6cb8d4411859a01ec04692271e723d247a281a31d8e19447a782970e0a091c79b8411058e4a0c8b044118ca23d3c7a486571bbe1af40d18ec7052e1c141238f3707163cecb9085111e990e2e14d9472859b3d1408780d909ae1aec166841123ea48241698f4f1e92190c1c596c31e710e2e20181a31d8e0a5c38282471e6e099c79d972103e60e2a208c2cd0806043c0d18ec70bb23ce4b758f3501ce1c1c7a484111e9e10ac21286f91e9a3d1c8e7808521fe1c269af8f408823068c76382970e0a091c79b8f3f04ce0c8479d97392e421b4c208470783463b1cb758f3501ce100c06c80d3019a018c004807b016a493420c92351e9e3d347a381a9010a1bf48e793b30fd2129493f470583463b1c18488b48df3068c76380b5084a531c7a445d9859a1aec2ebd6370fce0a02166c1a31d8e0b342bcc00900f63cfc193826489af03646ef94d9080603640d18ec700c6589432b94f304d609d479d8f37010607c479f912b06423cd47a080e7034e0a442ec870087171cf47a685fb25b1095e2bc8f40821f175c79c810f23ea3d3c2e182571e890996b838f3484af175c79c810f23ea3d3c14b807b00e20e8c1d2839d1e923d0c26b923104ae3cec7a680830781095e03d807124623cec0d18ec71e9616fc12b82652c51095e7a4807b2daa15942b68256821f175c79c810f0ca20e2a26bc42708423d347a380850781043e2eb8f39021e4a941c5cf4f0b863d140d18ec7074a02ce7a581650165043e2eb8f390b7e068c763806300f60afc37c8f4906121c147a28071073a3d0c01f838b1e76020c14781f307823d3421380db011200b40468f33072e3d1c2698405066e043c79843c1874a3d2c0d18ec725a6135a1c5c39d00e2068c004807b04ce48c402f838b07220f0489c47058bae3ce42df85c30c6e3d3a109c24703de00f49d182130e3e1ba237cc0b51e9e170cb3845d78b7e546211ac2350b9b00f48d24579864a3cd2028c051225d0e26b7f8f30867b00d419e834507123d0a25ec28d0df91046b878f468713523c7a341a3901a3cd40d1972b1e61068eb6983a7101a3cd41c481a903463d3479984d31e8a59248ff43a780125cd21c4c78107120ec47a14389880e203479a830900120cd41d391fd1e9a15ac1c443a7866a203479a840706123d2c2b68389901a3cd4004807b029a12941c087770e3a07421bec40724f50b267a28f3907123cdc1be8f4f2c860b247634389851201a41848403001201ecb558f4f084a10ac7a38f4d010a0ce496986fd239e5c141c0437d8562036403d96e52d023b1a18bcf4f08563d340f680690612100c0fe8f3b25a64e6215ec4bd248108dea8c83a5084e3cf411b839704cb134c9c4423986120aa415182ab1e823cec7a781b101065cea11bc30900660ccc19e83451e863d1c202824327f63cec7a786452dad0896004807b094a12c493f42218012476c9c44179801201ec0a593888003092414485e100c616fc000929f0ef9052614685e12a263ce4b6f88b482433cec0d396ee816b595c0908f3d076e3b1c05a841f00f620340818ec70292092479c817185561754a1741498bc2193c20f814902f23cec37181711e720aacb8f4179901a3b1c03c803f07563d0a0b8c00923661dd491b85bf24c23cc417292871e8105264068ec70206107c04582a724ba0ecc9c44121876e3b1c1d98f4b1e7e25fc05ac1651e6902ceb758f3480eb1d9cb67833908221dc4a648382802706a49d7400f820a4772004c3a71e8a004c7998009082610348ff8f4c801300240b88f34801308840a4800f1e9e09940048f4d02f201d405a8f39074e3d140908f3100ca02cc0118029101a586c7638f3d251a08943bc877b23421bac0a18936844b0e9c7a280091e9a01d40098f3311fa47fa110c00f1e9e02d479c80091e9a008c01481711e6a2034b0d8ec704923cf20b8c1211e62)))) (q (q (ReplayFast.packedGroup 6 0x8120b8c611272505260139596817710240da877c81730ab49d3407b826e3e2a005c0ed0979002607792ae800b184429884008003001479881a31d8e5c24004800102023cf41438f3b051a3d3c1448f3901760014798800b1e8a01ec3719703094a08942598f4b04b23d3203dc00102023cf4004828b1e820a2479c96ed2df1002e00482871e760a347a78289222a3ce2004c00900f610247a6800b1e8a00140d18ec70bbe5b8a03dc0051e621c64000400b800a3cc400081a3080e1772004c009000a3cc40d18ec702b23cfc93a8f3480130014798800103463b1c004970b1e79002600080dd03463b1c03180051e623d040d880090dfa475c3be86e300163ce417289368017068c763800b007a3cdc0fa8001018a46da005c0051e623d040d881a31d8e018c00080dd00121df437180c52a4202e479b40099e8200147988001018a03040048083010a002c79d8f4702923cdc0fb8f851e8605c403d86e3236605e4a908f3882f30b941184171800203140d18ec7049246dc79c407b8002068c763800900f6043c9c08264829300147988f4103463b1c125971d1e720b9443340b983463b1c125800101ba01e205ac50505ed01d62b5855080c3462c11d4005801201ec0a54001800a3d140008061084e4b4c7a64061800202e47a480051e8a01c403a8f3900c2068c763807b02923cc40d881ab03663d047998f4d26e2022494e8f3b1e9e191405a880882930e9c00080051e8a068c76381491e6206cc2ef8f4c829305247a080051e8a068c76384c90441052600080051e8a06c40da8388800302e47a48001000a3d14038806100ea3ce414481a31d8e09242f0800900f6052479d81711e8600fc08789bf0dc6021400591b31e8e08c42109371082105c6002839d1e890526000806100ea3ce414481a31d8e178403180830dfa068c763806100ea3ce412480b91e921b9c0878f43000a3d141cd8178821f00fc9d140b9800a59c2000c1a31d8e043c9c480051e8a00047a684092e4900060028f45073613047a1972503463b1c01f80b9000a3d1403080751e72092420293a31e8e1b8c0009628821f00147a2800900f6053426997431e9902d6004807b02865212002c0051e92043c05a8f4e821f068c763806100ea3ce414482490bc222d2002c37b00c201d479c828903463b1c12485e100f6590c16484071e9e1b2c2df810f1e76022c15380db00da3cc40a4881700c61bf44df928d23ae00140a38230829306c40a48f40821f01d479c81a31d8e01841248289080e178436585bf2c863d3c1bd82c9021e56047a041499bbe06ac0d98f331e9a4a4c32685130d79043e03a8f3903e6020c20381a31d8e018414482490bc2018c004807b021e1bf494691d7094a1c1c118410f83621c6a03ac10f05563d3c03080751e92191420582a31e76020c1548f41050a032c03785e103463b1c004807b043a3cdc0fa814902e23d1411c8f4d046e16fc1ca814d1e6206c49b7423983463b1c0318009036a5ccc3be80370f1a0cf20b8c1710b7e544a0b8c645047a095a0a4c061021e0a141518f3b00ea3d2404182391e8a05c40a4423983463b1c2ed83c1046e3d320a4cf4303463b1c03085e1021e0a141518f3b043a3cdc03a8f49066a544c0d18ec700c6002403d85bf0fba052c8e782391e6101d608782a31e760aac7a7828500c217840d18ec7043a3cdc03a8f3f07460ecc1d58f451e963d0c9d0814880eb0a8c79d808305523d041558f4f050a17840d18ec707460eac7a28f43082a00fc03c89bf0dc606d40d680751e9a47fc799421d807a092c0f8825500f105c60d18ec704963cdc0fa9368821f01bc03081a31d8e01ec0878f4923823d1c10e8f45057205c210ec10f2df905c60878f4900de01ec0b88f4d083a241406d8f3b016a08720b8c40d010a043c7a480610bc2068c76380b51e9e0a3496986d1137e16fc01e93bb1e6d043e03081a31d8e05c47a2810f0b7e17547a7828d0c8a08f412b82b98496548479b42578bc2068c76393a3000e1f743bc8747057108f6322840703463b1c2f086e30dd61dc43c99386821f05c47a280610562068c763807b27763cdc01e824b27461ba43a396f1047a0c5ca1740b3850e0ae2030cf3d00c202cc7a4810f1e720a740b8c5db0579043e0598f491e7a0184038807b059a043c20584051e9e3d1c150808d01b5043e1668f3f1e7a0184038807b021e3d3c15091f501b620a419095be821f3cf408781711e760a3c0598f490612068c76380630716020c37e91d728820b340308071001201ec12b8f47011a036c14f84119e820b94a42425782e23cec14780b31e920c240d18ec700c60e2c0f9825687170b340b88f3b03e63cfc79e806100e2043c03d80b92e720a7c19080db23ea0b4c0468f4f0c863d1c2fd873c859b05c479d81f3051e068c7638f3f01663d241848f3d00c2018c2018427084210a47a68f471e9e095c95581b31e61095e04187010e76571a0b8c1a31d8e05c479f82471e6e02cc7a483091e7a0184038806300f648c426b838b084e10842148643064e0c847a68f471e9e3cd47a08085052e069c894417181663d241848f3d00c201c4087807b1e7e095c91881710806109c21084291e6e3d347a38f4f03de0214a2b82972342104489e42579e7e02cc7a483091e7a0184038810f03463b1c031807b1e76) (ReplayFast.packedGroup 6 0x247a42cc0b500e201bc42c890f12263cf68409069125f170c84449138be64264436490f802e00949af485991a602d4060886d045617cc8fa946728d920ae30b86468b3b01bc0359606816b02d4497459b8b36167205ad38f105621649c680b5122521662c7807100da4e0ca5b8541294e3cf442c482b90564e3c48782f69233092c784490f8c86034c068807100da17bc286891f0c7e4e44349861f1226441481484b3123120ae9c784e52722244c487882a923317d448c8f3710d94e46038806d270652dc2a08f3d125617bc2fa886d123e3ce448c4f3d9e7a550448f4f3d80e201bc79e9562921f4e3c9c8890f09e224aa487c53909ca17bc2c2891f085e13ac48785f512321fb41a79338a72313949c7854109e224ac2f7891f2a5e203c3de84eb121e4ce42fa834f087624629c7c9270bee0bda9c6c4a50b1d4e2629a96b6a52307649485221854a48829c3c53d09454e0630b85fd8bfa191a9bfc3d101294dbe044940aa6db1ae42c24f67a6da3dc40788f66a6db038c07290c0a6d303ec1984f5980fe02147ac535f8be6087a009c56b00254d2620a8386a65f17ec4bc52098d1e4822994c40507a210f48f6d1ed01254c8628385350945474619a91d0a63b12c490351d180d210548e853138956404a384c68f0e114bfe3408481890211fc01a52f5a1ee191486151b5809e44bc06291b527750ae630882b8a5db13a42798b0ea5d342f42589004a203101c205840522010106020937ea5bf102c3228440a5b304448f3814ca5a716340de8584862f1e5c18b52d18d1a4e3a961c055043d4ace6c08d670a8636a2957c15d208d4aae03c91a1007600021ecc3d91b1d486621283caa40f477497492c68f6b022c3da496381024862009c40501de004c90342fb83820bec4b145fd879e17f2952d42b25fe572a94fc32f13e54a5623c84dc98a7102c629529386be4512946c083050e1bf249bc939126d121e1aa848707114a1e1fe932907ed240e1668902a5070edc200527f886e192a93dd0852186091485352758b32487a934c12327c93b3e0ad8ecea4bb04b452e525181d21cd2925c1ad0356407a922c47113554906169827aa47b443c9d5523789ee521a148c2950522425291ac0272931489e1db865ca44319e4339867f2df5482e08d9712830f061c29452098d221a2c60e43df8a5e0f7a47cc69311f147fe34a956c87c303e41f05169805e45a21f8c5ab07e1028e2d580a2800706b40014979879e25e279ac5351e69104629b8410a3bb101c94b51d384d2570a8e2c4272e21470e29696a2a34b0b1ca9151a18072597a4c5c42521f900b6255898a803300b400c513d8d4a44f28c5c60b2bed15e60c88578a2ef11e49685169803651228a4d4bf0d7900860ab95ec8033006401051458a6254fa89ec68b24a144e610d821f03ee4f9a895c0f525d944a602c9176a22b04cc09b805b267143fe29b858ca0ef038c8e28090a0df06d435f93e2a0cb0dac1fb505f876e0ec44c950418552090281dc35509e64eb2634cc690d5940e623393209e9f150491c4bc18b222f04aa28388975b14cc5d64f4d8a8651da7a5c60b25713d2689082048ed35bec13d459d8b2216743b4433d828e0cf27a3c5ab0bf13d1630582c70e0a57da7a1c61f0fe53d0628588c09e7f1acc82c4255837a095279ec61523e13cee28e84de9e731a4c79bc61f12c254ba79ac50909393cce29c934926693cc69c686a89e4b14e48b44ef38a0e589a763c60f137537b629c968687bf4ce41ef931c9bbf14d49894d5f8c3e348e2c8921e86ef13c41bb4399873226aa5e5c355229255142d64a599bda148a4bfc52d0b09252629b956e927324e46d786271b6524e630c861f1b5924de6d88db90c2e36da482d05f2036056479148f98b32189c2e348998352069c40548958ac241ba424c45b0a1d203627b8d2e90131644a97924b27d51ff630c8bcb284d1fce49c86468fdb187c11c43998b0a0e642c347e9820207a23f3c4df02222e523d5c14705d51e0eb1b878184820aa41804777a0863fd40ac8f048e8b16441c4473989ea1ce239ec7e50f7e487a39dc75505c51ce654e87390bea17bc5c88b931696164434d822b041e547416c87bb0f8a1d5c3aa82eb02ae0b8a39cc56517311c9e1bd84de8e3f101c21f471b89f245e238cc12d17211c262768d948e0f13b4a6647058436087c30591fa8df313149b046d3855a0724299819b0da305f418f46cb88565602333c533033519362ea94f8830f061c0e18522815f03d405746338c324de2207c40f077d17869d184072939177e0cd80530331177602c80550339176692b95810601160e30592e68af303d42a8c0530155135e0be947520ca066a25ec55920dd1046336912c87830f042088ef3048e4102208c24b048a3bc21e0d03b1dde092481c43a7886e191a1c5c7bd0e9a199c2d7438986aa16b219ec6ad02ce1c3c40043178cc21232184c61105050b36018801f02650b260968a5884cb53b413284f709f2348a15ec08d08464e72132d4ed04ca357a15cc44f03d50996a7684f51a59096680a8fc102aa3c7212bd61904ae3e040b18ee684af05740ab8ed884ab44ec2b1423d858e0caa11dcf2d1e5e1afc79242398b22500a11bd48920ed08c630785bc844b0d3c1de92a8844313a48a441f3a666456cb0595d4834707242b141798c22)) (q (ReplayFast.packedGroup 6 0x46c8ed41499c4e54d20a0c8f322b5049e33f915a81a705f418240c18a5a161a05ac7eb074d01c600b88612666097c240406d8af206440998137022e1d7a035c1f1012247ac9534027864a5ba2012c1110299008e9fe814c802f0304013807100da034c28186a12706137c2a08465002e17bc4328893114a17dc2fa889d111e54bc2c887cb1021005e09380b501a6005c0138023122a04e40608503004a01b403585ef0bea253c4ca812d041e3b4c7bd815d1f41049e05a80d3004e030428193830a8216fc11588eb0bee17d434988e51e6e52b205ac0d3002e02d40138023122a04e4060850300da01ac9c98ef929b657ca069c12701a6030429a80b5002e008c0a0813303ba22a20a0c0d3024e4c0a069c127004e030401180170272034c77c814109d617bc9c8414192ce009a069c017016a008c09c812701820094036806b1dba034c0ee94331f0620bca37412790da009a060c027024e15044be858e804b009c00b8025292101be19a835a804f01bc2c7806f004e008c00b8923027101be01394bf0246030444f806f028221ec29a85070292072c35e88650cae4e74440820b89e20cf20a4c0c1028221ec05a889f2712227444b8fff114905060138023002e120c09c4027816a009c179814103ba0522013c2f30416030444f858f00de13e406984fd10f601c4036814103962194348912709861fe42a08797004e138c23293a881a702d4036806b04ae0c9c76e406f80de0ecc0a480d30182227c05a81dd1bda0cbc2a0830b298a22920a4c0c1103d033e2a08fd880df01bc060886480df033c060807100d61a4435487f90f0e207c03783bb069e0524342836b0b6a16e42f98873113a217c35e82830a72023cb4c820a829301ac03883bb069e1a4435487f90f7a223ca13889681a705242c740d1a1c2429c2e190f680df247c06080cf0d221aa43fc87970e9a01c4037806d00d6008c00b881710f6034409c82f3025a09647df8f811f7a3ee476c8fa92aaa101c0a1804901e20a244df40d189ca0d3ca5840cf913e030617980d1004e034c06780c10046005c2c793b50272050429981e28b3b42447968247216d034e06980d1004e4ed42c743c1848a371a15ccef51e4215ac78e40d381a2524c06883c10e36034c15c81cb0416257c2a088d711ce20fc47542b981a2163a069c0d10b1e034c38d83c10396034410589cf0d222574af084c281a71c6c1e081cb01a2082c421895909ea034c4af8697041615042b889b902fa1ebc185910f06061b04339867d0572272ca6188c681a7082c05a80d3019e143c2b18973104a150c193859c9087034410583c1224e13e440087b7108622f42c748438396210c10548bd92be1c6a41fc68b09851c6e48383c10396034410584f9107e257438d88010f6e15c441f88dd12b920fe068820b120e0f040e5807100da2384475868b0986150445e883e91c3034410589070782072c34884c311ba242a36fc143036a1b7a46ec0d10a8201c403688f7117b11e401384e2904b256410584f5139e034c067850f0ac625cc2a190f48783008c00b813912010866306906481a302d4037806b01a20864163860b257a22f441291490d7a20bca1981dd078122f605a85f30182005c29c853701563d1210cc52d01a2005c01282f30432243c2f98657117a390c35e482f80de01ac41788dd1daa091476b48dd848e092c7d348d58a0e4c0a454cf290b190f061e0806f00da01ac47088a91c2209246df48a982b2054c6de4859935620de1d5858c904b005c01292e12919034606888e7104a20dc46e80b503ba01b403588a905e6050411b94bf09ca141c89086ad11ae4efc46a48378a721a1435e860f115120c63428ec6905f01bc0358f931da609247ca448f9f4e3b5c1238f9481a30bcc06842b980e201bc30a861f2ac626c2068c0d1018201bc036806b271e1404283882f091e25cc0a38ff51dce092412390051fde0b4413983b3075a0ae47aa901520220f544a0482f8046005c2bd81390281123e272910b0a0e140405a80d1018201bc036806b091e051c7fa8ee70492091c1d983ad200a3fbca92901520220b4413982b91eaa0f54417448f90021c3c3fc87970aca01c40368945274220c441b848f20260b9442c4837828640640d48166906302d4036806b02463e2c0ee8836891f159405a806d00d6008c00b848f1f8a4e644184859816a51c442c832528d54e86038806f00da01ac7fa90a11e0a42a40a18155091f104c247539d8a6a56a4a5985f8a71f02d400b806d00d6095c011938f046d4e660ee8134a723253c4a2939111ad4e4e0378ef91f654e4605a806f00da008c00b81471ffa3be49c7806f00da01ac0a394951dc54e3e0ee8132903714bc40d538dabf63eea9afcee3048a3b8291ac2471fe544168d986e32e6d123e2a687a7239e4a5c1c08469091d40760568196925f183c95c492b8d1a185c7984309814e0c22493c60f2615248e27e9234923f13f4283858e91a3234480b449989324dda489c92f21012166038806f00da2162469c69f0d6921b6282850d0b1d2166b1d901c816b216405a80d1018201bc0358017004a234c49585f510da0b4c10f907491a7244c48f886d22fa1ffc3e688d310b2249cafa8922a1331a44798491390b203440608017004a17a443682d3043e02d4487c06f00d641d242cc8590bda) (q (ReplayFast.packedGroup 6 0x4c049ef9427009213362c987570d220b6490a92652a66167c56f416d82da2b9465d8ccd198e08be107870882db1a4435388010f6e166416c92a5099a452c2ba86df02da32e42a18cd482db1a4435388010e1e08bcb4980eb02d94a9657092651989133634881cf039a08bc65c8cd50a861332117c7f90f7a4f7ca1380490fa24c043ff87cd045e16643fb820f0bce08344358adf08de11b41bf91ae9bc32fac5f7942b0c2e4a943ff82530db6503c13e48cd8c3223346f095af16b32d6432347998d221a9c3fc87d10f2e1d342418a3b05b204b41718799189e08249d4834f12be14cc23c889517a205f48ad86650b1e578caa895b2a7fb185c1d3538f839e466a6cacd950b26560c104834f0b1d4b260a893612a1e58b280ec15126c2543c06181b92039416e36e8caa8c574b24658462986ee0544a8781b920b50dfe2cc862906fe1712117c5990c5608ba3f5c7eb04be516a971d38f13e505fe014817ea45f14b491742cb8c120b2a038d40700e1198627986608f9714fc3e5404181ca010296fc0f125bd01d62048074a53303bc94c4495892a4b8a8c6c533231945a601891689eb302047ac522185f2488224bc193092e04da443c063110d135e29984d6843b0a1c10e4c53851a314a9fbc0e5294145b607696f4801306a40044075835201d26a5c4132e4d08d6123823491e756fc47948b5a2da352a14bc29711694a6620392989747092478548f7ab7e23da470d5bf11c1163e2c78ba325514fbe30592bca7c7016c1bc53cd9132002a9e5c09d29cd167e237859ea77f141c79953bb8a0e11dc1bb53b592ae0c12391c20516c91b5653c8a7f0d9b18648ff459f8eae051c8b782eb03de0a5411987230d9a167c23686d4871f16941c7835f08fe59828b2c0c322c94ece1bb8cbea64b26f4980899ca5931b7465f43df8aaa4b241ef9325079511de0a7950f08ee54129d7c15129ba06e419653ad89e213dc69540a58a62184420083f7014a027c1e2889f11ed4e9e30c8d9ea71314d49c453a3883e18f29d0c289292d4e7e0c1939f0a4e19fcb05539f830614a20bfc03100362384449825d02fe036a9cec1810a4d22deab588b6a73313dc65653939a9a13cc6c653918a7a4e229c7c20516b94e26351839509fa11c43f388ca88f700c423d8b94a70730a42798c10921f031406180c703b20c7c487522f83ae48ba837c41720dd4de602c8034994b0d5465243998aaa0e628e0d1c104f9458e07a827e9207240c8b19302a57f184495f537185e64cd2481c1850a6a11cc46d85290aae240a9b7d617063d1e661708798a64f0444b7953259362162a98fc61921ed4c5e5b3820513fd4c16501820516d54bfe8f7858d08ba484a979c6ab0ff21e5c3a6953905c54bb658484e916294b8e08b9376a54f10dc57a529d88f2456a944c0d5249b030c168524586022a5a918c0c501b2118a889d2ed222548be2ac8588a3d713cc2748cf6a387031405551c18a2a09fa82dcf1f1f86057c82d51ab88b2111c06d44cd99aa333465c8ccf09e213328bbc4f109ee34928b6c4f709e2349a097c361025d45960e9853302ee507244ac4791129458e86d8132a2c3061c0898528a2a7030caf25149a39e5bba340c68708e61a02894c44b08be036a893c5230d721a0245bc8b71a61444e57f84ed1601442e2b181c30a51442680a81591e3943fe13e92c304fd439e16091aaa1b759b424e480d89e2203286cc1c901b541961de915aa02314b42c685870ab2205a7f0c5570a46470ca9283c92ae13f6629e88ca9f7b0a2c05d491588f624527d3d2f521dd3e5644f88e09f0b1854b044f6f8eae575a1ccc4710a6a0e627b6c34f09f713ec9224399a7ca13ec1cc4f55ac22405a7a2c45521fd3cde29c81dd23764cd4114935303920704a9289490336177c9924f3385e6247a794c0a70a7e066a36cc1470db10d6e30c835a923f07749ea891f1bd9240e48195e285970b2c8b64ef981ea0cba77acf4b04093b5e21b90148f9f1eec3e793789c4f1aec14149cfacca44524e5c1b902a126c606380d703c1128e29e84a3033e015c16a499591b2265481f815d1fc1265646c8eee92fb25f44ca83d1079e3db24cad0d907aa3dba4becf7121ce0f4c86d4973a00a3fbc1258ee692cf4c942c6495d85e646ea4acc0f705a5253e4ab962e8f6b0704ae240a981520fe200bc0170f69251600b936e9283005c97f4481802e1202491c0172251247e00b8f32857b005c15e45a7802e169a48ac01722c9243e00b91629217005c8e04907802e3e12007c017001d02e600b80b89203005cb504605802e181247bc0172d4d23ce00b96a491d7005c9f748e7802e4c7a472c0172511238600b95d291bb005ca0048d7802e5882463c0172c3522f600b93ca914b005c8bb489f802e454a097c017025d0d9600b836488c3005c2304443802e110a44ec0172b79225e00b95b89127005cae04373802e0dca447c0172845220600b923090f7005c9cf4873802e4dc2436c0172609219600b922e90bf005c9794843802e4c5a41fc01725c520be00b929c904b005c926481f802e458206dc01701b5205e00b9112806b005c01a47eb802e44223e5d12d07e10f6e2c8869907b51d7e33283888e371844945466186aa40ec32f866127ee16b22dcce27264d052627b81488b1f1844053828086b71b6cb3d8648867b) (ReplayFast.packedGroup 6 0xfda8f2c6910b714756a9d854729c1262698c86271312203a8c1c60908a20da49b2514bad6a19228a2c3552a8e0e2225ec4bd01b5416e18096bf06392e9e9d68ba69fab501c24085249f9b0364aaf4fcba67e16ba68acd15264650e2705c0c5018e18fa4a0c01f006602344a04d159aae382c6a9498fad3e09f24bbc5b3268a0d5468a495b8a8255024a3c94712b6263c27389769e871a4c7a14f6d8c2e4e9a797d5870a49333644a8ccd11493bb633c867f1b29378633c867f23c9365626e83a509c533aeae686a899d3528c123949a922b460c48a803499af3f547e68fca99a33b4c1228ed4999f091c14b4ccd8792036a664c29f05a13316853815d1fe932c62e18f2e95572aac5508a9f2b362ab248cc91929563c0c124907a9233426c48c906c995f32bc124938c995f3ecc0aa8ffc9947031406a81e298ab099c9cd4c49855a4dba5f6d41727bd2fa620e85868fe718643f94b7b8c32185c6b94b47956a051c57f4ae7acd24e8c2c546d78c2e1b5a572c0d923a92b6e0e481a301b20c7a51fc10308c528e680d90150c8a401251ac331065a4d4c14f924c8e7b1cf41d348cb8a6a143423888cb0d4256841ce87e6923b164424348bb88b6492496993148f331ef43e8942727b62e02117c473045e0cfc294475f8612504c4c9817103ee05ec48347378cca1242384c75f1dd918ae27485b88b1f1664313921e89f7183c97344cd8a5e56a2149d30117024bdc149873687bf33ac2768ce886e758a41dd42f186e608c2117c4732a62236a0b6c22f02da13dc65782f102da13e41178cc9271214d427d8cd72b520d3ca168cce85e305b42788cbd045f08bc0b684f717c60bc40b684f909e208bc2728be517ce13ec94d836107bd0bc60b684f709e208bc1784367869e048c9c342f197ca2f8c9c8951b2b9a0d3c1b7957917d108be0b684f705e208bc5b842f185e205b427c84f1045e0d9c29a95a916e50d9e384853d14710bc60b684f909e208bc5ba86910d521fe43de8b7309f60d3ca138b76845f08bc0b684f7146a0bc40b684f1045e0d9c29a95a9146d0d9e178816d09e208bc3488a370b1e28ea178c16d09f228e4117c16d09ee0d9c624816d09f213c435282f10d2214f411787090f321aa43ff87cd2b52133456f422f86ce0b64348862b045e313a3ccc6870c7118ae1b3816d09f231321b3c16d09f213dc34883670c5632a435487ff0f9a26a465586850bd218e49cc95f5196118ae1b3816d09f213c435282f10d221a1c29e862b0d521ffc3e687090c721336ad485e9099a57d465d4709ab5232da315c6910c561a444d48cc486cf05b427b8add02da13e427886910a7a2b8456f82d92b520d9a315c2d906cd163e7b6957886cf1aa41178cb909f6247466a422f8d521fe42c995790fde0d3c3cc416d82da2fb4117816d147d08be0b6822f16f50bd63068367228908be0b6822f10d6333a117c16d15ce1a4435387f90f2e1d343de951d041e587c3329555069e4ea4091881b195d05b6117816d168d08be117816d141508be0b682f5045e2fa430786ad0ff224bc5f1812d062e4bcc10485e91bc10bd60b6822f0be62fa2117cab10b26083c5c4416d82da0bd411786910d4e1ffc3e689d92bea17a451e44cd8a6a141cad48477276505b60b68a4105eb1a940b6822f0e12133434886a70ffe1f3417a862b0b1e57d445d85010bd2337431b931e91771a4435387ff0f9a57d42f48cad0dba32ea2c7c6910d4e1fdc88787ff0db6163a315c62b17a23152435c60f2ac11c26117868525c6183c9ee44cd845e14f435282f5099a1c24ad493bb16e51c26497822e8b1f21ac43788cd15d51336117892f25c508be2c7822f0d221a9c3fc87bd099908be2c7822f02da1a4435387ff0f9a2b6c6688ae32bea33322c7c6910d4e1fe43de93df0b1e55a236fd1691175163e117816d0d221a9c3ff87cd0ff21ef42c78cd115c657d46668adb099b1c2426686de95b71a9417a9389277632e22c7c22f0d221a9c3fc87bd284e0d3c9ef82090b261f44384858f041e1a4435387f90f7a509c1a7859315ca48543ccc4652485167e1409557050508be117914a86ef33b421b8d30845f05b411786910d4e1fe43de87090fa20ddc2668d9520b513363cc8caa86ef05b426686910d4e1fe43de952b0dbd08be34886a70ff21ef42668adb0e121a943ff86db0bf216fc9c8822f06ee328c1d386190b3e33521bbc6910d4e1fe43e88d95270232e41d98376994754ac651538186d2264a56dd52b198908be65f822f19a1133634886a70ff21ef438487ff0db61f443fb8ae910de2b8c2c993df284e3654108905b15b64e0426653a1825a28d295bd51929f219720b6c5f302d94a9612493a08c53048c40d43778d4a0bd41bb862926c2543cb1c92b682db05b49528a3aa2971a4435387f90f7a452c51d52a58d2205b435387f90f7a452eab493de82db1a4435387f90f7a1c240b6914b0f3232ac8a586910d4e3354627951b123b24743fb910f0ff21f449c8836106e2333444b935ca2971a4435387f90f7a1c243e8859327be509c104834f0b1e416ea13834f0b261a44a8d926515cb2b742dc8ada8e132ddcaba93de82db182c348816d0e124ae436f47098c161a9c3fc87970f7a4f7c95e820f05c22b74b5c8ade8dbf416c65c416d8bda05b22cfc6910d4e1fdc3fc87d10f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc3848bc51706083c5ad86910d52281c3fc4b83839a11dc3848b5f17892d869c8853d08e645940be8f2e96bf463c3fc820f140f0e2c091931e8c530d3c3144991961a2c943308afc8e1307343848477039a26445de8bb3171619845cd4991839a11dc1f58bc5039a463c3fc88010f6e1ef434586a51322072c5cc8a071706083c096838a940f281c5c796bb0bda2e5a4c8c991231e1fe43de868b16c2281c107903b16bd2d868c787f9041e2d8481dc38b1727048ca3a4a07a0760d5452885b29323463c3fc87bd132111de23b81cd17261c26556918f0ff22a8c3de8a9b153a177e1aa870888ef177c23b86a5277e281a2efc1cd08ee2ef45ad8b8b173613dc8f2447787d641f48c787f9039a177c28386a505e64e2423b820f1fde42140ab838aa0fb073489281dd0d4a0bcc196891f06161394405854120f9457e10783550b6544968c787f90f7a27f44c8d4f529f616ca1f5c3eb224a26444e95125839a22741f581cd178a463c3fc87bd041e2efe9f993df177d2f1639189fc913b2ef410793f317890fae1f5889d17271a949df89d2913b1a941f593bf113a57344d48a00917f0d3c990489d839a177e35293bf13f90fae1f595cd039a177c9cb88bf113a294410784f3153922762d993452726463c3fc838b09122e4a2efc1cd07d6177c44e8991840a2a5a4c2c2f3065522ae0be8e0127ba15043399124913b0fac0e685df040a2d144c28b688bbf177c45f89d313ee264490a45dfab9a1a9c3fc87bd265227f44fb835529ea4d14524442d84820aa419543eb8d4a14b417983eb27aa07748b2933523760a7c9a984d728ea05f4aa894d50bbe225a1f5c6a5039a17e435281cd11560fac352845b245e14b4a0e842d0af6155c1798331113a195c01586bc885b14b435281cd05e6116c917941d0b12077c9ec83a527fa508c0c08523085a19c48af5423903e227c195541d8d4a0bcc0e694f521094ff6044808d0a4d4e8e00e823ea71722545e89352915722ac2fc53298d4e1fe499489fc917f22fc5d553298f7a53d42d948ab88b614b445552a781ca4ca25f4cbe90b1949ee2978185045d48562798a6c979f4f5440b8bcea227187c5464ef383ba14e4a0e4ec7ad5a55642924bff8ac649b4215865c94e31ffc36d820517fe4c1251ac05f006924be0e388da906f0eb441b41cd839a28d44978a709507532caee4a7195060734538820516892ffe5b1931716d24ff45af4a9187565532541ca35284628d40e68a710be624bc34886a70ffe1b6c102930516d22d7c5b195dd16dd29c60e6816d13f628d651a886b039928d651a8a7102da2dbc36b8b6894e328d42f98b6a946b07340b689f50409261634886a70ffe1f344c28b6e93f71a949df49f583ba14e436f49ef85e628d24c2c58f262d07362f981cd14361a440e68a8913d21aa43ff87cd0bd208c6541858f152107360e68231106227ba118c1cd0462283c0e68a19141a284c27984370d5a1ffc36d882b0bd2285a0e6c16d039a279c36b89ec839b073434289851d8e28024c2c6910d521ffc3e6816d2bea550c36bc6a50c3219d61798984839b1a440e682310d521ffc3e68a570bd24e8a0e6c6910d521ffc3e681cd13b6292cafa85e91491073634886a905b21fdc3ab953310021edc3ff86db0cea20844f084f3074e49fcb5d88b9082e0a3407681cd233519d634886a90ffe1b6c3e685e90cea29bc54084f3086e4e2c5464675abea29b436b83a684630dbc11885bd89ca4ce2118c36f0bd217cc77986850d4a16f4118867b0cfa19d44db89f524f60ac435687ff0db627ec5098a71143624ac50b4a71987a49fc5ff49fb8d5a1fdc88787ff0db61fe43e889fb14e2444c5168a8326ba2a42889d38d24fe2922538ca4b24fe2a224fdca7114da4e3453749f58be617a477989e10b7a183c4fa82b10d5a1ffc36d89e913ce192c49592a693eb09f412989e913ce4b444f245bd9de60dbc2f989ef13a616f435d85e902da1a9488989f513f5444e24d8465242a4c5c2cc8a0093f7444ca1545bd8bd21a141b785bd0cf619d44db85f31de61a944e9927b13eb0ac434886a70ffe1b6c4fd8a030c9610dc4fa527ba8560bcc93d542b87720bcc83a5427a10a3c7c12590c2a8471394b13541789ee27daa05c1c301b5501e6f6907d876654927d5d38d16b53e6612189189db73eac76d82471f313c5e78b907ca7b3289c51189ff285a0d545af524f81864f62920c4430801032e0458087017e032c9204f13a4aa493c13f4f07a0d63c1c1228f128f9f1f3c9ef45a9a26e16a2a01cc8718e2139c63d54018bba577a9edd6371ff94eeea8c832ea76732049c68c82a75b34d421b8cf0a74f2b24566903b158d4e8e4ee8a552bea283a9cdc9e313c2277433089da985b30b46068c230cc22ffa9ccc5930b322c9a9c6d66b287657d27d2c46709ce3e929c0c46f22a14dbe15f83271a0b205c2c64cff99fe34126a1d4651a854d963ca875705d535c6894930e983735c460d8699187135c634d869d1ae12e7627c84f11739458627c84f1161d444ea8c824105524582591d11316462c5c2738b0a99ff139c67f516199460cba05ac0b52d753f4e61781471acd0d961b28fd2827b45841e595e301ae04f429253239a8613d46c1531f90360eb49815315811a02fc2289286a5c71a3c3468d62a49b16442e3437386e6) (ReplayFast.packedGroup 6 0x3c2a140c6951e990876074821c844314bc4e79302831f11cc2978902811f143c74b4015839a0a040478221056a0f7400a8afd1a3a164c93286911805005600a8ad9041e32640c78c88802b3bd400a88a711462c9459e8b4109f210dc35695110ffe200436d87b7074e22e4b5d861d0c3606a49c74015841e00542c993df1712447c3e284e50cc61d5417183eb82464c0a00acef5041e4fcc6c98db5138a272421b917f09f21ab45c49511024a04ac3ff865f0b2a165c15986db229a00541d387650c690f766498d111b0a3bd46d484f90d5a20043db85bc856b023c14082b506af264410783571a0e33d468e84f317490d5e10783110b260d465c4911f0d224e0a188cd930cc2354a15ac281011e08841f581cd165e34444d189a51b4a36146a284f30d5a1fe43ff88010f2e1b6c3db8c93062236a41d3927f11725aec30e861b056a06a4a3187a8862307344d3860b234a462ca93825f04ba0284a318d6b199a22f2110c08f050227b40e68a7f041e29d4546818f8b26052627c8b88811f05244fd828104422b641108149031e0a04633820f011e31ca110c14927aa063c14083eb06222bf45868b3d287a1f0c3ce822109162c64272891f1bda15745d943118292063c10781dd172645fa047c3550bbe31a42d987f909ca1f143548f250eaa198c21782e307ba048c04792da8293063c140814913da083c546859322fe447c091868f27ca29a20a4c18f0502293c0a48a5c831f0a040e68c9305020fac18881dd06a20d5c0c7827702fa4f4a1abc35103ba135a1a8c6a512b90c460e68a7e850307348c787f90f7a1b5c140831106ae10cc1a88665231e1ffc36d87f90f7a26a4aee862915a50d468c787f90f7a2b541a889a908ed10ce8c787f90f7a2b34a958c8286af323c62f918f0ffe1b6c5034351a31e1fe43de862915a90c4614086d7089a463c3fc87bd0d160734219848306220d44370820f24ca4f7c2d9838b0b2a165c49e893b008e04948a84351a31e1ffc36d87f90fa21ef434584bb0b2655e49ef9265069e0d442fe83571642226c16f84f92a361fbc58a854308de45341e782928977463c40087b709761c042ded5f124721504aac85bd11711c068c787f90f7a18a458f44bba31e1fe43de862916710c468c787f7221e0c4468684bb1a150c468c788010f6e1fdc8878709062212ee7a795ae8623463c40087b70fee1e843ab910f0d1636044ce899b117e13e4a6291f128fe47542b8914d0532366c44c81cf2cba1c043bd876106220b649c88d671fa6455c17584bb08da1cca384cda11afe13e47a788b888671b5c2268281231e1fe43de84330e1210e68c787ff0db61fe43de868b0bbe2d6421c918f0ff21ef42ef8b590fee443c3ff86db0d162c1c5c5895512a64eb4107926509f249fc31183a7229a16cc1c585950b2e0a3415a854906ae04948d744398b2657746534433a31e1fdc88787f90f2e073426384331a1a342c67695af27521504b004433898e463c40087b70fee443c3ff86db0ff21f443cb868b13ea2d845af89970c325694aee95af2636191c145897b036a10cc21c951f0e9d2d7e2638d81117e2d7c2b84b619b4235fcb5d8b5f83961b7e29986de93eb34c46a095dd1a7d22fe2a0895f25650a0622689fb089a077436b918f0ff21ef414088bf13ea177c33249f593ea2c1c7ff8b0893eb083c9ef8c6c917f0a0422681dd0dae07346478fff191912f69ea85391fc212f2384c6e1041e4f7c1c5812d19e10a064fa844c831f14e435e82810ce60c1c180818f06425a6c72146d7889a0fac7a586d7117e11341f58709231e1fe43de868b135211dc9d349a9a31e1fe434585df274e26a46364b599a6a54ac58048bf87d611347a583eb2316495436b844d0c16549c38493cf234a0b1c0e686a5098e2b3c83189190a1e2d842f682a724ae096c45248ab9bb23a1c1258e4e8daf11341f5860b1155113636b844d231e1fe43de88bf179e294c5ac918f0ffe1b6c5af8c62917f1b5c226918f0ffe1b6c0e688bf148d318e4f095dd13cd2f3e8c787f90f7a07349cd820f27be16cc52b835514951b5e22683eb0d4a46948c582f3045208f489d80f5111d19963708477841e4f7c631444d889a463c3fc87bd039a199436b847716b31b8410793df14951b868c787f7221e1ffc36d868b15f22bdc43a8871132e5694370861916b111de8c787ff0db61fe43e8868b14a611dc9b589e694a71a2c4f489a915111996226918f0ff21ef43328a5313b6083c9ef91e90715294e2268665231e1fe43de85df13ba54ac52b45df8f7a177a332c1cd148e0734a1a918f0ffe1b6c3fc87d10f2e294c53d84f70926123433285fd14f1288e107961e8daf29e436b8a7a889b0fac30591a5231611345e78a23257a1a2c62d84f7025a4bcc1078ac694472f3c1f591a52316113430592bd0292288a5e7c3eb234a462c22681cd144d1136352825d05e608a411e81d710be0c2c22691e122212f168ef93d2976714e42808bcf26de0c4c8f14b9bac16158a5c7cb1f15ee19845834b8b9b1e34643308d4e970713c45314b618cba17b41d98f9896b70bcc19845fd8c3217f2503cc7f2bba323245fca6b14f6577453c470983ba1a94af3448b86aa122c2dc4629841e0e2c31485b288ef1ef4107838b0b66048c45f43eb8e1211dc1f58a0713a62d8454b4a07839a)) (q (ReplayFast.packedGroup 6 0x1bfe20b841521c51b86a308fb88daf14cc79746cf88561bfa332d0a1082642a2331c2c924ba187cb5e466189ca247c1324655a2c64702325c5310e3518c62a0914e8bfb10dc2fe462386de490a2fec5430ade26cca9745bd8c3e3692161c1f5058516863d888b8844b1ff41128fda8b3f18643e74573841e2aa223bd5452a3d11be31385fd26b61f3a229d3450c3e435c9a087bb0f7a0a5488787e32a5e191c3248549204d10e69b08f2e88434d84497836687df472c21d43df9a420d546ac43678a5e11cc7974365a3d60f7a188c25f2bb10b0e9fd93c50cb90a4e1b680a482f31f244078476825f04bc4724149801e05b2085c4f72bb5011e8d6832c801f011c00783690252003c023810b13264aa421c95668217003c094804702160524304912306d253940c89182829304a4085800f008e0524343853f03ba05e435e414988a62da2085c00f0d0e04a402386a502921f2c08586a50292003c0948687008e1f2c14941498292003c94d804682930c44094804707e205242f6836516d10526094804707e2003c09491d9008e14fc35281490c120b0a0a4c04706162d9c0078483079a16aca169209173a1a9c3fc87bd177e1fdc8878b6916d605244cb889c829301242c8913d0ffe1b6c3e68b6916d6185c49592d11056171414380f100de0adc3a3876e801f04a4023853f06ce11bc007832528260c2489091df03ee1774970400f8252011c29f846f27ea074c1b38611014e052435285ab05e608f41f787f90ae60afc2eb88d722aa003c2218171084228cc2fc45738b560c24104951526fa4c342b943efa31e1ab4354869107dd15ce3de93df071604b4636446f8252011c1b380a70a7e066c0be8129008e14fc1b380a70c224d540cd811308dd003eb0b800f2a6e05c2237d503027200742cf4439875a0ecc4c94367829204a410283670872114e3328b6e887305242b985ed0252052410295cd0d4e1fe43de966f177d0d9e094820516d10d965b78fff26090b0e48782f3065a0cc457282c326a64ab43da91e70d7a0d467188e1502b23732188c6a51f19052609480470292208c0ee853f014e066c0e1861127aa240428f941323c60a941b24149808e04a40a484e5089e3c920a4c1490252077435280a313dd0a4e0ee89ee829304a40ee804708aa25240a480a726221b4c9874149825207740238f4509ca1a94051810b85e63cda023c015041204a402384e502160a4c0a4865f0d521fe41c583672c3d052688f868b0d22052461442938d4a3cca085c04702160a4c91b801504120d442c9831086a3114c1a84047802a082435687f90f7a0e2c09185b3069e206c0234357806620ea023c0150412042c1ab86ad0ff20e2c3de8439171216cc2ca8597008e049409689351266454221cc01504121ab43fc87bd27be0c4621c831086af16ac00a8129041211b435687f90716048c96d827925720a4e3528129002a16ac23681dd0a720bcca8182732375089e832829284474a04a81410b825216ac0858f4b08d9042e32186a508de0b1c00a898504120c2c2d083570b561a2c8c79111298a1fe43fb84170f7a1d343ab93df171e30b416c95d72aaa4fcc88f85b32a660ba41138223008e042c2ca86310fb21b3c0ab89550b7224f22d0c6a508de0b1c4ae812888df16ac236c21b00290fbe614938309da4a6c60e438f89e6308a094c12902d90d4e227853706d2377c28392432642163428d919907f104a61a98129143e164c34885ab1bca447a1acc6150f310d4e54681298252463c3fc87bd27be082433087ff0b7a18441ad835314a618449e782c7234a462c4c0825d013e1854987844707de195444f86732622251418143538cc2463c3ff85bd0c2204a41ad8a2d0b7a082e30882c713021854228930e8253198c5448a2b0dae16f450c8a6f05b2212c8c788010e1e1fdc3d087570d1604a494d836914c62e0c40d8543028e048c105915702d20bac8bf81cf08de11b42d04129a31e1fdc887868b14de188c50c82d9109a212c423866110021edc3ff86db0f9a16f452b84f318d20d3c1ac835313ce357c932941f1502165c094838f0d9e0294217864b0c8e4f342ba46d7a31e1fe433085bd0c2214dc35e92bf14ae47a409b94a909ee38242808a628cc721342de86610c22198c5378a2b2b12295c2798c69069e114494980a48cc719842de853708aa446c987861523e2150451581810a451986330918f0ffe1b6c3fc87d10f7a28042c993df0cc6280a332d18f0ff21ef49ef85930ffe1b6c3e88b6b0cc71864ad2952b0bfe0834aae86468cc319842de8609231e1fdc88787f90fa214c44f886bd0ce628049ae85ed262d19862de86630c2a1982331c5bd08aa14dc304918f0ff21e64500466188aa48bc9f085370c120b2c32e9287078a207a31ac2f3047918a611e85ed04524f3c0dd8ca3227644a4320930e8bfb4d1491e87ba8b7b16f4506869109ae082488f85931495177e1858f6e8b7b16f426b8209143e1a4488f8593151916f634584d70412463c88f87f90b261ef43a68a190b6655542ef834f0246206c52b418f8a0e063a248c3550921135e00a816c89770b648d1448b89d22c3223bd52f09564faa226c5070a6a0c8c45444338a663f52117c52f045d0dfe34c837e856b092415a43dd853241ba077c0ef2e7d009e14f802680db014c03642b5880e) (q (ReplayFast.packedGroup 6 0x3d482180f7212e03cc7828069134e4294854861500260f9484f4013881200fc41d83cf289a1e443c7801304961db43bf828706ba1f3c4bc43e5a1460ce407a9043035203dc84b8069134e429420480dd07ca425494691cf070212ac2ec43e5a14603dc0798f05134e429406283e50c7609b4983463b9e0a41d49c2906887cb269c852840901ba031c06286e30dd61dc43c9921b088216fc321863a801b03dc84b89a7214a102406e800d0dc61bac3b8879307ca10f496f8333079a4864855400d81ea410c0d480f7212e01a44d390a50812037472c800d087a110496f83cd0c8642ac2e89095251a1eb48e783e48ba350dc90c95090ba225023d6c0f5208603cc782833502ca427c2ecc3ad214d0f964d390a501ee425c96f90ab08120374220864301e63c143ee85bf1c15003607a904301e601a44d390a5081203743c8878d239e0f940048963001a1ddc8178381094a4d821f2c0f7212e03cc78289a7214a031c1468287215642541f283cb00660cccb2d87dd0b7e17621f2c0f7212e0a1c84a828d215603cc78289a707ca42922a6c9a7214a42a4204854d133a428c1a289c91ec603cc07b8f05212e0a3414387ad215642543c892190dce0f9604f83e52612427c83a810e939342a44d390a5081227d437b87930f5a425c08080fd2086272478249f5a15215344ce90a3068a02fc4fa8f0501fa03ec84b9043051a0a1c855909524320f349d890310a6241a47d4966503ee4de24fac99d214627d484b8101208627264e4815f1f5127d61a2828d215648641e68094939f059485349c9a08601cc06189ce933b269c8528409133a1e3c3bf89c8939f05943bb90a7099200924e4c9a7214a40cc4e4499d934e429406e843d079e27222a6c9a7214a42a4204854d1ec603cc07b80f5212e1eb478280632086269c852840901ba1e344b181650eee40bc9b190a68f5b269c85280dd08824b7c32190ab0ba6382a2a6c9a7214a42a420480dd00fe26747fa806503661df4381878d0f5a10f41ea909f0a9a12b41cdc39b214d26764d390a52152102406e899d208603ec7828063139e258c4ab902e93df058c7d449cf934e429406e878d087a0f544e4c39d213d27167828039134e4a9c852499d80fe269c85290a9081226744e28008933b269c85280dd0f1a10f41ea909f0736429c1cf899c938b018c1d48f04936b01947fa49b3804a3fd24d4c77702be13149938fa8934f269c1d990a6928b3c14821877702be3ea401284a50992251485049a781fe040c821899d82ca3c1249cc6ef0121218628f90a28ff700947d447f3a0863c143bb815f234e3ea2112c593014e506421782248e0f1a0c7a446d7a356535a0b8c2bd107e05c20bac53f2915034e66d8a850dae2f0c64a80d302ea182c4da82f3045207644178e008daf2f0c64a80d302ea0c5418989b51ae105d65e1863501a72a143f98c95178605d412e80d282eb1fcc6d78c95178618dc36b80c301ae05d40e987071b163ca468b8463086e1fea36bc7f326e21b5a3fdcc950fe605d41828243060619fc61c8937216a43ec1729025038e4cca36bc7f3192a2f0c4da8533226a05f433f92910dae4ccc2af80da8fe736bc64a8bc318720c2c18983151b621a5c3f98d9d0d0a183c6d68939132e204c36d8a85206e362c4308253144a0ef44da87fb074e345a430cc951786183c4da8f7301b621844ce867f02fa0c1a430c42310c126768ad8c948ff7110c0b847f39b5e36c461c8697061636b44cb880f0f7a1fea39bc99710261b6c42794cf22961fca2d8c5b10f3a1cda3fdd52b16691cee3e282d90e751c1e8f18707058e2f0a383cbc30a72522c2fc46cd93c62cac58d8b110e0e1ebc88786cc8e0f2cac58d8b11133a1c1c366c6cd16511c1e5968b11163620443fd8706933b2cac58d8b110a86266c57984ef1171266e3088f188447088c10d4993a86a0524b41499198ae0524627447d89b2136c23e9260930342cc86582491e551c263848918881f150c90891fe866f0cdc1e9840f294a024a4bdc41d21b1255600e964a8da744cc3694953905e021c36949499886003c6174945a52e0e1c86f85c3213d24ee0ec80da926b563c5dd4601a5121802499c1c910e524be44f817d2521140e28180c09257082400a490f8a3e060210ac217042a00d2481ccff19e5240679384ad1dd123fe85884ad1ff1239607a85148e3f1bdc3c986f10eda473c19a837d0e3e0d742df86431e8d22fe0cf819b022658aa45ed57516ed22a6264814e914f021c04683fc913b170c5d143ef87de54ba44cc17d27ba1156339830686b3115429b860906b21972387c6850e1d21361ca86a30fcd03062aa80c0908f20ec47f9032907710141e7880690474a04a00481f829e054400d80c3225d1c26384881f1046091478384b11dc5208e77e84b11dc1207e835824b04923faa1fdc16307f605747be47d981aa1f62010cedd1ef2207c01081611dbd207e7bc8ecf1da11fa63f4900920163d4c3b59006903742448668245216d1fa60ad87e8902b13ac2778b008e131c242588fed246a3b923fec4b31e591fa68278f5d20961dac82647d981860b4a3dacfb71e1e055480147a981b248721a4c3492ae11dbe3f480d50e651d96b1b951904f51d8640a83028e9f2ae40a38b0e8e670404169470f8c1a445a384cf0720f11c06558814715bd) (ReplayFast.packedGroup 6 0x1cc0e58165214e0acc0af8fa90eee01d401181c501aa42a40d4811101ce053c84e902f0cca018c72c84a5097e132c00693c10e29008e03a80730396059485382b302be3ea43bb8111029a008c7b184fd2bd1008e8178665214242a40d480e7007204440a684a50102018c0038499213e4a5c19b8773239e008c851407580e6072c4ab877680471bbc37e92c7050a242c852401180223d8c03981cb02ca429c159815f1f521ddc08880e72a1e22a425290a10cca01d401c929712721dca008c0730396059485382b3215206a40af8fa90eee044407380630fe607140df902f2a1e22a433290a1094a020484e80d500a6021c0068203006a0ccc1c091cf0dfa0a2c84b826904c500368509095256a5bbc00894e8801347cc9634007934e429400490a9000e03740118f6300fe045482180fb02023c1484b80630072025c2b3800d214e42840e882bb1fea0d049ba902f067e024484e8fbd0dd90d0601c87170de6024219fc0fb1e0a001c17d818902aa3ea215dc11b099225d20e8c009001a428485489a7214a159c85381af036640bc9b18ff4812f045482180fb00463d8c0048097215104560118f63134e429400490a90812001c06e80c3039615ac08a8ff5034a427c3bb815b067d06961ea95bb258d008e00380c30046045608d814a804703d4079877680130d041cf909f134e42940798f6303a2001c00481152086069496386ed0e22008c90582fb1fea4dd4817402381fa07440038009022a19f433c80c31cb20ca451b80231fea051c50541d186820e7c84f80070012045482181a50cfa19e44d390a501ba030c72c80fd01e6425c7b1804507aa4b1c37986f50dee1c743a38793277242ac369909d0516074415d8435004626d4394439f873e3c141d7833e834b069c0d2909d24163fd21d7c11520860024003867d0cf2030c72c815b00463fd21cfc11520860efc004800702365bca1a0c1150012001c33e8679018639640118776822b0024003867d0cf2031c0618e5901f63c1401192cb1989002600480fb2086045485084c109a6429c0ad8ff4822b045484f80f31ec601144d390a507aa12948ee87730dde1512004c115213e269c8528f05068242841cf84c5214e1dac0048f62873f129408a909f134e42947828341214247743b986ef018e030c062877710be3d8c1ea8094868313042698cc4822b0d0485384c51fea0ebc0038f0502aa3ea408a8498868313941a08f0502ca33140b1904324f23ea21a0c4e5000e19e433f8341073e137a1a0c0070cf219fc08d84d317290cfe1d790a6801303cc07a8f0520860f944e74007867e429c0038f0500123d8c07a8165208500260038f05067e429c00489a7214a030c1a0909f198a058c3b58fa92142134c01243418a9e02fc0638009018a0f44821887b000e3c1419f90a7134e42940618e59198a058c7d48025022213542678341124618ba2a7c009134e42941e685d087a3001c782833f139d001e00383a92141001e0798f63067e429c00489a7214a153c84f8007079a0f44aac90a2800f269c852840701f6410c0798f63067e429c06192990f221e3c8e786ef20623ea42a280070702129425889b28a8b03cc2a28f628a9f03ec82180f31ec6269c85280dd07aa01148f69298867f0ee419f8f63134e42941d290a10012031c06280bf1e0a153c821887b0bb218bc0778209017e031c062904310f6425c4d390a500720cd404a86f10dee473c3b6879323ba0df41ae93b90d32493499f93448c5f425c834863b23e64ec22ecc3cd00120cfc7b189a7214a17461e890a307aa556484f454f83960aca2a6c861205d151606e809287cb13141dfc1591fe90cfe00480f301ea0ace82189a91e0900264d390a5215200242b390a7001a004e1d290a0801b030c06280c7134e4294854856b2086217c7b1800d2146004c06180c5018e269c852856b2086217c7b180fb1e0a00e40318101212e159c853840901ba025437886f7239e1b9c3c991a1087e0acc394854523ba03be1d6909e801b269c852856b2086030c06280c710be3d8c07d8f0508120ce41e8937f0dda1d9c1df4009a1521534850800d1ec6002482180fb012f025c4e290a2812f03ec78289a7214a102406e8097087a1e3c3778094812f269c85280c700270f341ea95b1213d002603f8069134e429420480dd0352004c00486fd0f1a03bc21e8f0507aa0ec484f40138026269c852840907ca3c1407e9097050e42542a7878f0efe1bbc04b90a306720f441df4097934e429406e8097079a0f5419f454f934e429406e8e59087a11041e683d10c86174485143e58026269c852840901ba03bc3c8843d079a0f441ea90a3067f427c19f921881df01cc0e589a7214a030c8e781650eee057c8538fa90222009425291dd00eb126484f4013a156004c84b80fd1e0a04048218069134e429406180ef0a9e20143c8878d07ca1e9431780750eee057c25287fa8a9f004c84b8101208606a407e8f05134e429420486210c4a0f943d3854e87cb030c8e793492e5e12947fa815f0ff503be7829043035201fc4d390a50812037406186fd239e059485383ad1289004e03f8069134e429420480dd01860a3496f878d0efa258c0d9902f1fea04640a5400d8a9a428403490a9134e429407b80f5212e410c00690a3010a004c855828d0c8a03ba009d0a30672)))) (q (q (ReplayFast.packedGroup 6 0x5c8d5865c86830ccc30485310d7a19c48ad8921129a4e7c19b95850682097413686d686830b04339894d0c1209fc180809f105e1974223889f067f05b45214333866e1824298851f078a0cfc35e86730582582c181830710e6027c22c8332867f0cdc1e383c50a3e0234304802f00360b74479960b060e21cc432809f050614c44909514866f0604298860914b10cce304827f0506580c12f890685ab05f430c86331702094c1de8127824e0c1a112c6190a7e184411242bb8c321cda159c2090f9d0a861ca86a309c6538c6f0867b12290a462af895e84c709fc0cd825f0045080e27785432699078e29e95a883a32fd46078c0b0bfa30120d5d6bb22e6547a0d0cc03086e31120c6c1c90da1012e02588be82e709741898304826b1864a68412b8456001a092c12d142a4e1c6044115988a30ec30b8c40804f009c91540ef9e46092486340dda58a3c8a058c0dd0bee03bc08a80b11a6104562fa80dc81df17bc06ec0dd1a6234e40078ca881bb34e45808c071a761a4435487ff0f9a34d42c785e91a6502de9578ef0816334ec69b8b01041e34cc9a095f9180d02be0578b7f16fa2ddc45e821b05ee22b45ba88af09f245fc09686ad1712421409581250ff2165c2ca83b32c3e420c21b9150815f2dfc45e821b015e02c417b8983210902c6057821b16fe2ddc45e82f7210a13c48bf926916e502be5bf850709ca1ab43fc8b710a0252a45b940979fde3bec0ac903c81273e5c7dc824b1db101be1988cc90659015e34686a914e227c2013c61f0c322cc2011c2fd2b9d004e38881728023101c1ea8012801b0e7499c4007801a410c0088f0500de001c1d990a48023001c1db90a4800f004400392551e09001e011802700220034821800700ae078c2bf8537214e15444f74057804e00440069043037606e40578ff503ca055419592c11f51008e01380232142101c008800d2086001c72c80930aca02bc0f080dd012e3c140588057000e009c0069043012602bc0f08097016202dc72c801101ba1af49408277212e41d4902863a815f004492a800d208606e47fa80271e0a33140aa8fa90a0e04da04bc0930aca009c01190a1080e004400690431cb2075c06e8f0501d6025c02bd199015e12147d483cd0036015c0aa843d213e3fd43c88335029a473c2528380812f3964008802701ba3c1407580232142101c03492810d7a09c413b809681bb4b5c89687208127004492a8023214200348218007004e078c0dc8ff5037a42a425981b7205e02040dd909d034244ec0f28ca3080e01a40088f0501d605547d4857923324b041e6823d212e314c14590ab0dfa18fc8e79700804f008c850840700d2004400690430322062c0ca8fa9205e04340498f0502aa058c7fa90a70372009c07780dd213e0cd408a96e7070104562e7877281df003482181b9035e42a48fe84c5023a10e206ecf0501d6396435e8057000e488c1fa93c305aa09c404bd09720ea58f484a40278022003482181911f52024c7828163214e03ac0c5902f032a008c850840700d2001c72c857b21521af40d78027213e015c91183f505aa02b431d909704e21b9c9469094804f00440069043031640bc0c88fa901263c140b190a70af642a40d7856502aa3fd40dc803b0046043404090a1012e009c42390a2804f00348218011032a396435e80931e0a03ac0c88fa9031640bc08680232142101c03483e91222208c84a9075256a009c84e4097866a03ac2038079137e513444386eb050a0f3c40c879310be428c22084250c4242aa049d2550021008e0089255002210bc00690431cb23c1401180931f5215e48cc8611012e014c8a04097998a0f9c04ad19900a606442bc926f24e1024e7828163074a429a011c011001a410c72c80231f52058c1cd402387e615e2008c00d2086001c008909f00a23c14011806fa14e058c7d492791989008e00880ee80270394b62809280233d8c1ea834f085e00348218e590046004c008802700dd0046006904300223c1403183d501ca01fc72c8027213a025496386f70dde1e4c403843f0aca190c3b78097245a06840dc86fb1fea3314148815504d63ea424b86bc812f0afc0069043258e1bb484e80111cb2074c46b809705220a6413590ab0d7a4d64463818d1f5242a4a23902e812f4274072807f000e1df405d81b1035a42a47fa902f084622949b04095801a410c72c8027213a0044782806307aa039403f8007258e1bb437b87670f2610fc32182d1050a0a6c150877d0176425485581ad21524cbc2a640758afe25fa037c08d2b7e0fe4478401380463c147b1806f0eda008c7828f63002601be1ea86f10129004e84b8f0500c60f54022834f00fe003482191cf0dce468483a824b00263ea402c807500de428404b94eb09a21324a294097874a3312037cfa9001a410c19a8407070601bc8ee835d0d32120c2528591026a53ac99e81891fea1f2481781ab18a6493203acfa900c6042408881131fea331481781ab18a60e948508335080e0e0c8ee835d0d32166c7e5924c80270034821816302aa429c7fa8013066a47741ae84a50b5654544ba40239ec60ee41d490a70ed64282008c40b081242ac46390a8801b001c0068f0500223fd40a992131f5100460068f05000e0ee485381610fb63ea2006c1cb00e6057c0b287771f52429c08888a90022) (ReplayFast.packedGroup 6 0x247c4698a548b67247c4698a55123e1ad446984e7123e27fc2088a49287a2a02273c8d314ed0f5e3c583d687d70d54af7849083a30fac0e888d30d065af448f84e70b43448498b44e787d6074446984e7025a33ba273c3eb03a2234cb5e891f09ce4f242fb812d1a9a352405884370a8613bc877923321e9139e0e886b5024619dc46993c9025a349c1038a6083a3139c09681d1279217dc2fa83eb1a4a2bfc6978d2b041e08ac9a044e791a60f8c2d084e7025a07440918007045616ae98189dc89cf04b40e886b5024619dc46993c9123e081c058854307c6001c1158b4709de139a2d0c12d03a21ad409186770b56081c2d08b0c8b57074446983e713d9168611583e591a60f922cdc61f06e621fc441840a89e32c544b28d6689cf3d5487a41d1825a07441f58a0e83a313c41f585f709ce234c9e48683123e04b46028c0f016217d42778c0903a25034890833289e30fac469812d1815139e50f86b5024619dc103812d182111162fb844506b6192c8b38b50888b459c617435b89ce518c8b387970b422fea1acceeb1e5a12cc793420b89de0a020f5c1eb0d4a0994406820b0a5a13948c787f7221e0d645d3845b0b0a150498c85ed11690d668c787f7221e1ffc36d86a504ca139430c95af0c8e1504217858483d7139498181eb267208bc089805b0266139499c836f029207ac117817d09e231d2105c4e5088a4ce41b7814909e235920f5c4e50b361394460853109ca1a94132844f101a082c8bb860d06d617a40f5420b8b561a9413284e5231e1fe43ff94170c220d6c5d38359041622ea2d5c6a504ca113c2728f251719166e460844487f7123c1fd859b02ae4d7a2d3d00d02aa3c52247c48f19a2092c1248f928b370feca4f4597819a169c36745958f621ecc3cb870d26862d1c0b3457f831204da2a8d4bd1e39153e27a8cee8a9b11c43f345458fd2414480681531f7502de05b8fe28a0740fc77781631f0d13562fa8c1f09aa284c271c4c309c602c428185ef1841140e5fc83550b661f143aa8591025a140617186692289130e3418f4907f90b561fe84d50292309c3418c2317f2284c5d68c2505aa1f4c3dc84c3272a02c2271c4c317cd13561078ab88987003c613850b14260ff41e892b88927083ca06412782fa049a241cf6901e2038c765446b8c0e1a14b1144698c163c621e8c17d07a110fe09689dc87a30f4499c422793d2130c5a084d5044e2cfc595843f0246463c3fc838b12562ba2113cac1044e2c242398b4109aa2cac2618aa915aa2ba41138b090a7a2ce42c986972be24ccc0be93c7077a108c9b385412bc605cc31e9421006646dcab2922a844f2d0426184d5087e048c241869705b22cac56a8af91642226c1aa84f509261e6c3cf879d0faa1d54aaa82111672164c335846508d211ac11344d590d62aa2261cad509063d24aca86831656052459f443f89aa2c5456084c313d2120c5908ad505b21a1c5a086d9061610fa26ac4c31fb227a2261cae91582135459f848316422c244f4869109c62c5428181cb09861504280450393d251d456a450192be2b52271c00f1656119c16c85e9167252e459944d589062c24590812d09ea17d42f78b2b166616442438af90c962aa2268d5130ec9133e08d814e899744f460d44c980e633a2263d615248113061568ae6897f14b47634497898e4c8a008c0450021120e57484970906141c58440c183ba030224bc9e909062c24242c4730a72077442c44838906121458a448393d2120c59f8b3908ce1a0c5549121124e2b0457c8b2b05b21a741aa859309d64fe2241c483092e2c546bc92ed0d562aa44f487f90a721e5ca4596b916724474595449793d22f4456a448593d2116417991bb27164cd222cc1dd0a05115e44a895f0abe05f40b9860488ab0c8c8208ef11e1205840ad8ed523ee3b8a223c50b267110fe9ee814102fa4634488830487fb10fc1fe8c7e887f10b42fa8c8687fb0ff464385ef084910e610785b327d20b8a216c42d159910d67e086b31fad10b6352842d0bd23202216cc87189a003c21a8c7f085a321221acc8717b208ac5b1917d058e1fdc2ef8984885b2f642df85f52766321a212c5f7190a2f646408acd0456083c9a08c88881710ec3de87e30f76443c30f94af0fda54bc907864887fb003c62643f3a75e3e021f3c22b07cb001c1f1d5190859011e0bb8189008d0f46239852f0a520f8c11740e581ca06921e3c0df26e64aaa1e2c619081d0efe502820516d90ebe7928ded085e18c21cfc3550b2210ec5e587bd02f10dce691933f087507ae0f5925506e50e6e44f816c8703583c843435da18e42241258f2284c323fc123890083030c54197409f8a621824130809f0302147c22a86bc8667594454a42cbaaf62ef204fc09f0c12098416583330c1214c498a43338a62182499b826106661164223835d113e0c021aec2610c12027c16589f2866718242988261013e0b2c2f6833286831af43398300866718241fe93a5250d0b2e0be84552c45098629886090666027c48786bd0ce6563413081812c16115c1e286732c160c0c4398f91059627ca199c6090a621af4304833308a2535a199c45106650cde6de8dc52d8e3762199c67122b64bbc04f82fd0a62182494380f701ea4a7a04fc6090a620cdc199939f12421af44a682c106820a0c13e809f04ba)) (q (ReplayFast.packedGroup 6 0x1644107951d08de1f145a58755025a14045a287cb169104965a6846f173d045e1918321033e065c8ef93e681830a0c5e2827a80ef081c2df80c124aa13442fb86a10bea016c1d883b70752417c7928077022e04942c8820f2a3a11bc3de84e30fc6093c1d3918d17a9093e30f848c824b0ec492a812518120ddc1158fb12166055c0b08ffb23224112092c24f04562fec60f812509ea10dc21a424f825a09367d880011f5e481c7d64117ac56045c3f3407780ee35046178d81045613d485790b31eca481c85840c18bee1a0c2fa820700b6030422a912100ef01dc0a1c20f181e1a6c16c822b049d01de107859100ee3004096934527d2140203bc22b05b21a6c1078591025a0e2caaa872f0e5a1d643e4875100c601dc12682eb05ce348c2e487c10516050c20a8389127e46fa22ac5bf1a8230bc096822b08fa011c191904108aa0f940b28f8923ee02da23ec99f08ae323a060c047040e016c2fa86b10bee0304237847d09e208ac16c869b06160b9c248875c89e311f402384e708ae324a273d5bf105112463e695f51b4911f64cd861f045616fc3418637112a45a423c814b136e3c3485c815d200103060608c330c3e30cc341847d22422fea23ec69311be0ebc60f84371e860c2c22b8bda8183030423e820f09c612362c8951d0f861e74608812d09ea1234334941e88fb1644a8e87bd0fc61eec3e3820f0d26187c79c83af26824fac32386490a82138c1bd85670ad6092423e8ef6840f17d42fb84e7040e12442788123025a4c0c60244918bea139c23784910b323592278c61f0d261a0c60a820f07160ebc27187e317ae3d241d38bf6892317dc103861f0d261a0c237912119f20ebc24842078d2630644b8896f1ace13c416c822b0b22083c232820707161cbc39687590f9201dc12682e705d6171c14581b10c5a46fa103c123025a081c695424f849e4d12273cc1d08de35aa248c73d1ab511be11582d90d361644107951d049f1eec3e287570e621d54175824f02aa5552210d25524fa0a0a1f7c02f0036457447343e5808e0c8c19089192a2a4df41b4d1db0041016e350805a86cf0a0c027913885ab0ea41c8891909c2424a0f9c39d1729074629c81dd1e4a06641db89570041016eafe8471040e0e742a640478bee0b5402d804703a21ad433c86772792089c1b383e504563f0c99c8137123e07cc5ee43678bee016c11382d5008e074435a867711a64f241b3891f135604dc1b4812b183213ac6074369847e544c1209519003a0314897809286cf089c1f38c1909de309216fd51526f90b562fb82d500b6011c46983e7044d0b5616a805b0bea30ba16ac05b05aa17dc62280470d6a19e4113820f17ba11bc61e42d583a20d3c023843b0f8a1d54aaa820f00b604ce2fb822680b7011c02d834f0266187c16a85f505be190c02388d327920f9c4f18aa3123e08b216fc133008e187c02d864311a64f242fa83b1073a139c16f8abb06ce54bc40986db07c618dc3248007049203721b3c5410a86307c2968a9085bf011c099805b0c3e0d3c16ac43b0f761ef488787e307dd04ce02385f511a604cc1f38b2f27922c6434189ed028e247c5568b25224213bc1b38421202d083688191070b8642ca099c5f51866011c2c8805b069e16b49e48c1d03a2234c1d883ab15860f8c099820d185104ce3de87e30f861e74321934318220da460181a12b1649fa02dc04703a21ad433b93c900b604cc60e85f518661644561951d0f861e741068c292686304424d853d143d083648f8a1e826717d4023805b2792139c09981d10d6a19dc248413380b6011c0e886b50d1219e433b93c90d06124c431940d0666083416f89d5123e448409982d489cf2adc2498c148923285448f9451183e4d1c60443efa95e0c2ca08422d8d9a2cba02dc05b008e074446993c907ce08b499c89ed13be4d1c4ee422d91a61ad40e880470bea0f9c33b805b0d1219e49e483e3000e019c116945107de2cbc588934716050fbe34183ef0f9610468908a9687df0b64099836796322bf45e08b0c82671644a068211026620241f796632a5e0cd421b880f15de21d43f79347270104ce2b2854303e62b2a02dc0470d6a19e433b88d3279217d41f3805b13c207cc1fe405b8cee247c4d589ed13c60b644ee89df08ce0e7c1ed89db082253d2023c5f5008e1ad434488d300b62c7459b93c9162617dc1138543157a19e45688b31273204cc9ad919e808f016c35a868911a64f240238c17187630ac6108b530a86083c61a93df2bfe1eec61b910f12a208f2023c05b03a2234c1b3820f2aaa1d443e093df1b0e0d9c10781d12aaa1d443e093df008e13bc46993c91ad9011e842951503a23f0c02c80470d6a19dca294367808e016c0e888d3279235f46b18d9f26724d1c69e4047808e074446985f5069e2ed45a98aa505b210e2023c683008e17d41b3955127c6448409b43678bea011c1d893c90c96499c0a78256808f011c35a92bf2b62016c33b93c90a5e442c291404780b64f2406b837126060d9caad817d008d04ce59b822716620aec593405b8d6a19dc48f84911e6a26ac02d813309ce044c95f822e89cf1ad433b84911356247c0e888d30d06274c1a785350d7a16d450b82d908722ed2248c5f5123e074435a88d3279216cc3e1879d0b9e139c53089ff08ce10442488a488b9f) (q (ReplayFast.packedGroup 6 0x21f454e805f159101562fb822700aa10dc08f40558bea17bc02a812d00ee2c9c57a84870b262cc203bc077023f21dc54d805f158d01de096891d11222b3c551805f8a66115c4af855f125d01562fb86a10bea016c2f7868310fa01541d1847b05c62b2202acb05159207cc02a8637041901569b3929c801b00341fd40058bde0012021c8d900863c240ad8ee2808701cc125804312320c9c264404382ba05947f183271fe501062fb8a64800b01dc0028a6100ee00142fa8a1108de297a014c021064e0b52002c0770d4201040028029001a1532014d29b08e217d435080470d0613fc24f839d07620dc44db837309be55245ca81c70a2200a4a8a8055064e0c84b428edb00023d6402f804329ea235c201824d034e047a126cf89048e3b4208fc0e101220934376810780ce591a02fced31f4205947c34005808217d403b813700be49541d883b7075211f402f83a9076e0ec492a800500ee04dc02085f5020d017e08f804100ee017c00281370d061a84b1a824d04a228a2126ced51f6605947c4411f80be01dc09b8021000a01dc09b80410bea49541d883b70752000422c810789a20934128811e80bf011c03b8137008217d4350832700be041c1d49066820f01dc00289f100ee001402385f5008204dc193805f1452041ca8982511f663df40ae8ed484a308ac5044107891e090c11f824109a249cc00e91c280bf49848c88055805e545411f848e800b011c03b8137008217d4350868303e6015402f810707520e741d1838d0722094419183272b7e123c1f792610536001423c92950aaa192c28f85a911ca335c16b82c8800b56fc0b9830310be036c16b800503be4d9c66b82c999de0ebc684429b837a06dc776830284a304dc02f810707220e341ce83a90bea17dc350868304a256fc19783ef11ae12442804251808e07cc09b8321091e54541b44107808e07cc2fa86a10d0611ec128832127da13c424783ef24aa0ec41db91db172a041c28d84da84a31a8434195bf09c5047e0398a5514ee285c107838b05b21cb41bb825114920ac430883670e35017e02381f3026e17d410d848d00bd041e1fc8cd71491017e2fa821b03e604dc2fb86a10d0656fc02f83030602255c300829b091e0ea4271405fab7e011c2fa821b026e07cc2fb86a10d0619fc16e805f172a0c141d48957059101560f98077026e01042fa85f70d421a0c08f81072b7e015427183a9073a0e341c8848f07de235c280c501060a0c044ab81c31dd9140612f91d31469138e23d82e387de138a02ac5f50d42545427185f50d421a0c1ce83a308f20d5c10491370b52087c16b805505c600143a893670f82335c9a28a46892356fc46b8c552d7e0c1433f895703863652083c0770bee17d40208047026e047c0f986a10d060c8c19093ed092213c41d483a30722227c0838055043e11e489b44f1aa2a138e23c8b948923123c92a83b1076e0ea431b847b049a22c41f7824523b61fa47dd411f808e07cc2fa821b023e1236190848f24aa0ec41db83a908f90dce4ab837288fb000422cc21b29ea3e847cf8f9b0ed63e7208fc5f5043607cc2fb86a10d0656fc08f805f0606255c300829b091e0ea41b9cf3b09b50a6e02383272b6a0a6cb7b802080bf19fc33e82dd05b62e541d4839d071a123c47391d300bd047e02385f5043607cc35083050602255c08f867f172a0ea4164c48f064e00820f9c24323f21e02020c5f500ee048c020849f2d7a11542379434808317d42fb8077069e0104b5e8455286a198c1b940418d420e741d583b100ee17dc2fa81f302461a0c238929b09fe552428889b705c201dc023804112323c0c193815f207d010609181631dfa3c0477f88fd0ee61bbc0208ec902c244ac28141f382460824a8a82c908e207cc24f42c9ad7a1154164943504564d0492e4455825a283a19ec307067a0c1221ac545048a3e1c7d0815b1ef50fee2a6813686ef083c1aa82e30ea21d4c3e085b080ef17dc2f7807685ab0fec48c424fa512060203bc077049e0ddc2fa805b071210d461582d51afa37b47928541085e367cae48d9885ab17d402d8377071210d469e84f50bea0ddc350805b071210d422a82090d0611e44db8d9f1b3245a430c82d5172911562fa805b086a34f4684812d18560b6417187530f6e11646be84f511725784645443580b6083c21a8c0b17fa04b41aa843987d619a421c4435841e016c21a84552aaa1d443e0952b1a8d1156677812303a202c46a38437041e50a46a64435825a0b6410784392aaa0d543a887c11a250ebe21c83551a06153ca0f4389986e366c6a4820f025a1cec4bb43778d0645d42d042e7886e15d497d927e849f01dc12785f50bde358c6b7820f1ae60b9c67d82251ad90b9e60b8d730d2e35b46b98b7b28520ebc21b8d5c849f01dc2f78ba0840f083c5cf4125a0824eea03bc5f7008e01dc35885f5024a016c1038b57172e2ee4115812d0b2215ccaaa824f0e95081e2fa8077024a016c341820716a20b9c3a887cd2bea2eda173c5f505ce16645db42e7808e016c2fa8b91025a2d445b2955504560b6434d86b1049e1ebc1c482eb027e0b9c232837724750e263ae87cd243e0dde30f82ca85cf011c02d85f517221ac434184df09ba0e8c2a08f2517563d2427a88b91709093e16c869b0eae1f1c2f382eb0b92119409f8726840f) (ReplayFast.packedGroup 6 0x14252950f1fe200347818159207e0c8c19381910312422c48c907b1ec240b4b1b800320e5004e0a384c91dd5003602a8013001a274a009c013257e003416680130a5e4454239933924f604f202ad30300270014252800d0026277421f81372a3e1e543ab89d513ae051c16c916f1f060c2c02a4013801a001427589dc801b001400684eb0026205429c81dd1bda3c9492485ef0a8210bc1138b052cc62c32009c005001a13bc29e85f50bde004c02d849d270e11941a781d116362ae458e85910975016e002800d0bde004c2fa853d09de016c97f8b1b15722c742fb82d9044e0244592405b800a00342f784ef00b6121458e405f84be0c0202dc047000a04c400685ef0bea13bc02d832303ba06242738b1b025e00cc449842480b7017c02d8005094a14f49648131001a17bc00985f509de4804092812f006612140358465094e0384b1492b1254101ae58d82d90b2204c4060806b234503867f381651dd1030616c846507b60824ac887eb07f902462c881790f7a1fbc21d846500d70d3ca28405f800a003429e84ef157207746f68f252492150421782272cc62b0a02dc005001a13bc25284850e9d01569b084cf060500362fa800c80271a6434e8abc801b015400284a500be0034a6e9361099e0c0c563400d80b6015402f8005001a004c7f485f7044e01ac95c83d1158d01ae16c887110ea1a745768467025a52a438587590f461f8c0b4916f05d612dc25c80e7034e0a54209919b0dfa5b44324405f8bee0014252805f029e58440bd405f801a004c0238fe900d60c8480680ed0122017c7f880ad1e3209c439a900280bf011c0068321201a03048cb927d1ffa3bac78c828904f2017a060d00d018a026c7ab80ad1fe254847fe8289227e011401c902107623baa056cf57201a082490693db04f502460068227012210bc10d8ff100d60c2c00280ad14a2082c16540ad80aa1a0c886406b80d601543098f188123086c7f88f25204610dc528406b80260cbc162806b24aa484ca2c406b801a004c19780ad1fe20b140488fe9203e3bac0738f1904ee09ac7ab806b200502b6162951524fa09d401092b926f9024601b912f1dd600f401c8ff104e63d5a02dc00d0026015400284a51576030407c8091065e016c10885331fe209d49454091801a001407c84a500aa030455980130d0602b455c863909822afc56182270c3240a202dc00d0026001407c8fe9094a0154060805b065e14cc94582771eae067c070809124261bc477586e7234103e625294dd26c2133c1818aae8183086c1998ff1029e006c80e405b801a001425280c302a2016c10d83331fe1016e06380c3018a0154559801324020302006c0132402015400281471566003410d805b018a030c06380c18c0a02b455c85391bda0634948405b801a0d5ca8a821b00aa00140a38ab3027e004c900927d00424bac02c937d03ee14f495c8f4b04ea089c197805b09aa2abc5f48f94801b00140099201018214e45f480f9001a041419782bf2021041600281472402227c55740f98a723c946f680c5020a03e4197818d0335030602a8005028e2acc09f8013094a1d3c056832f018203f41628333294503060098005028e2aec02a8ab3094a1d3c056832f240200349888227086e030481f96bb05c216547c792b902622abc13595d9025d0306559815302b203047958463083a107c11d8ac28183014490993871f9e0d5455a400d828e04fc19994a3207e484c0a9800c815b04cc02dc30b000a10dc1408ac28027011c02a8005094a1a0c1918327139607640ee801300b6051c0a2874f015a03040ca818b251609c41828aae81830014252804703ba1a0c19183271396016c3a781470396462c1138abf04062b0a056cab310ce0194341925326ae03040568ecd1eea0554074828b0002466c0c9840308625aa42318f768183494c2d38fbb21920624b0992eb206a426c0fb8725217502b6056828505120a2ca9090ac815b038c89f919b006e00e420184310e0a118c795405ba03e4034145805b1fe2494c775935700bf5ac47ab405b851647347ab925503220d0c1388eeb24a21ed2009c4a51396086c02d8ff1203e403414591cd1eae49540c8818b015a3bac0068fdf006e03a4086924b00f2004c371405b828e2a5202ac6830bea448454b87cb1545003610d8f831f42051c1994005800a003402f8005001a016c02a86830f962b2a03bcca30481016e002800d00b6017e2fa8b1080b700340028aef00b62bfc55b868300ee2a7c02f8b150c164f744ef40778bde2c4a02fc3550b362c6202dc005001a1a0c02a93dd07a22b2a02ac00513be00360028055001a192c4e9400d8d42016c006813680b7016c02f84f50b55017e2f7805b00be17dc113843713b5017e350805b0bea017c03b85650bee0e8c1d59231093e090421f8fb31fa227942e192d51fb901de1d183fa80bf1a84341805f08e226dc85985f7044e2794006849f069e0e7488189e30b8608e202fc137087e3f5a02dc05b13c2232c4ee405b8bee276c2fa82270bde275440e882113c627941aa840b13d90156002805500ee17dc02d86a10d06017c29c81dd27aa37b479281d117d215748d390370bea088c30988d723c60304af483a3230d017e550888b00be0ff203bc05522ea130a02ac0050d06159402a8f490821015602d805509ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11e27e9338806b00d444b967480530c44102402193f20014010801d26d244ba010c9f9000a46e4195400d9bfe1af2002c2f3000317bc000400383ea4b0a000c0470042495402a83272286516401083b700420ea40238005001a000c014801300424954252881f018217dc02a832113f2450c07e80510bea44bc00f8001064e0432000c4a500d648cc9a880531fba00047c18fd71f9e3f447e4829927ed01562fb80050052004c06084a50042207c92a8003001a02a4909912f00a249f400e801f047e02b40359233016e015402984351f6502de0238005001a000c01480130042030405485f5094a02b407386b10a8249f4909925500e61a0ca2c918d0a66072c967819d01b214743b485710f662d14386816a815b00841d48005001a000c0148021094a207c00980c10bee02a4897801d047e49f440d85f5076e495405b80e70a860b2c05681470966068488140a9808e001401480210026495425280c5018e03fc07d9153048202a407c81050bea0014014801301821294010881f24aa000c006835727a20e5c086c05312d6039a082c0c3018a569c08b8205063d03e6b1585f52a2902a60148005094a454c0108013015204dc0bd962a815300841d880c50482001401484a522a6008407d80ff075217d4002802900260304006881b094a008440f9255000602dc2a2824501ce411c2b590b2804317d4002800d01f2041405480050052004c00680030bee039c07c81050b22083c01081432a3a1eec3e187c5221e1edc3aa8bc719ea00140148013018210dcb5d8f2b1822057caaa410581f2011c002800d000600a400985f701ce00843588683018204146048ced1a82051c1158437204658d48594105800a00340018029002617dc07384450a8636a400280290026003400180e7088a150c64980050052004ca8f87970f621e6c36d800d0006039c2228543018207cc1f282e71a2103e6002800d000600a400985f701ce0e2407c8d3d06b6150c6cf40f9800a00340018029002617dc0738389041e008425280c101f2302c6778c6b028e10dc0f990231302423c9b08151067a099c94440f9841e119c096941f07d60b645fe40e78162119c0738d7d1a06083c09683ea81cf1a640548c1f2a3e0b640a3822b26c902a623b9528804317dc01480130006003400284a5246209049278151004202c4060951f0f361f040548d7d22be340a054d5292312307a010c005094a000c01485f7249e054400980a92a2a4df40738a3f0041039e00284ef083a02a4009951526fa00142528003005217dc9278151246209041d18359001a011c0108327195d02a600284a5008e000c01485f7249e054491882410746004c0068709064e4edc20e80c1132a13242ce82610ffa3baa009d339008e004c35885ef23f208fc1008680802717bc02383b10d62039c0548005094a14f4964802900060034341839d0e124ae419383210b6a195c90084a3026212541b0812f278223844ca8637041e31fc277801309923c9c7848cb11855039e07380a90b6e4ae2073d339008e017410f81f903f61ac434040a98152088205bc81b1fe212cc84640a98a5e11cc0488003045e126a048c51d21b6556c24e405388aa5af411581471ffa3fe47fb8f510ed63fea021c89f060500a62968005094a024401485f501f2010ca8a805326fa0082029c0290bea011c021821b251609d4226832e808703e42fa80a90052161c00284a517d2011c04885ef001a20dc02981250e120c8427380e70086156446b4043a67204dc0cd817d016e26540068005008e59440218013045613ac63540b7801a00144ca9651016e051c1238ede80a700a42f7812501f202a4014858d000a1294048800d0d061c2435e894b00a6008207cc029248d039e00284a501220082054c02907461632014c5f5005207740238327000a129404885ef001a4bfc16689550fbe08fc384806b2d2d00a600284a5012217bc05480e1005201ac1cb84490b0900a60068047003e0d5c898802881c3090406c89ac8153077c0ee8047064e001425280910bde000c00680a924aa145405593a30e1102a698185ef008e02a426881dd064e0014252809101c2011c19184e703ae0c9c2f7800306ae494c9e883bb0bee4a2c40b826f0c6e0aba070c4d1001a0014384807301c2083ca1a80e7028e2852073cf7f048a3df2070d43108aa5af4a1a822b2a2d02a60ee8005094a024410d930329ea039a02ac1bd2ce5000e3258005094a000c29b809100aa17d407085ef20c21b1c22781df06a653d407c96292562007c1af80a881f304dc073d071286103868ba80028123272cb0885868007192c00180558bea086a001c5ef0c96024400188c10bea01542fb80472a320c8400294f5094a4a240a880c11f42422c8368ff105ca115202ac5ef0c96024400188c1000a030400680e120e23eec1228fb30bea07cc02a40e1a0e23e82060c4eb09de02c2048c64b001a23042fa8005000614fc3418f49094a4b2404880c1043604b405884ef1fe2051c5a540c1841e1c62048c21b094a01547d094311ef612b47d1842700d60d1c1a2910a80d717bc9584003918204dc341899b000a3d2400184ef16c5000e46081370a7e016c2fa86831e920034001871b00a9016e09b925523de22fa001c68300b6000c09b405b826e4df489092f080ab083c5b24003808e) (ReplayFast.packedGroup 6 0x5a7474b40258d721a1c0df8025020b495445f40258d060bcc00d8105004906fe34381370d721a0c35b81bf05e600320dfc6850d061a1c4c9417185e63e2a082cdcd1c621ae434386b706a2057c0df800d02220412012ce310d721adc6e6835102be0094006408f83ba198404741698d060bca0acc68305ee38c4b60815f06a20094b66414b993e326c30c8c96812b1a1433986831d32582c4c8404b8ef605a2015c4c70029006e342802b04360a6cada928900361a0c34382f31c8624d40078b9109ee3a5c1dc82791b9a0a7446e8159020238c2015c4a50d721a0c343802b05e6016c1dc811280570b8c20180d700960e5400d82c5057e00ac2df84a50d721a14337866d0d061a1c35b867105e63a446e682a7070e1dcc38981591c620c94746814b1c2a4964a718155104a1b3c2118171001a175caa893e30129052e4ab814b1c4a042495141598d721adc0af8159001a469c70a42e380360b1415f802b0d06235c1798dcd054e074c1968e31255a056470a42a78d721a1434186870d6e04dc153429b8bda012a00dc2e305360b0435b82d70d060bbc025866f0cda19c414f94d312b2175cb3e896d1b2a006c0a542e385360b043d4804b0d061ae433786b702da315c1a0963721fa59f216bd0e70fb1012e3428683009617e216acc330c3e30ba140c2810c4e185c6d442cd9b323db46cd42c9a2262a22140c5bd1b41012e14080fd2a320b0425286b90d0a19b434186870ce2196c1d8865104360ee41d484df0fb6044c3a082f72c060c9c236804b01a624d4b4188b0857724d46fc42a793260032140c28105820a6e342821b117a554a140c2c12a3209e6341868504360bcc6e68e43000e24d4123800f154509ce6e38dd30b863772133c5bf07cd098e3498619057625849d5426187024222128c61904a1096e0d3817884a31f4c4088d28849b05f42998173252223aa11dc0e3056d08be1b28902844304dc113843f0dc103360dd926a81930324066856284230a9c12d8640841b32ec589820d1ae61a0c6b682111aba4c5c1108d63041e4f7c3de8c7714c21f8c3e58cfb2bba11a46b742218bea0832108c10d041b034c106800f1ac508365d0820d1aba1a14307903714c108361068d6304222e8430792b914c108460698d2709e608346b18ba1099629840ba81cd04120492106c14901a5082e0b68cb30bea32ac105820d0bde32b2106ccab17c611bc56e420b829232ca083c60d06e901f603e8106840701f4229420180fa23320fdc07d23a107e603e83dc83a301f48b6400b80fa002a05dc07d017506f603e9718834301f44df419f80fa409a0c6c07d28b905e603e921682d701f4364416980fa1c0a05ec07d0179051603e877c828701f439f411d80fa466a00dc11b023a12940888143098a006a0a1c5cb0227044c74b401b823200c4422811d28860e5403e811d0236042400d802f077219342e580071d223a546e68e9325c2390c07596ca827b10ac0d1413386aa083c21c412f85520a74194412999aa329465a40b984520b1c05c888f0c164c3c2288654824b04b4979411f82de3812089c16f1bfd0416af5813681cf0d141a585e4818335f458d822b183d021620e940a810738246de815d1bed02065478a8b0c322a4a03fc3f527a6067c089849880fb030403e86a901821a2c34888ec80fb039c3fc87d1020a047c992807d001e030203ec0c100fa0204042807f010623ec04f88410a6605f43c286bd1bc638043398e291c46108c89a8789073609b4a93411f8ff21f442f98085010626f430185990635041607387f9020a047c060800f1332030400781050ff2047c4448685024a40dc42541258ff21e1c042807f130e4bf442581751279047e060800f0fa20214041933b134a183c34293dd10b504163fc88c30fa2020c042933b119d039e0738929010a020c08287f90fa224c499d8924820b03048c7893081cf041408f80e71235047e104882d018207340ba88ae820b249408285f3123504169ef932b2601039e107886e81830304073882c8183039c49680e7020a030208bc12d0161030645780c10a6623bc0be8f5903361c1ca2595b1088e1c1c03e918d02fa3d643c295512bc614cc0be819b231a05ec292937d0cfe0a0c4368302818311a448b8929014e243449280c1126103e62bc896681cf039c07c810d8a1a0002082c785261503e642a89c1119203e418580e70a720774042808312120c5418989d111d21a5c51289cd2986182c163867304c6118404d942512a6197207cc0e70a72077404189d111924c44a4589cd11422684107859f1381039e07380010d0603e43c293dd107a141442d88392ba2209a07cc68301f21e1497340f98f0a4f7441940e79212270442a8533131a27440408085040a05f40b9929111d21a5c07389cd29864e743398e292c16108c47540e782fa2744040808500fe020c3218619018228944a1830b014e0504182898b1eb50306042807f010625a497e40b79c0e37f43228e0c815b3ee480281551e21014e6bb86190cbe3f6a023c04709fa11c44269302808f014c00980470c164fbc95c82f30c51011e009804706de17e2054d1fb0505014e1cc805280d7101422040538026011c1b7834f00a6011c1b7801300d614f4adb837106c2225c4d7406b948601560948a3a80a7315c627942d18a1004e27e80132811)) (q (ReplayFast.packedGroup 6 0x22e07886850d0624d4165911123e20a2c20481b5031a371c01e81bc805b0034005801b1bae398c7428e4d283609242e6968e801b1a14341800d0bf1004600d86850d6e07d4054400d8056002c34285db001a086c0088dd71b8a17546ee86450ae62ee2008c5db001a00ac00580110baa1a0c342821b0b7e0eb4016808b0c8a394c762824b007a24d42ad8eb509d24b92045c683044e092c045402d9d823abc726828d049600f409e86e30dd21dc43a3964504763adcb458df280231a142ed800d043600ac00585d50212012400d800b283616fc0088eb51d5a394c1be923f027900461468645044e092c724802d1c8d003601585bf0016006c35b80110baa37740068dd70c8a0a346e980f11ba200b61be91bd0ef10046015800b00223abc2ea8eb50c8a089c12580e51c9100462ea802b0b7e002c342802d02120044756803f06fa1dcc3bd86ef0dd64b1c09e8df50006394a008c02b0d0a1914113824b02d2390c7478003002237aa084c68305e63a52016c01b0d6e0036006963704f900ae00d81691cf5003602e925a80170ecc337866d0ce619c40058419083a449a005c00d0d0a1a0c0058e4f07460c442fc400b8252002c006801b02760e8c1d580490056042406f802d0dc6046472097371c79046600d813d1cae091c18f402d80361adc13e8771236605ac0d686830d0e092cb4781191cba542c01684a51cce1ce42be81eb176105ae00d8e411c7a38fc12487748213006c08486e30ee246cc0d38e411c9238f40b580e904920a5c1568e52834f006c0d381ad9d02395c73f8335048e0b9a0d3c24b2d1e046472e83352c8a542c01683831cc212947338415011a0a6c734402b801a002c094813b07460eac024802b03fa46e2084c01b02ca38bc09e8e2a81bf040c447402b85520eac00d86b704fa042437180df02ca006c35c86850d061adc09e8e2f0376217c49a802b015d04f6125885282130aa41d5877102d604247378e712a1600b419a9645094a39dc1c18e73039210540468817027a39e20b5ce491c8e0cd4b22950b005a0e0c72584a51ca21054046883f0536394a084c77100c6006c0f881a71d0239fc19a950b02d6129425881092e26384a0d3c24b01d20a1c9028078827716fc07541298d061a1409485bf0bf104a61d18dd3075637440068dc51bb2006c6e5800b0d0a19bc33686830252371c71d82ad02760914a6f413baa16591401692bb1baa376c22e81c9121504a60068dc500361a1434186b70252113c6e6963704fa06fc177412980161a0c34285f9001a37146ec8671004a0cdc8fb92588233006c740968f1cbd002e1d9800d0016037e341808b85e6390a036c1b50826012c016400b874603ac2df801b0cda19c4188806d1b96373c6e983ab00d2374419a808b048a371c2ea8ddd082a0e0c8e7800b1bb613640da86bf004a15946a5408b80da0eac6e880eb0746374c00d8dcb062216fc006842f0d0a1a1c113808b1b8e0b04b47872b0ef600b4a858ddb095e4aec227857d065e453c094408b9ba60eac6e8833500d2373c2df866d0ce217546ee84150706473c0058ddb09b21afc2558b188017006c6e5800d0ce2022c0058dc30afa009419b927924b1022e20e800d0d721a1c35b81a7036206b46e18dbf1b82040c2be81190a3e118c19b813b07fd01b61d180eb0b7e006c01e806d1d023a7c12580e9051601e437186e923661d1cb478e5f0baa3ad410e82d71ce23acc04582a3107e46a471a406d875600f403180eb07460c442df801b00da3a7473f828b049603a403c86e30ee246cc06f8eab2d1e39742ea8ead082a4d240e892bb0afa38ca06fc1b505c901b62df801b066a0c6c73e8321048e395c2ea8e8b02ca38bc0fd80df00da37f4b63816f0afa12ac74441fb8532006c0fd81b102c6384c6fe811124c50c8601e85bf00360c7c371877123660e0c17384151cae1754745431f803601e40b280df1c5e058c0368dfc86370cd401e85bf085e1a0c343824b01d2089c03c86e30ee200b41c18385082a12bc8a7848b16850c462df801b1bb23a1c75883ab007a092c0748ea900f20cd4371877123660e0c20a8ec50baa3994173c1ef289d0b9620981a085c705bc6fe42a7854e3a2a16bc1b5082e0682160cdd11ba63714b2a8dc6854f006c73f8e811c82595472b40df803603a406f8de881d71a1434185f8809303ac6e880491b890a6e35c82ad0392341409e40e580361a1435b81f52c6e02a687f821a801b1a0c179800d1d1e017400d86850d0e1adc10d835725c20de41f680a8801b006c342866f0cda1a0c34383571cf6373401f85f907460ecc2df8e911d2e003400385e504925cdc5d186e3081a1dc4749950b094a2c8c2279218801b1ae435b80e502c6003213ccb0b06aa2bea0dfc46d126903ae01f803d1c8d039602c925a811f22dc6a140258d0a1a0c3438b232576083c45b8d688037009400d808f064e0a9a047c10105ae078200dc025011e06fc080801b0d060b5c17b96c103d247d474d80e51bd620d4aa982791d2e0e941d98e911d2a03ac6678007053a45ac160873281cb1a0c17b868701ca2e3474b40e58aca0e941d983ad0af61bfc74a80e51d1d09e635c86b702ba058c70a94eb0019023e00d86830d0e0c9c04741bf80361a0c34383b107720ea41db9255037e0c9c3308e96837f1a0c17b96d92db6) (q (ReplayFast.packedGroup 6 0x19c401e80eb09b900f60068009007a002400686830d0e212474b40a9801a00243368671015204246ec84dd0079042600680090d061a1c42480a901d700341d094e28153003405480bb87663762054c01b00121a0c34386b7007a12940b78dbd022257a49be828308b62e6201ec6830d0e116c132400daafa00f4006800900361adc32e81090d0602a41d282f31d2d02a6252801b0cda19c426c83ad02d23a447478e7b066a00fc2f0824b0492390c92f8006807b00f400686b90ce202a470f80b7a6c21492054c01b0152506c0318009007a190c35c86830d0e143c2b28589139638547098e1d1c420bdc20483230882385c3c6828b017502a6004801b007a003432186830d0e372c6eb8ddb1b7e37640158409074a374c034850f26c215946e094dd088206bc6e7878d05160512032c0090c86006c7428dcb02423a0a01ec13f0cda19c46ca800d0012006c35b865d0c2a00f4104806501521a0c3428d690d7219c46ba964117d902a6341861500361a140a48d6b232a0c2c4c2816c80cb006c00486b70cba1a1401e835701ca497c00686150c861a0c34380651d7e376c7448eb31cce0a242038249056a1d242f680b70b8202a45e58b0a816f1a14343868f0d4e1fe43de91f1161a1d14597406580ca06cc25980b681cb10a494740b78012190c00d8eaf1d02374c72f802b08120a241248142807b0034004801b0d6e197430a86850d0600f405b808b0baa090c2f1827d01ca24d416594e109663a041258dd281cb39442598e48816f006c35b865d0c2a190c35c86830d0e17b405480b71616034c34c859117962bec59d87990f9249342e2837f09663afc74482890e9102de00d86b70cba18542f680a90d0e44f435387ff0f9a02dc5828b0d0b22538425985c4816f006c2f6913d0d4e1fe435b865d0c2a02a435c862b016e135c3cc89e6816f006c35b865d0c2a1a0c05b8aab06122bc4acd8afc816f1ae4341897f0b1207741d282f72d9102a634286830d0e2cb458192e30d4e52a43fc403d801217b4341800d00361a14343803d16222c5c57f913d0b72277c5778309153d00f600d800900ca003435b865d0116090c2f1827d005a0eb401e8dc51c9a39447208e3f1c92391ca0d81b308124a348e791dc807b1a14103402d803622aa006c6b90cda1a0c343867109ca1614006813f09ba0992015c01b0059003600d802b001a00b6a0d80f11b9500ae35c84e50b0a002400d86b70cba1a1470e8ebf0056381c0b784a509563abc2f68429072e5b1c1ab8e4c80570444343937700361ae434286830d0e1adc9be95e91d2a3934b01828305ee005449a400d89ca1a1c0158ddb001a36fc2048567005a36f408893772bd237440d28dba805b05bc24484ab1ba20e746e9402b805a00ac3c886e70d7213942c2801b0cda1a0c343867104ca129426e84d902d239ec089968902224df401f813d1c8500b634182f31d3100ae2b38409244a0022006cdd91bae1a1c6ed936d0ace02c2005c4e902dd0026006800b003603ac2df8009005600b46e58e6b1cae506c3ba91b30dc6006c34286870ca601e472080370076545409c8dfc805b00ac00480eb0b7e0034005801b0d0a1adc016821b21fe07b401e941b0152398c14496672d1902a600d941b0d6e1a1410d90ff03da0074a8a82270b7e1a1c0548079007604e46fd80b7056a174c70240a98dc61ba48d987472d1a0adc1438e54807b002435b801b0d0a00b410d90ff03da09fc015822701d616fc006800b1bae371c322968d1bba1cac2e9877b023100ae00480eb001a002c045802b2afa006c34295150b7e1a0c34380632836092473180071caa0b7c17b8dfb02c6057c0aa8e651c5a38441d683a5064647f472e8e5f1cb6399c203837d036a4522004c00b00361a0c01e81f723624b8401b805d00b200247428dcb1bd239fc6fe941b258e0f5438f8e8102c60e947434009801200f40fb92e100b2017401b91b101d60034005801b0d06120c05482491cc6379c72e8dfb258e0f5437b871f0f26397c0b193b90ba60e9476240a98036002c01e91b1090607dc970805d006e03ac3418dd71b76374496383d50dee1c7c3c98dd32772174c6ee4009807a46c400581f725c2017402c803701d6003400d8683044e002424180a91bae36ec6e88645258e0f546ee871f0ba6374a054c0a9078e37ca054c5bf0c8a02a472e8ead056a174c75140a98b7e043c37186e50ee21bbc1be92c71bea174c6f8400980363a146e58de91cfe0024087403d803600b4720800d1cae07bc6e5803d0016506c74286830116089c07585bf0d0e194c11a82130dc61dc48d9823328ae5a4484c82d90ba62c2c74092e506fa1f7434e84670676468a016c00d0116089c07585bf0016006c35b80a901ca375c6e386452d1e3774395802d0ba61dec14181199ba659141be94fe81cb03ac006808b044e02a42df800b00361adca0d80e51cc61914734802d0ba60a0c72f86530dc61dc490d837d1cc25a2c72e40e581d600340458227015200f42df91052d1d02a62df800d0016371471e8e4d056a191472485d31ca5022e04580a91b8a092471e40a984960f02045c01b1b9639041238e56805b03ac2df86850d0600b4006800b0036089c0458dcb1c82395ca0d82350ca624d434886e31e6246cca2b408b8b7e19140458dc51c7a394c15a85d31c91) (ReplayFast.packedGroup 6 0x16241da8586801b003474a800907520ee41d88e911d2e3a3c3b592551bd500361db80098d060034179801b1b9a39ec336802b002219c4004801b0d6e19741d984df004a1294016806d1d36020c003400d801a009400485ed0d95009633980250606006c3418985007900ae02580250d7219c4294800900361adc32e85ed001a1b2c004801b0d6e1974008802d0bda08441de8615001a1a1401b8559005600bc2bd83bb069e5a2c1b6827f0e0a022c551932d154d00de006800900361adc32e842b0a821a0c9678bff065e0bbc04a402f80360cbc0ac402b801a002400d86b70cba0044016842b004a1ae434286830d0e19c425f83cb077600c41ab92cb2bd6022c26b89ea804b003428f802d003600ac01780250116012401b941b00f21bac3c98064806f00240178025009200b4045802b001a022400886430036117c042864f050a525c153402580120094015800d038600b4321801b0d0a46c4382803700b200ec22d83b324da129402e92a51cca05bc6fd403b801a002400d86b70cba10ac7c8402f804a00242f6800d00361adc017402b804a00242f6800d00361adc015802f875600bc32e402b8012004401685ed1baa00346e8802b01160b046ee802f8856495a015c0090022374c00d8dcb0d0a1a0c8d88dbb0e0a038c02292dd07a60164378871f1b7a1db46eb88e3017500960068009002200b42f6864300361ae434286730d6e19c401786150d960c0401d8dcb1ba6371c6ea8dcf00d20a2420680250c9e086ca8a803f1bae09fc0c38dd10056062c1e7825b1b850096006854100361adc6e2827d0049017600d82e31d0d00ee01d80090bda003401786cb007e19cc016808b00361adc13e9244807f19cc180801b0d721a14343867100ba0d5c10d95150e0a4f4405381868077018c3398009002200b42f6800d005e1b2c18081c30c86006c01d803f28360eec035808f1cbe39747318e5b1cc2101c14583cf02f206c437c8e10811f002432192a480d700441dd8009005a17b4006802f0d96190c00d8e851d0239fc73e8e6b1d06395c203828f079e05e40d886f91c2500fe004864f005d00ee01d803f0072380ca1f8dee805f00340e18089001200b400d86b70cba117c04282af0012006c35b865d08b600341d9802d002219b4338926d094a137c017806d00d639ac73c8e550107105444e406b8012006c35b865d075600b40358ea51d063aec73082492ca501b60088eb123ee047a035c00900361adc32e83ab005a0ce447e87730ef61dfc37587f51d163ab4734803f2e6d00be01680111ba637546e48ddd04e617ec1e1402d801200b4008866d0ce2012c03585ed047e00bc5ca406b876600b2025c00908b6003420e801b0ce62e6c96781a3065e00f63428683132100b600486b70bda4ada012c6850d0601aa008c01100360094016832f2d8100b61d1801b00121adc32e85ed0d960032012c02500225b041918dcc804b004400d8683130a5b02008c3a30012190c00d86b70cba506c2f683a5073a00447548e871d7a00fc0128e4f005a04f409086e91d721d1c05982111ce9009600d8e87001217b432186b705864a947324011807a0094252816f003600241d280110d0a1a1c025821b2a2a020ca83806d00b21c12036c0a726cd012e01e800900361adc32e86150bda00342a086850d06012c108827d00d724d48f882ca809700440ae8e0e807b0094252839d074a0044025816f0036506c3428687007a1e44373806b00f2020c16f808a8097006c00486b72406197201ec01b0012506c321806b007a012c004864300363a14a478e82807b0024321801b007901ae01f815d1c3101960048643003600f400d941b0012190c032804ba54a3984a478e62807b39fc9528e5c804b006c004839d074a17b4a0d86b70cba004434286830d0e03942f1962906ae012404580790dd61e4c0128b230036506c024808b00f21bac3c980250012190c2b2803d009601ac753404b8036506c04580790dd61e4c004864300ca523c9528e62807b057470d40258012190c7548ebd291e3ae2008c00d0012006c35b81c709a6004432e91c701c9004600684d3038e002400d86b708b62ffa006c00d07660034004845108b602a400d86850cda1a0c34386710212136401e804b011e08bc05b85ed07562c8c012810f002239fc73e8e811d160d5425586bf1a5d004603180e90492004472f8e5d1cb60a2c03640118036090c0088e6d1c8e39140368e48821f006c7448e510492399c1218010816f0024327800c80970034004864f1d8604247588413007a3a840da801b1d0e0a2c05480e900c6003400486431d8a17b40fc810f0b8600fc73281a104860044016403d8ce219b408484d9001a0024225845108b6117c01e80a900c6006c089864f0bda04647618e871d623b1420b80e9051a02dc70f84b30366012c94b40b78d7219c405b41198d0e1a14341808f128e08bc0128355016204642769403113e0bba08cc6830d0e08349f98d2c822719c4336810909b2002400680a9021e116c00d86830d0e0eac59180251cfe092472391971cb9043e1d58ea882130e8c00640eb8d0e04da01ec00d001200f474c80eb021238c422d83b31d2e15a41d18e971d3219b43388e9109b212ac65b41098012003401e80eb0372040c22d81e881d719b433893af07660e8c26c403d8cda)))) (q (q (ReplayFast.packedGroup 6 0x52403c918f0fee443c3ff87cd02da005400586a50a66467404f80251292163c6478d9b02fa4a44053830b113e460414892b2814f05f40b99135028200a4182867f0cf219f44c591b726661b3cb3e80e7259e3ca4af14025a31e1fdc88787ff0db656bcad295ad004a006a04fc68b02921a946c0947b132e150418588f518fd01e60b68149013e03ac03c8d84813f05245de40798aca14cc0a4816d18662ef4b35809f0c22029c0078d45192640e400880791ad5027e00a81491b5230ccb3588010f6e369468880bd086e07ac6b58c930ade1b740be854111b6351203cc2910499006e0a480bd01c5005600a853900da01e40a4846d16ed005601681490e45002e00d8aad021600542f982270036042404f88a309e627b435681750ffe200457e86db0f6e002a085c4fb0029027e586801b802a042400d85f3231e089c3ff87f70db6443c085809f074e043cad68567040221c40078878821f2c1c0078af6813f00542f9809e821700542f991f1013f17a4013401b802a006c0e68209021213cc3458124803700540858175103a042427991790fee443c3ff86db0036027c113820113cd042e00d81090aca08144e940218a6605f40854015821e05245978113003604240a4802122f220043db853302fa046440585710616072c5718305033646c400a41198a82150c4af8b10822713e4084402182922cbc0898227111a2ca40108aba8227027c00dc149159e275c0898109023e006c2798ac88037006c08c82268037042435687ff10021b6c3db8869158e2b641d3927f2d7622e42a385490c4a006a08fc1090aca044c0f191610d5a1ffc40086db0f6e21a456385f30016089a08cc02d152d044e0ba8a96821f05244f1410b8bba451a084c16d0292042c0848a9713ae03ac1fe410b9636278c0758aa2821304244e98a9510ba2ab4235822700422a9a084c16d0be6089c08480eb110a2ae45928021163d04262f9822713da20744ea802113cd032e40180ca820f56d4572832a820b09fc011819681db35542438d1e81d703ac086895c81d70b1415f853903ba00f413b819b27aa05dc25e88170a3a5492074c209002a014c107827880a729f46698bbb00a6324407580e91b05014e0758d83005a03b4239849700a503b60768c910a6605f4999915b02e64a4415e86de81db03ac6c180470b0635a4277805380a63242075c53900da369c6d18dab0c324dc4618830b0d2e265c40986db281e2572029cda71a1e10dc6d5853302fa368c1e28d6912be1d8c2a083bd00a503a62b2805080eb182c02ec57700ba01d2072c505000102f625280e51866268c688869109f21a9c3ff88010db61edc1d3927f11725aec30d861d035203b42a980bc81cb2a0c62f84f90c3253842a0895f148d038e30c959b03d633e421b8134817741d411040b7816e2dcc30580a9146d02de65e8cc315be038c65c80e5194232fc05d80b70fc6577465b40e38bea038a072cb73005e28da05bc0e30bde02da071c16d1981002e45c83a724fe105c146800a8177083c3de93df197902de65c820f041a02dc9f98cc0816f083465c80b70416142405d81232a0a11944b28be4817732e4107820d268a1f143aa955517c902de106820f025a0e2c099880f194241842fb8541197e54bc66140098012088a059c009069102be00489ba80c3002403040a980124f7204ac0090f95023e004863881170024b3b408580120d0a041c009206d01e60048b5480db0024a61406b801253c2034c00926f50196004865880c7002489b405d80121602007cf41001d016e34e87aa80a300247a4400f80a217b402885e9257e016c0578a0500a217a4460850700b6139494d81490d5a1fdc8878a6b001e1b5453d405b801244844608507040a01442f483bf02922d92028c8c10a760ecc0289183020e17e2028c8c1076601441f492e680a314ec10c91590bf1012e87a8f2102ca4172024c00922e10116096803f862e4bca01ec0090d7900ee1138231143500de67d814717f9003e0078a5e801722e4b5d800b03520472017c009224100b6004860b27b900ae133820c804b0ac421785410ebd00868c787f7221e1ffc36d868b132e5694ad68baf061e0c340cf401b81da0472008c1d32a9d00360049118801703c40e7857480130024337800b075219b4341868500361adc1db865d0bf217948da800d09ca49541418021015d0036005800900361adc913800b00563b1400d8e8700121a14337866d0d061adc1d483b71d7a19142fc82270bca46d47279637041e09f45dc400b80121a1435b800b009e086c97081f71e25002e00483b9002200940b784a50246002c00686830d0e5a0c13280090d06495496d82f6804b002c004801b0d0a1a0c35b8e4f126a4954141401180121ae4343805b0d6e006c008828300161a1434182ba80170034004800b01f6006c35c86850d061adc210925500a20bdc941846c80171a1c30a800b0a8200b48f8802524b900b600585410d0e185400486b9005600940758e0923e20edc2c6810a80570ee4004400b8016009634380090d720412008d2550011002e00483b700120ee407580110d0e002c012802b1d7a271c08b402b8d0e122471b80b0804b03ac70480090cda1a0c343867104ca0ea426c400b8d0e009471b80b10056002c701402b87620022012c00907623aa2008c0090d72) (ReplayFast.packedGroup 6 0xb6400d408d819e0c2c0be8533014e05cc948801101060ef404693672a6e231444f80d30792108c0b6817b0cee19ec01a945f0bc9033e05380110a6605f404183030cfe14a4292816d077a1504abb80d2814f14cc0be803d014e0c1418182710cfe0b740cd819d0a521494af18423003e4b3c0238138814f14cc0be8083013e09c417c87610335027e18580110a6605f4183867f0cf219f42948525077a4d9c0b8896d118a0aa42f280d281070604084853302fa014406780e3013e21ac02981732522004409e80a702da11cc7d2808282db14cc0b99291027a14a429293672a6e578c21180330b4a552c5cd413d88f205bc29240e3830e14cc0be80d310d6014c1e6818101c605b4008813d02f208e41de93d702d1061e02880ce830301d4084417980a6034c2c880e302da04f47ed4171860a072418e416f8ac2157c475416d81c610dc04f41538bd2034a07bc5e900a5037e41885f8812b03ac0a240658a5a02540eb81810ab201940a94095800a0bcc07b8053043605b47cb91a71fde05bc0ee809502fa46ec04b80fd01bd05be0168137028e0e6401f40f78be6046429681dd02fa03dc0cd415383ae093a032c0650b11044e0898baf00a9050e075802c800b0434002815302850016002940681ef077429c82f300dd001609181dd0a72066400292db021a1be492a8170800b001448f406f866200f407b827700dd054e09188d4829340540a9905882270524075811e820b083c02940ed8a16000206fc0eb1de5033619280cc80bb01740b740b989de103a042c5ff26b6265a036c3bd282a004202ec16b00ea056202cc075067e0164305889880b3016413482fd00ba199c04240598be6097c02e860b010a01b4136821f00b20412036c08504be0bf43058283014217cc029801100da1504219408580ea0cfa02ec05d037601d40f48075170d01b603a860b0bda034c4c4810880bb182c02e806c80eb004403a82f3261e117c22593cf058e182c11e82290172037c042827e80eb0b1c03a8b5a81d3014c3e780e9277901d631a83230c160b1c30a85f300a600f403a8629010a4f9c8c582530565004600881128017002c07640538016014a0a5c00b029505de00583be8103002c040416f8016326a069c00b01a505b6005893482d7002c62b416980160f7a0acc00b16d905260058ce2828b002c517414380165a0a09ec00b126d04ee0058850826b002c42b4131801631ea094c00b13d5049e0058a4c824b002c539411f80162a3a08cc00b1409044e0058ce0821f002c5f8410b80162dfa084c00b19cd038e0058db8819f002c69040bd8016327a053c00b1af5027e0058d968107002c6ac407980163192038c00b18e1015e0058ad680ab002c549404580162c5a01fc00b14cd00b60058a1c8043002c52d401180162a2c0058021007e36dc4e180eb0a6605f46c88173252230fc01680a10022463406d813105223544ae88d74805b002c010803f138600b4093915b04be1202016c00b007e00840be8173005a01c42a08533252236cc0758d911b6e270c21182bd113e3ca468d84372cc6029c069403f80162f2201dc00b07e256540294025ac3a036a010c00b192d006e0058c3f18861864623401585020b32005c01b00ae00940058b6700160084012801502ea28a2005c021004a0054005803b0be605d451680bd145500ee67587ff0f9a00fc5b44021804a008400a85f3007500fe5b7858f168900ee67587f90ffe1b6c0e68209085a011402a4025804a005401d8175039a085c10480210be633ac3fc874d013e002c03c80832aaa0e3c01f4083825a027a03ccceb0ffe1f343fc8079010601162798044810736241ec9275184901e667587f7221e01e4041854b271a30a2041cd8d2b5e1504038407989e601e4675403b804200542f98ceb0ffe1b6c3e6800b019e020c01d80bd150e29b4aee8a48819f005401285f319d61ffc36d87cd02da002c041803b017a2a1cad6842f014b5acc17a836b014902f62a5938d143d020e00a85f319d61ffc3e6863715020b2404140258042002c1028025262e2804501854b1f55027e010809f040a27da04fc02119d61ffc36d87cd0162005400585f31a2a02f404f8175019e0e9c6a792751a91033e677927519e1027e00580bd1a2a33ac3ff87cd013d02f66088c0b181a152c607409f94ae49d452a408380161a9409b82f31f8e5af48f4925d0b1e115203cc0450ff1015e2f4801480ab31bc6398d150c8e0e9c9d6854b18c100962f980148043005401081cd0b6e02ba010c70f0029006e00d92770029006e29780152916006c0128015039a00842f985e900ae4c5a012c01b002a073423992430b76020a00dc015039a55fc239852f06de59342504015803600540a489fc8037006c00a814914fd006e00a801b029229e200dc0150292006c53d80150d4a186433a80548037006c036816d08b601d49878f852621006e00d918f0ffe1f3400a800b029228542c7957280370054012801b029229ea00dc16d0292463c3fb910f0ffe1b6c34595ad132e006c217830b0c2214c494988a7144e0a4c47b4025802a0524535401580f205b4352801501d611b422782f32a4a033c99a401582921c8c0a48025002a05b403c8d7f191a368404f830b226a029c33f8d9912b64cca04fd18f0fee443c0a49181179a15044af8d64804b)) (q (ReplayFast.packedGroup 6 0x56404a800f8092002c0078023002600a41fe8131017a052c02a80b8804b004415e4023804a01240114025804a0462010c03b0bd20082011c02300510086010802d09f6002a016c00b004211cc31181768043011c2fc401181aa45ea005c00b028a004401080230085008600c80110086190c06f8005001600840168129001a0b64093837701ed004608c800b802200d4005812d00e1004601a800b00ae010c3218019006a03ac005807107fa02f4008813102964d3a008c0350016010c05e807100b2014c0998079044a004202cc00b003203ac1fe804302ea01e402a85e901a6187c349914f074e15043f1853308f21f440368522806b00d40ac405587fa10dc03c40438032010c024c0750be600ea021c01900530174014811e8033006419f403f9df63fbc0aa8f968037031c06280bf00364f2a011c00b024a020c03a808100aa00440168043007e47fc40787bd0092014c0058135004608249ef4049a3fe20443df81292bea054a021c00b00aa00b434b8125010601d40408135002201241298061004611e410b80590d821b0c2a0830b060a0c0447080430cf2148c1a2948080b320443df805880c3014c008800b010601d4040804904a600b402a813b026a008c104806101a64d04115820280c3082423c80530b26002c0168697026a1a8c03185af17da50a43dd83bd085e10dc887812700c21844298836d07ed018636086c30a820c2c9da82a08093002c02a802d026a01243e987bf0046082402c87cf00a5016600581290b1e054a024c6332b96054c0294043810614c40088075001602240c285170a32008c10a805500860dec2f480d30b324fac3df87e500c9010e2d183630699008e0418023062a060c18280750186035c0218253001604a4042801100a6041404087ce8047020c01182bf06262612011c04900b201842968083130a019c01185290a460bf42ab827b10be2d6a011c0830a5a02bc002800d00160ef4011830704f6147c96b83e10b120c8c8e480688047020c296948b0022014c03a800b04a6097c01192f70a4a1f542a081431026044a033c04900b2020c03a852d291617e400686770cf6019ca9b852126ce59e4183406788e6020c024805900c22614296800500ea019c966964f105e107c293858905fa0c8c2bf827b24aa01a60498fb480cf261403a852d291617e4006806701b6077c5ad40678cf619dc296800b018e155c29382fd04f602ac00e91b707261792030c0830a5a02bc46b826b0aae0c0406684490b11016604180750a5a522c2fc800d0cfe19e433e805911ae01842ab85232a6e4d9c2f240598cf219fc04180750a5a522c2fc800d001601a44c282fb013614a4a9b80e68093020c03a8067010a17e4005808300ce0164024867d011e01d4042808d112e19e433f8069013e022c35d8e2704fa026417f80db0d9e14aa045c00b010601d403386790cfa012404780850cfe01a404f808d0116028406d408d80a6004433e86790cfe01d415888d700c2027c050852f023e186432487e3011a288c09440a18a461b3c2fc409faa6e4d9c71c409b8a52578c292405980b2007c033867f0106002c047809f0092022c06d80ab0792026c13d408b810601d496680110cfa19e433f800b010a014c050827b01ea0cbc17d85290a4a0ef49b385412aee022c06940a18cfe020c03a800b04a60bfc2948525077a454c97b80130fae047c0928127011a0f5a04fc6bb0a62389c4c780ab24423be202cc01f010601d4033808f010a012400882dd0cf219fc00588d70792016435d852f131e047c129861901d1016629180590bf1026e17f8528810b19f416d82dd05e1019e04180750016047c04780110016019c2f48053025254ac3dc82510d2e00b2033c0110106002c06985990d2602140338053105610bc09295dd014a049a033c0d30b321a4c042861904a21ee43df826311f24f7c41586492a3a4fac03382892d2a03c42038743023a475c18794fc811f002c02a40858fc61f843e8910f010902360108355024d020e005833e80cb049c092811f01020e9a023c0750075004e02384cd002600ee01d815880b303640348596807700ec08c4019803205aa022c5992a5a505201dc025007614e4029800b014613940be80a9008a184c02c867f0a4a14a4af1801f2aa2577a02cc17d0a72583418183072b1a0a9400e95df01f2066c0ea884308c2155c2c2404588e6236c29489ab0aae56c201dc00b007500d6005810b005300940058064804b002c102401b83a624ea00cc10b001705f400d80eb003214e4047886b00a600bc012819b033a048c01a830b005222cc0bd88db0a4a0ef49bb962b0cee19fc23c80b3060e00449b382530b260eec97b84e50fa61ee42d685af001605a41078a250d2a0112014c01b01d6006429c8025033600d40ed8028806b14e4182830304ba19fc42185570a49009600d80eb003214e4050809b006a155c02c85590049016600d853901d600640508035013600a201ac17b0a4a11fc01a4029803603ac01785571266027c084401b80a221ac02980110a6605f4041801b00ea016401483050606094c12e867f0cf219f42948525077a4d9c2a0957725ee034c3ea810f2976204c34b9184803721ac02980110b2614cc0be8083014e05cc948813d1462033c185808d116614a42a084650cfe1b141838253109e) (q (ReplayFast.packedGroup 6 0x17ac005406580022faa031c00117dd017e00082ce80b7000457040578d6a002a02ac00116ed01460008be6809b0004665404780022fca022c00119c9010e0008cdc808300045e9403f8002314201cc001041500de282800a805f000454c402b805600bc78e402b806e416401590ef02b6058480a8fc102224b64009962a8057002c01580370a16141401c81491f820134b158137225e454c0bd403980160004282850b24aa00dc96c93611f82065c9d04037a3de46447e0901502ae0ee4877402f8002002c039803f20b200ac0f294f700823dc401780390c8617ac1208007008a430401b8042808b0004005916b00d65aa40dc819304b1010e7b890c1051241da017c001007e416401594f70ede430401b802e808300040f281950322253c12c403f801601cc0b2815f221243bc7e085052a1d00be005802f202a272c93c8fc102c61414877402f801605748778505005d00de039958b04965484841402f80021c02015c00b0a1a002c9ff90ef00563f04a87901502b6057478e91ef20b100ae0b0816302ae416478e91912029006e019889700bd003e000889720b500260008aea800b0bb4000c00b00021acc014800900ca006cb5e843f000a1154007812a803700bc005800900ca04dc0158fbf0002043400d84a5027e12cc7e28255077201ea017c00900ca04dc00d84a507e5003e014800900ee003a015c00b074a000200dc00b01ca0024020800b01ca00245348029041a006c2fa849314bd006e005800901ca277a007c12f04810026005802b003600240ee805100ca072c00084e5005e00dc007803f180606ac608400f801600ac01b802f0036002407289cb0bde0774028800f00ca00042728d2f041a34040968437123a3f0480a8d6b0326522c5d4403f801600dc017801b001203944e5802b03ba0144007806500c6051c76b8cf4806f002c01780e50012077403280b11ac2018c614402f801617bc072801b00ca00240ee800109ca00bc0588037007e002c00481dd003600ac07285ef005e00dc021806500c602c2021c0650162304c610839f0152307c3078b4e807f083408b891d0bea356a01bc00903ba0194058805117f2018c67b402f801603942f7803f0056006c00481dd00a2003c0ec800109ca00dc2a0802e807f1a4c34a820c806f002c01f801b001203944e585ef00560774028800f03b200042728043005e43c480c8693006d010e00585ef01ca00ac00d800903ba01440e5800109ca01542a1861f016a2fda01fc00b0bde0394015801b00120774028800f03b2072c00084e505b21a5c01785410a860834299817d0a4a22cc30f8465077a011405a8cfc805f272c0e5857113721ebc185910f2a5e00bc8789019006f10dc01b402f804a0502015c00b00ca00240ee81cb00ba0004272802b0162355c60782d901ca17bc4e58d2b1a92150c0a3857120321ecc8e2801126621d6c809901b0b86016a015c00b003600240ee805100ba17d4113802b025a018c6008133185d00ae005805d044e17bc072802b1831006e00d8615007e00bc005806500ba010c5ee8c6f00c6039463c40438086011a017c01b0012076402e802f18925012023c00b001207741fe806518b62f54ae880e518b9010e005800903ba0ff40e5800109ca02d201fc00b0036185400481dd0396017400084e5193a2dbc1fe802f016a319a00dc00b003601946398bdf00c6039463e401b8016008c00080e50bde0e9400d803f07c6019400481dd15a23cf417083fd15924d1c565403f801600240ee805d044e17bc0728209043608b4a068ad08037002c2f783e3000e002407289cb00020ee4011800f00ca006c2a882df04b1006e0058023001200041dc80e50bde0f8c00d8067000e272c1d683a503ba01742728065007e54549be8057019a2b6c021804701de51f4322820d0a86362202bc32b04ea02a201fc00b07c6001c0048001077241d41928f17052a015c107907f21023fbc01f93f725823d7a02bc00b001207740e5805d000213940608057191e10dc1338c60803700240ec81dd00ba019410d9075064a0b44008801a80cf002c2f783e301ca002400083b900460174032802f0436041c83a92cb064a006e13082072ca2083c0318b90801f002c1d980008013002402e853300de066a004c17d00160cb4198829f01ca4d842f7810d0012017400085f50772006c1688637015209d41fe8097120a019c00784372451006e00583310bea002402e82c50c2602a2004c00b065a0cc414f805d00ca000429f802f021a03942f785f500a24fd403681c126c2110cada82d100125bdc270801b013a4a2c034807f2b260fe41fe80070a3e025c48282b9048e009c165406d865a0cc414f802f00ba5662033c3b90766019a034c0652695019e0058f3f0d664422032c0ed0015018e005869d028e0b6400084e5025a52a4385875902ce4be41744061a03643e425690f680bb17dc0054059800e0344a3c84ad2625015e63f8c2b17f6323c16a80b480ab083461085431875014e870816520a9012679c8bee808f001c02182492b3a0e9406e4043a1860ee4056403b8d7e431201acee71e360374016c4b1041900a62f7800a804717d400540218a5e126a00cc00b0002276451d8a45148228f4869953d1e72159c626400f844e083c647400b8032002c007802300424afc075818e8047) (ReplayFast.packedGroup 6 0x50052000c000803700fe002400580770072459c00084e500ca1a64a8f80410f2a07cc88787a1000e12d42e191ff008d00260018009001701ec02d8051025607cc1fe4009800200dc0058009000201fc01b80770072011c16c869d028e52a43ac82eb0456010a005c54300ed000e04180018002008c10d8003076e002c035802f013a07cc83a400b8006000432d805e800701ac000805d0006008c007800b0019003e000802e801715044bf40038056008c005800100ba000c0178001001b026c00080550002005479c80b680170174000805f010a03840058397232600bc1d49074801710a421380a50046000400a821b01260982001c00104360214022856714a201c48404001810a000400180d702a1000e006808500024d84005805d000601ac0a781510062046c06a80a7072e0c0c31f80a1004a00fa006c08529ba00060058001014a023403a8049046e21cc03682570312004418340018002017403586368003002c03580850002003400983970062007c09c8256801b000400580c701ae00340378236801b109c20d858b0b0a14e404c400180160174001800700d6021400a800f001a0004a9e80170069000600c80d7018e0034001806b0002002c02e841d0846006c0a08073046d006e02b8679060202bc0158003002a09bc83a8227004e4bd451c815d1e450066006800300d60004adf800b00ba006402b867906020c0c12e801b102e036c00e8513226a00f41378091017500762969658803706dc11b4019801a000c0358007001e002c02e8085008a00d400b92cf046d005e00a801901de092401d400d800601ac000800b00ba029c0548017001900660428015004e018403b4017820208da006c881002d002e02e806b0006002c05380a9011e03f40588881001a0ea400080178602004633c8056800301740038085002a028c01f80a100b208ac01185410002025a007c085201e1abc868802d21a9003692a800b01fa017405480a70162021496c9361232205340cb817f013d002e007800d001e15941db802b07620ea4011800b24aa3d9c713827b0b1a4b4c2c280fb002e006c0089191003100460158003000e005400e82bd220225f421e80110f190076001800700d60974050803f012e083c489401b814a24ca008c07d061e01e2007d25500d6000c003805d001e00cc04283a900220ef400d83b70016389c00e93610a510076042804d00ba01ac31b8085008a28e42588076801f0ec41db800b24aa389c007401b8cee015a005c04f001644ba00cd0d521a23dac867931d201d003e308840080170ec402b86770042013c011821f03ee0d5c02e80b9076e01ac04280c50186031c07980fb1c16023400791392a0616342b18018800701ac001804b010e021411f90412a260384a7c9633003a006c05080630016014c842406381424204029c20f0046025a005c0a1010a0054005803f0146187c31384a70046323c4b28c3c80170214044901a8007012c02996370016000ca914053853a546403380aa809701ac26840498376071411b4033844e018c1158068802b005403580092a32001c0248042802b01ac02180090096017402982a901b20054861823f03fe00cc121808506020e5cb1992e90145005602982a901b208fc01981ff0556090c0238301010a0e5cb198023002a0edc015808121ca406c87b80898962028a040c64519390056b19951300a60aac004942706ba25cc00a80a309522592029c2410012012e00380498456011a012c00701de03742e19468802301740298011246648c492790eb121603fc081804a8023011402e806b009a014c040802b01e2101c044808b22a601248768025084600442b1815b038e406a045c63721f10226022804d00a60204035802b00ba1914034806b005603c420380890022170c003806b01660902008c04520ba415c00884230a3e068c2b1902b20a6071c7f2824109621fc4003408980ba191403580450ada0f62040d0bf218a108c8a980250ac641240e3815b2009014e0268045095601da026c04d00560edc78d805d015a014a026d0bd00ba013432290e5005218da026c045009a15b42b3905521c6022c967404d80ba0132038c4ab01690116022806b8102015a022c05d012a43d48a98011009201c487b80891f4e011404a90f522a60044038804921ee02247d380690c4e01aa044d15300220324936897b038e090446880890229025604a820d00f6150c02140958c6e150405e80d1012a4104a9e409580ae19e43c18094817b150487b80e1017a02a4052841b1f4e54f4113812b188902f61ce90dd2c5243a41cb802307460ea41ab802b1e3e4fc4090861f001101260089330802714bc0098397250a11d424d40018002012205cc001019502de0008b78801717c400540b580022dca059c00129ed02c6000926a815b0004ad540ab80022562054c0010f51029e00087d8814b00047e640a38002312a050c0011589027e0008a20813b00045ae409b80022df204cc0011361025e0008c4e812b000462c4093800222f2047c0012b3d02360008b8681170004a254089800243ca042d3c90015020e286800a81031a7c005407f8a16002a03dc001198d01e60008be080ef000405b407580020c62039c00103cd01c600082d280df00040f4406d80020782035c00119bd01a60008cd880cf)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37282 : (runProg 6 (evenMask 217) (s37282,get4 s37282 0) p37282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h90 h91 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37282 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7226,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1976,(R Z5461 u91 91),Z1976,Z1976⟩,⟨(R (R Z2743 u54 54) u61 61),Z6134,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4154 u84 84),(R Z7524 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5047 u14 14) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5567 u29 29),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6506,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4406 u29 29) u117 117),Z7822,(R u71 Z368 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5150 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),(R Z5724 u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3388,Z6801,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z638 109),Z4654,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1787 u36 36),(R (R (R Z5246 u22 22) u32 32) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2495,Z5840,Z2495,Z2495⟩,⟨Z3666,(R Z7043 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4051 u14 14) u84 84),Z7268,(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4966 u14 14) u29 29) u32 32),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5489 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2832,Z6222,Z2832,Z2832⟩⟩,⟨⟨Z290,(R Z4183 u84 84),(R Z7590 u28 28),Z290⟩,⟨(R u71 Z1165 71),(R (R Z5066 u22 22) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z5599 u32 32),Z2187,Z2187⟩,⟨(R u121 Z3047 121),Z6586,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,(R Z4451 u32 32),Z436,Z436⟩,⟨Z1637,(R Z5175 u84 84),Z1637,Z1637⟩,⟨(R u109 Z2339 109),(R Z5752 u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3498,(R Z6845 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨(R u100 Z1849 100),(R Z5280 u22 22),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2535 121),(R Z5857 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,Z7091,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4099 u14 14),Z7412,(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4988 u14 14) u32 32),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2055 u36 36),(R (R (R Z5505 u91 91) u117 117) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6358,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4235 u22 22),(R Z7692 u28 28),(R u71 Z319 71)⟩,⟨Z1212,(R (R Z5099 u84 84) u91 91),Z1212,Z1212⟩,⟨Z2220,(R Z5623 u32 32),Z2220,Z2220⟩,⟨(R (R Z3232 u61 61) u64 64),Z6686,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4546,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1694 65),(R (R Z5191 u84 84) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5776,Z2401,Z2401⟩,⟨Z3546,Z6892,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z4715 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,(R Z5304 u22 22),Z1894,Z1894⟩,⟨Z2629,Z5966,Z2629,Z2629⟩,⟨Z3780,(R Z7132 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4123 u22 22) u84 84),Z7463,Z88⟩,⟨Z1060,(R Z5024 u14 14),Z1060,Z1060⟩,⟨Z2076,(R Z5537 u29 29),Z2076,Z2076⟩,⟨(R u57 Z2940 57),Z6426,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4350 u91 91),(R Z7750 u28 28),(R u7 Z336 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5120 u32 32) u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2240,(R (R Z5648 u32 32) u117 117),Z2240,Z2240⟩,⟨Z3341,Z6750,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z559 12),Z4594,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1740 100),(R (R Z5225 u22 22) u29 29),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u109 Z2440 109),(R Z5801 u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3609,Z6955,Z3609,Z3609⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4914 u14 14) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1954,(R (R Z5432 u32 32) u91 91),Z1954,Z1954⟩,⟨Z2657,Z6034,Z2657,Z2657⟩,⟨Z3826,Z7188,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7241,(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z4952 u14 14) u29 29) u91 91),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z5467 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2812 126),Z6154,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4163 u84 84),(R Z7530 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5051 u14 14) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R Z5571 u29 29) u127 127),Z2151,Z2151⟩,⟨Z3018,Z6522,Z3018,Z3018⟩⟩,⟨⟨Z387,(R Z4415 u29 29),Z387,Z387⟩,⟨(R Z1499 u125 125),(R Z5154 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2280,Z5738,Z2280,Z2280⟩,⟨Z3427,Z6814,Z3427,Z3427⟩⟩,⟨⟨Z679,Z4662,Z679,Z679⟩,⟨Z1791,(R Z5266 u22 22),Z1791,Z1791⟩,⟨(R Z2504 u128 128),Z5844,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3675,Z7069,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u14 14) u29 29),Z7289,(R u65 Z28 65)⟩,⟨Z924,(R (R Z4974 u14 14) u29 29),Z924,Z924⟩,⟨(R u71 Z2022 71),(R (R Z5493 u91 91) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2837,Z6270,Z2837,Z2837⟩⟩,⟨⟨Z294,(R (R Z4194 u22 22) u91 91),(R Z7594 u28 28),Z294⟩,⟨(R u71 Z1172 71),(R (R Z5070 u22 22) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2193,(R Z5610 u32 32),Z2193,Z2193⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6614,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4459 u32 32),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1653 u94 94),(R (R Z5179 u84 84) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5757 u117 117),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3505,Z6866,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R Z4694 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5284 u22 22) u127 127),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2556 u117 117),(R Z5861 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3754,(R Z7097 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4106 u14 14) u117 117),(R Z7434 u28 28),(R u1 Z45 1)⟩,⟨Z976,(R Z5007 u14 14),Z976,Z976⟩,⟨(R u100 Z2061 100),(R (R Z5511 u29 29) u32 32),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6374,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4247 u22 22),Z7701,(R u71 Z324 71)⟩,⟨Z1224,(R (R Z5105 u29 29) u84 84),Z1224,Z1224⟩,⟨Z2224,(R (R Z5634 u32 32) u117 117),Z2224,Z2224⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨Z519,Z4562,Z519,Z519⟩,⟨(R u65 Z1703 65),(R (R Z5211 u22 22) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2411,Z5780,Z2411,Z2411⟩,⟨Z3551,Z6896,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4719 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u109 Z1908 109),(R (R Z5308 u22 22) u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2637 u52 52),Z5982,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,Z7141,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4133 u29 29) u84 84),(R Z7491 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5028 u14 14) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R Z5545 u29 29),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),Z6446,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4363 u91 91),(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5124 u32 32) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z5708,Z2245,Z2245⟩,⟨Z3357,Z6757,Z3357,Z3357⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4603,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1749 100),(R (R (R Z5231 u22 22) u29 29) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2461,Z5805,Z2461,Z2461⟩,⟨Z3632,Z6987,Z3632,Z3632⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4918 u14 14) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1960,(R (R Z5437 u32 32) u91 91),Z1960,Z1960⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6058,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3830,Z7198,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R Z7249 u28 28),(R u1 Z16 1)⟩,⟨(R u26 Z884 26),(R (R Z4957 u14 14) u91 91),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1993 7),(R (R Z5472 u91 91) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z6182,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4168 u84 84),Z7561,(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1143 7),(R (R Z5055 u14 14) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5575 u29 29),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z6542 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4431 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5159 u84 84),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u109 Z2323 109),(R Z5742 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3441,(R Z6829 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z689,(R Z4670 u127 127),Z689,Z689⟩,⟨(R u100 Z1796 100),(R Z5271 u22 22),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2509 57),(R Z5848 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,Z7079,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4082 u14 14),Z7337,(R u65 Z32 65)⟩,⟨Z938,(R (R (R Z4978 u14 14) u29 29) u127 127),Z938,Z938⟩,⟨Z2032,(R Z5497 u91 91),Z2032,Z2032⟩,⟨Z2848,(R Z6310 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),(R Z4211 u22 22),Z7614,(R u7 Z304 7)⟩,⟨Z1182,(R (R (R Z5089 u32 32) u84 84) u91 91),Z1182,Z1182⟩,⟨Z2198,(R Z5614 u32 32),Z2198,Z2198⟩,⟨(R u116 Z3106 116),Z6638,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z484,(R (R Z4467 u32 32) u127 127),Z484,Z484⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5183 u84 84) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5768,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3515,Z6884,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),Z4702,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5296 u22 22),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5868 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3759,Z7102,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4113 u14 14),Z7440,(R u65 Z65 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5012 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u100 Z2068 100),(R (R Z5516 u29 29) u32 32),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u116 Z2911 116),Z6390,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4314 u29 29) u91 91),(R Z7734 u28 28),(R u71 Z328 71)⟩,⟨(R Z1231 u84 84),(R (R Z5110 u29 29) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2230,(R Z5640 u32 32),Z2230,Z2230⟩,⟨Z3322,Z6733,Z3322,Z3322⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4571,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1718,(R (R Z5216 u22 22) u91 91),Z1718,Z1718⟩,⟨Z2426,(R Z5784 u117 117),Z2426,Z2426⟩,⟨Z3568,Z6904,Z3568,Z3568⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4731 u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1928,(R (R Z5312 u22 22) u127 127),Z1928,Z1928⟩,⟨(R u116 Z2644 116),Z5998,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3803,Z7154,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4145 u84 84),Z7503,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5039 u14 14),Z1112,Z1112⟩,⟨(R u121 Z2112 121),(R Z5549 u29 29),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6466,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4380 u29 29),(R Z7760 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5141 u84 84),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u12 Z2252 12),(R Z5713 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3375,Z6780,Z3375,Z3375⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4611,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1753 100),(R (R Z5237 u22 22) u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5809,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3642,(R Z6996 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1966,(R (R Z5441 u32 32) u91 91),Z1966,Z1966⟩,⟨(R u116 Z2703 116),Z6074,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3837,Z7211,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3915 u91 91),(R Z7254 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4962 u14 14) u91 91) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5478 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2827,Z6202,Z2827,Z2827⟩⟩,⟨⟨Z285,(R (R Z4176 u84 84) u117 117),Z7581,Z285⟩,⟨(R u7 Z1149 7),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,(R (R (R Z5583 u29 29) u117 117) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3032 57),(R Z6558 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4446 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5164 u84 84) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u109 Z2330 109),(R Z5747 u117 117),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3447,(R Z6840 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z701 u94 94),(R Z4679 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1845 100),(R Z5275 u22 22),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2518 57),(R Z5853 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,Z7086,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4087 u14 14),Z7398,(R u1 Z36 1)⟩,⟨Z943,(R (R Z4984 u14 14) u32 32),Z943,Z943⟩,⟨Z2046,(R Z5501 u91 91),Z2046,Z2046⟩,⟨(R (R Z2873 u117 117) u127 127),Z6334,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4227 u22 22),Z7629,(R u7 Z315 7)⟩,⟨(R Z1205 u22 22),(R (R Z5095 u84 84) u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2213,(R Z5619 u32 32),Z2213,Z2213⟩,⟨(R u126 Z3205 126),Z6658,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4535,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z5187 u84 84) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z5772,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,Z6888,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z4707 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5300 u22 22),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2602 116),(R Z5872 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3763,(R Z7118 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4118 u14 14) u127 127),(R Z7448 u28 28),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),(R Z5018 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2072,(R (R (R Z5520 u29 29) u32 32) u127 127),Z2072,Z2072⟩,⟨Z2920,(R Z6410 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u91 91),(R Z7742 u28 28),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5114 u29 29) u84 84) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2236,(R Z5644 u32 32),Z2236,Z2236⟩,⟨Z3333,(R Z6738 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z551 12),Z4582,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1732,(R (R Z5220 u22 22) u91 91),Z1732,Z1732⟩,⟨(R u109 Z2431 109),(R Z5788 u127 127),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3574,Z6926,Z3574,Z3574⟩⟩,⟨⟨Z798,(R (R (R Z4908 u14 14) u32 32) u84 84),Z798,Z798⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5424 u29 29) u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2648 116),Z6014,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3821,Z7164,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4149 u84 84),Z7515,(R Z164 u36 36)⟩,⟨Z1121,(R (R Z5043 u14 14) u117 117),Z1121,Z1121⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5556 u29 29),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2957 121),Z6490,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4398 u29 29),(R Z7767 u28 28),(R u71 Z364 71)⟩,⟨Z1484,(R Z5145 u84 84),Z1484,Z1484⟩,⟨(R u12 Z2261 12),Z5719,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨Z631,(R Z4618 u127 127),Z631,Z631⟩,⟨Z1763,(R (R Z5242 u22 22) u32 32),Z1763,Z1763⟩,⟨Z2485,(R Z5815 u127 127),Z2485,Z2485⟩,⟨Z3649,Z7038,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4928 u14 14) u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,(R Z5457 u91 91),Z1972,Z1972⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6114,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3859,Z7220,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,Z7234,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z4934 u14 14) u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R (R Z5463 u91 91) u127 127),Z1977,Z1977⟩,⟨(R (R Z2744 u54 54) u61 61),Z6138,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4155 u84 84),(R Z7526 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5048 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R (R Z5568 u29 29) u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6510,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4407 u29 29) u117 117),Z7823,(R u71 Z369 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5151 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2274,Z5733,Z2274,Z2274⟩,⟨Z3390,Z6802,Z3390,Z3390⟩⟩,⟨⟨(R u109 Z641 109),Z4655,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1788 u36 36),(R Z5258 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2498,Z5841,Z2498,Z2498⟩,⟨Z3670,Z7049,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4055 u14 14) u22 22),Z7283,(R u65 Z25 65)⟩,⟨Z919,(R (R Z4969 u14 14) u29 29),Z919,Z919⟩,⟨(R u71 Z2018 71),(R (R Z5490 u91 91) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2833,Z6246,Z2833,Z2833⟩⟩,⟨⟨Z291,(R (R Z4185 u84 84) u127 127),(R Z7591 u28 28),Z291⟩,⟨(R u71 Z1167 71),(R (R Z5067 u22 22) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z5602 u32 32),Z2188,Z2188⟩,⟨(R u121 Z3058 121),Z6602,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R (R Z4454 u32 32) u117 117),Z440,Z440⟩,⟨Z1638,(R Z5176 u84 84),Z1638,Z1638⟩,⟨(R (R u109 Z2342 109) u125 125),Z5754,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3500,(R Z6847 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4689 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5281 u22 22) u117 117),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3718,Z7092,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4102 u14 14),(R Z7413 u28 28),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),(R (R Z4989 u14 14) u32 32),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z2057 100),(R Z5506 u91 91),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2878,(R Z6362 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4239 u22 22) u117 117),(R Z7693 u28 28),(R u71 Z320 71)⟩,⟨Z1217,(R (R (R Z5101 u84 84) u91 91) u127 127),Z1217,Z1217⟩,⟨Z2221,(R (R Z5624 u32 32) u127 127),Z2221,Z2221⟩,⟨(R (R Z3233 u61 61) u64 64),Z6690,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4547,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1695 65),(R (R Z5192 u84 84) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2407,Z5777,Z2407,Z2407⟩,⟨Z3547,Z6893,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R Z4716 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1897 u45 45),(R Z5305 u22 22),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2632,Z5970,Z2632,Z2632⟩,⟨Z3782,(R Z7133 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4129 u84 84) u91 91),Z7464,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5025 u14 14) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2080,(R (R Z5538 u29 29) u117 117),Z2080,Z2080⟩,⟨(R u57 Z2941 57),Z6430,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4354 u91 91) u117 117),(R Z7751 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5121 u32 32) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2241,(R Z5650 u32 32),Z2241,Z2241⟩,⟨Z3351,Z6751,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z561 12),Z4596,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1741 100),(R (R Z5228 u22 22) u29 29),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2452 u127 127),Z5802,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3611,(R Z6961 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4915 u14 14) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1956,(R (R Z5433 u32 32) u91 91),Z1956,Z1956⟩,⟨Z2658,Z6038,Z2658,Z2658⟩,⟨Z3827,Z7189,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z7243,(R u1 Z13 1)⟩,⟨Z868,(R (R (R Z4953 u14 14) u32 32) u91 91),Z868,Z868⟩,⟨(R u7 Z1987 7),(R Z5468 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),Z6158,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4164 u84 84),Z7535,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5052 u14 14) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5572 u29 29),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6530,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4418 u29 29) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5155 u84 84),Z1553,Z1553⟩,⟨(R u100 Z2282 100),(R Z5739 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3433,Z6815,Z3433,Z3433⟩⟩,⟨⟨Z680,Z4666,Z680,Z680⟩,⟨(R u100 Z1792 100),(R (R Z5267 u22 22) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2505 u128 128),Z5845,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3677,(R Z7072 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4070 u14 14) u32 32),(R Z7297 u28 28),(R u65 Z29 65)⟩,⟨Z926,(R (R (R Z4975 u14 14) u29 29) u117 117),Z926,Z926⟩,⟨(R u71 Z2023 71),(R Z5494 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,Z6294,Z2838,Z2838⟩⟩,⟨⟨Z295,(R (R Z4200 u22 22) u29 29),(R Z7596 u28 28),Z295⟩,⟨(R u71 Z1174 71),(R (R Z5071 u22 22) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z5611 u32 32),Z2194,Z2194⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6618,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4462 u32 32),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5180 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5758,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3506,Z6874,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R Z4695 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5292 u22 22),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2560,(R Z5862 u127 127),Z2560,Z2560⟩,⟨Z3756,Z7098,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4107 u14 14) u117 117),Z7436,(R u65 Z62 65)⟩,⟨Z982,(R (R Z5008 u14 14) u117 117),Z982,Z982⟩,⟨(R u100 Z2062 100),(R (R Z5512 u29 29) u32 32),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6378,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4248 u22 22),Z7723,(R u71 Z325 71)⟩,⟨Z1228,(R (R Z5106 u29 29) u84 84),Z1228,Z1228⟩,⟨Z2225,(R Z5635 u32 32),Z2225,Z2225⟩,⟨Z3318,Z6726,Z3318,Z3318⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4563,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1704 65),(R (R Z5212 u22 22) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2418,Z5781,Z2418,Z2418⟩,⟨Z3563,Z6897,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4722,Z758,Z758⟩,⟨(R Z1920 u117 117),(R (R (R Z5309 u22 22) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2640 116),Z5986,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3787,Z7146,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4137 u32 32) u84 84),Z7494,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z5036 u14 14),Z1106,Z1106⟩,⟨(R u57 Z2093 57),(R Z5546 u29 29),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6450,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4366 u91 91) u127 127),(R Z7756 u28 28),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5126 u32 32) u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2246 12),Z5710,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3359,Z6760,Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4606 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u100 Z1750 100),(R (R Z5232 u22 22) u29 29),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2463,(R Z5806 u127 127),Z2463,Z2463⟩,⟨Z3633,(R Z6992 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4919 u14 14) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1962,(R (R Z5438 u32 32) u91 91),Z1962,Z1962⟩,⟨(R u116 Z2697 116),(R Z6062 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3831,Z7202,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R Z7250 u28 28),(R u1 Z17 1)⟩,⟨(R Z887 u22 22),(R (R Z4959 u14 14) u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1995 7),(R Z5474 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2821 u117 117),Z6190,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4170 u84 84),Z7563,(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5056 u14 14) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5576 u29 29) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z6546 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4434 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1581,(R Z5160 u84 84),Z1581,Z1581⟩,⟨(R u109 Z2325 109),(R Z5743 u117 117),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3443,Z6832,Z3443,Z3443⟩⟩,⟨⟨Z691,(R Z4671 u127 127),Z691,Z691⟩,⟨(R u100 Z1797 100),(R Z5272 u22 22),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2512 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z7082,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4083 u14 14),Z7338,(R u65 Z33 65)⟩,⟨Z940,(R (R Z4980 u14 14) u32 32),Z940,Z940⟩,⟨Z2033,(R (R Z5498 u91 91) u127 127),Z2033,Z2033⟩,⟨Z2850,Z6318,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z309 7),(R Z4215 u22 22),Z7623,(R u7 Z309 7)⟩,⟨Z1189,(R (R Z5091 u84 84) u91 91),Z1189,Z1189⟩,⟨Z2207,(R Z5615 u32 32),Z2207,Z2207⟩,⟨(R u116 Z3117 116),Z6642,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4513,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1659,(R Z5184 u84 84),Z1659,Z1659⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5769,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3517,Z6885,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5297 u22 22) u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5869 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3760,Z7103,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u14 14),(R Z7444 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z5015 u14 14),Z1023,Z1023⟩,⟨(R u100 Z2069 100),(R (R (R Z5517 u29 29) u32 32) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2914,Z6398,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4318 u32 32) u91 91),(R Z7736 u28 28),(R u71 Z329 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5111 u29 29) u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2233,(R Z5641 u32 32),Z2233,Z2233⟩,⟨Z3326,Z6734,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z547 12),(R Z4573 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1720,(R (R Z5217 u22 22) u91 91),Z1720,Z1720⟩,⟨(R Z2427 u45 45),(R (R Z5785 u117 117) u127 127),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3569,Z6906,Z3569,Z3569⟩⟩,⟨⟨Z787,(R (R (R Z4904 u14 14) u22 22) u84 84),Z787,Z787⟩,⟨Z1931,(R (R (R Z5418 u29 29) u32 32) u91 91),Z1931,Z1931⟩,⟨(R u116 Z2645 116),Z6002,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3805,Z7155,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u84 84),Z7508,Z141⟩,⟨Z1114,(R Z5040 u14 14),Z1114,Z1114⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5550 u29 29) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2953 121),Z6470,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4382 u29 29),(R Z7762 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5142 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2254,Z5715,Z2254,Z2254⟩,⟨Z3376,Z6782,Z3376,Z3376⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4614,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u100 Z1754 100),(R (R Z5238 u22 22) u32 32),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5810 u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,(R Z6997 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R (R (R Z5442 u32 32) u91 91) u127 127),Z1968,Z1968⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6082,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3840,Z7216,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R Z7256 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4963 u14 14) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z5479 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2828,Z6210,Z2828,Z2828⟩⟩,⟨⟨Z287,(R Z4177 u84 84),Z7584,Z287⟩,⟨(R u71 Z1158 71),(R (R Z5062 u22 22) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,(R Z5584 u29 29),Z2183,Z2183⟩,⟨(R u57 Z3033 57),(R Z6566 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4447 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5172 u84 84),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u109 Z2332 109),(R Z5748 u117 117),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3449,(R Z6841 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z702 u94 94),Z4681,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1846 100),(R (R Z5276 u22 22) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2521 57),Z5854,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3712,Z7087,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4094 u14 14),Z7400,(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4985 u14 14) u32 32),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2050,(R (R Z5502 u91 91) u127 127),Z2050,Z2050⟩,⟨(R Z2874 u117 117),Z6338,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4228 u22 22),Z7639,(R u7 Z316 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5096 u84 84) u91 91),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2214,(R Z5620 u32 32),Z2214,Z2214⟩,⟨(R u126 Z3207 126),Z6670,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4537 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1675 1),(R (R Z5188 u84 84) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2391 126),(R Z5773 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6889,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),(R Z4710 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1866 100),(R Z5301 u22 22),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2605,Z5954,Z2605,Z2605⟩,⟨Z3775,Z7124,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4119 u14 14) u127 127),(R Z7449 u28 28),(R u65 Z70 65)⟩,⟨Z1050,(R Z5019 u14 14),Z1050,Z1050⟩,⟨(R u100 Z2073 100),(R Z5532 u29 29),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u116 Z2923 116),Z6414,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4342 u91 91),(R Z7743 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R (R Z5116 u32 32) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z5645 u32 32),Z2237,Z2237⟩,⟨Z3335,Z6739,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z553 12),Z4584,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1734 u36 36),(R (R (R Z5221 u22 22) u91 91) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2432,Z5796,Z2432,Z2432⟩,⟨Z3575,Z6931,Z3575,Z3575⟩⟩,⟨⟨Z799,(R (R Z4910 u14 14) u84 84),Z799,Z799⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5425 u29 29) u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2649 116),Z6018,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3823,Z7167,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4150 u84 84),Z7518,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5044 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5557 u29 29),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z6494 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4399 u29 29),Z7790,(R u71 Z365 71)⟩,⟨Z1485,(R Z5146 u84 84),Z1485,Z1485⟩,⟨Z2269,Z5720,Z2269,Z2269⟩,⟨Z3384,(R Z6796 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u109 Z632 109),Z4649,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1765,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1765,Z1765⟩,⟨Z2487,(R Z5816 u127 127),Z2487,Z2487⟩,⟨Z3651,Z7039,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4930 u14 14) u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1973,(R Z5458 u91 91),Z1973,Z1973⟩,⟨Z2735,Z6118,Z2735,Z2735⟩,⟨Z3860,Z7222,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7238 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4935 u14 14) u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),(R Z5464 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2745 u61 61),Z6142,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4161 u84 84),(R Z7527 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5049 u14 14),Z1129,Z1129⟩,⟨Z2140,(R Z5569 u29 29),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6514,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4410 u29 29),Z7829,(R u71 Z370 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5152 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),Z5736,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3424,(R Z6808 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u109 Z644 109),(R Z4658 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1789 u36 36),(R Z5262 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2501 u128 128),(R Z5842 u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3671,Z7050,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4062 u14 14) u91 91),Z7286,(R u65 Z26 65)⟩,⟨Z921,(R (R Z4972 u14 14) u29 29),Z921,Z921⟩,⟨(R u71 Z2019 71),(R Z5491 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2834,(R Z6254 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z292,(R (R Z4186 u84 84) u127 127),(R Z7592 u28 28),Z292⟩,⟨(R u71 Z1169 71),(R (R Z5068 u22 22) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R (R Z5607 u32 32) u127 127),Z2189,Z2189⟩,⟨Z3071,Z6606,Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4455 u32 32) u117 117),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1640,(R (R Z5177 u84 84) u127 127),Z1640,Z1640⟩,⟨(R (R u109 Z2344 109) u125 125),Z5755,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3501,Z6852,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4691 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5282 u22 22),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2547 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3750,Z7094,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4103 u14 14),Z7418,(R u1 Z42 1)⟩,⟨Z971,(R (R (R Z4990 u14 14) u32 32) u127 127),Z971,Z971⟩,⟨Z2058,(R (R Z5507 u91 91) u127 127),Z2058,Z2058⟩,⟨Z2888,Z6366,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4243 u22 22),(R Z7694 u28 28),(R u71 Z321 71)⟩,⟨Z1222,(R (R (R Z5102 u29 29) u32 32) u84 84),Z1222,Z1222⟩,⟨Z2222,(R Z5632 u32 32),Z2222,Z2222⟩,⟨(R (R Z3234 u61 61) u64 64),Z6698,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4554,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1698 65),(R (R (R Z5208 u22 22) u29 29) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,(R Z5778 u127 127),Z2408,Z2408⟩,⟨Z3548,Z6894,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4717 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u109 Z1899 109),(R (R Z5306 u22 22) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2634 u52 52),Z5974,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,(R Z7134 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4130 u84 84) u91 91),Z7465,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5026 u14 14),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2083,(R Z5540 u29 29),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6434,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4358 u91 91),(R Z7753 u28 28),(R u7 Z338 7)⟩,⟨Z1358,(R (R Z5122 u32 32) u84 84),Z1358,Z1358⟩,⟨Z2242,(R (R Z5651 u32 32) u127 127),Z2242,Z2242⟩,⟨Z3352,Z6753,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z564 12),Z4598,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1743,(R (R Z5229 u22 22) u29 29),Z1743,Z1743⟩,⟨Z2454,(R Z5803 u117 117),Z2454,Z2454⟩,⟨Z3613,Z6967,Z3613,Z3613⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4916 u14 14) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1957,(R (R Z5434 u32 32) u91 91),Z1957,Z1957⟩,⟨Z2665,Z6046,Z2665,Z2665⟩,⟨Z3828,(R Z7192 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,Z7244,(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R (R Z4955 u14 14) u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1990 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z6166,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4165 u84 84),Z7548,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5573 u29 29) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6534 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4427 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1571,(R (R Z5156 u84 84) u127 127),Z1571,Z1571⟩,⟨(R u100 Z2285 100),Z5740,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3434,Z6817,Z3434,Z3434⟩⟩,⟨⟨Z682,Z4667,Z682,Z682⟩,⟨(R u100 Z1793 100),(R Z5268 u22 22),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2506 u128 128),(R Z5846 u127 127),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3689,Z7077,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4071 u14 14) u32 32),Z7316,(R u65 Z30 65)⟩,⟨Z932,(R (R Z4976 u14 14) u29 29),Z932,Z932⟩,⟨Z2024,(R (R Z5495 u91 91) u117 117),Z2024,Z2024⟩,⟨Z2842,Z6298,Z2842,Z2842⟩⟩,⟨⟨Z296,(R (R Z4201 u22 22) u32 32),Z7601,Z296⟩,⟨(R u71 Z1175 71),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z5612 u32 32),Z2196,Z2196⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6626,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4463 u32 32),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5181 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5759,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3509,Z6878,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),Z4698,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5294 u22 22) u117 117),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5864 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3757,Z7099,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4108 u14 14) u117 117),Z7437,(R u65 Z63 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5010 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2064,(R (R Z5514 u29 29) u32 32),Z2064,Z2064⟩,⟨(R u116 Z2905 116),Z6382,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4250 u22 22) u127 127),Z7727,(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5108 u29 29) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2226,(R Z5638 u32 32),Z2226,Z2226⟩,⟨Z3319,Z6727,Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),Z4564,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1706,(R (R Z5213 u22 22) u91 91),Z1706,Z1706⟩,⟨(R Z2423 u45 45),(R Z5782 u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3564,Z6898,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z765 12),Z4723,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1924,(R Z5310 u22 22),Z1924,Z1924⟩,⟨(R u116 Z2642 116),(R Z5990 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3789,Z7147,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4138 u32 32) u84 84),Z7497,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5037 u14 14),Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R (R Z5547 u29 29) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2949 121),(R Z6454 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4367 u91 91) u127 127),(R Z7758 u28 28),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5138 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2248,Z5711,Z2248,Z2248⟩,⟨Z3372,Z6761,Z3372,Z3372⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4607 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1751 100),(R (R Z5233 u22 22) u29 29),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2472,(R Z5807 u117 117),Z2472,Z2472⟩,⟨Z3635,(R Z6993 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R (R Z4920 u14 14) u84 84) u127 127),Z811,Z811⟩,⟨Z1963,(R (R (R Z5439 u32 32) u91 91) u117 117),Z1963,Z1963⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6066,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3833,Z7204,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R Z7252 u28 28),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4960 u14 14) u91 91),Z897,Z897⟩,⟨(R u7 Z1996 7),(R Z5475 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,(R Z6194 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z270 u22 22),(R Z4172 u84 84),(R Z7568 u28 28),(R Z270 u22 22)⟩,⟨(R u7 Z1146 7),(R (R (R Z5058 u22 22) u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z5579 u29 29),Z2171,Z2171⟩,⟨(R u57 Z3030 57),(R Z6550 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4435 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1582,(R Z5162 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z5744,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3445,Z6835,Z3445,Z3445⟩⟩,⟨⟨Z693,Z4674,Z693,Z693⟩,⟨(R u100 Z1799 100),(R (R Z5273 u22 22) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2515 57),(R Z5851 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3707,Z7084,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4084 u14 14),Z7349,(R u65 Z34 65)⟩,⟨Z941,(R (R Z4981 u14 14) u32 32),Z941,Z941⟩,⟨Z2038,(R (R Z5499 u91 91) u117 117),Z2038,Z2038⟩,⟨Z2851,Z6322,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z312 7),(R Z4219 u22 22),Z7626,(R u7 Z312 7)⟩,⟨Z1201,(R (R Z5092 u84 84) u91 91),Z1201,Z1201⟩,⟨Z2210,(R (R Z5616 u32 32) u127 127),Z2210,Z2210⟩,⟨(R Z3120 u128 128),Z6650,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4515,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5185 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),(R Z5770 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z6886,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1862 100),(R Z5298 u22 22),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2598 116),(R (R Z5870 u117 117) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3761,(R Z7108 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u14 14),(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5016 u14 14),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2070,(R (R Z5518 u29 29) u32 32),Z2070,Z2070⟩,⟨(R u116 Z2916 116),Z6402,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4326 u91 91),(R Z7737 u28 28),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),(R (R Z5112 u29 29) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2234,(R (R Z5642 u32 32) u127 127),Z2234,Z2234⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z548 12),(R Z4575 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1729,(R (R (R Z5218 u22 22) u91 91) u117 117),Z1729,Z1729⟩,⟨(R u109 Z2428 109),Z5786,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3570,(R Z6907 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z788,(R (R (R Z4906 u14 14) u84 84) u91 91),Z788,Z788⟩,⟨Z1937,(R (R Z5420 u29 29) u91 91),Z1937,Z1937⟩,⟨(R u116 Z2646 116),Z6006,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3806,Z7158,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4147 u84 84),(R Z7512 u28 28),(R u12 Z155 12)⟩,⟨Z1115,(R (R Z5041 u14 14) u127 127),Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R Z5553 u29 29),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6478,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4386 u29 29),(R Z7763 u28 28),(R u71 Z362 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5143 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2255 12),(R Z5716 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3378,(R Z6783 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z628,Z4615,Z628,Z628⟩,⟨Z1755,(R (R Z5240 u22 22) u32 32),Z1755,Z1755⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5812 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3645,Z7005,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4926 u14 14) u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,(R Z5454 u91 91),Z1969,Z1969⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6098,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3854,(R Z7217 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4049 u14 14) u84 84),Z7258,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z4964 u14 14) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5480 u91 91) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2829,Z6214,Z2829,Z2829⟩⟩,⟨⟨Z288,(R Z4178 u84 84),(R Z7588 u28 28),Z288⟩,⟨(R u71 Z1161 71),(R (R Z5063 u22 22) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,(R (R Z5585 u29 29) u127 127),Z2185,Z2185⟩,⟨(R u57 Z3034 57),Z6570,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4448 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5173 u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u109 Z2334 109),(R (R Z5749 u117 117) u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3472,(R Z6843 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z703 u94 94),Z4683,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5278 u22 22),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2522 57),Z5855,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,Z7088,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4095 u14 14),(R Z7401 u28 28),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R Z4986 u14 14) u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u36 36),(R (R Z5503 u91 91) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6350,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4230 u22 22),(R Z7690 u28 28),(R u7 Z317 7)⟩,⟨(R Z1207 u32 32),(R (R Z5097 u84 84) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,(R (R Z5621 u32 32) u117 117),Z2217,Z2217⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6674,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4539 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z5774,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,Z6890,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z740 71),(R Z4711 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R (R Z5302 u22 22) u127 127),Z1871,Z1871⟩,⟨Z2611,Z5958,Z2611,Z2611⟩,⟨Z3776,(R Z7129 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4121 u22 22) u84 84),(R Z7450 u28 28),(R u65 Z71 65)⟩,⟨Z1051,(R (R Z5020 u14 14) u127 127),Z1051,Z1051⟩,⟨(R u100 Z2074 100),(R Z5533 u29 29),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2928 u128 128),Z6418,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z334,(R Z4346 u91 91),(R Z7744 u28 28),Z334⟩,⟨(R u121 Z1280 121),(R (R Z5117 u32 32) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R (R Z5646 u32 32) u127 127),Z2238,Z2238⟩,⟨Z3337,Z6744,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z555 12),(R Z4586 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1735 u36 36),(R (R (R Z5222 u22 22) u29 29) u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2434,Z5797,Z2434,Z2434⟩,⟨Z3577,Z6935,Z3577,Z3577⟩⟩,⟨⟨Z800,(R (R Z4911 u14 14) u84 84),Z800,Z800⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5428 u29 29) u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2651,Z6026,Z2651,Z2651⟩,⟨Z3824,Z7169,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R Z4152 u84 84),(R Z7522 u28 28),Z194⟩,⟨(R Z1124 u94 94),(R Z5045 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5558 u29 29) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6498,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4402 u29 29),Z7809,(R u71 Z366 71)⟩,⟨Z1487,(R (R Z5147 u84 84) u127 127),Z1487,Z1487⟩,⟨(R u100 Z2270 100),(R Z5721 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3385,Z6799,Z3385,Z3385⟩⟩,⟨⟨(R u109 Z635 109),Z4650,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1779,(R (R Z5244 u22 22) u32 32),Z1779,Z1779⟩,⟨Z2489,Z5838,Z2489,Z2489⟩,⟨Z3661,Z7040,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4931 u14 14) u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,(R Z5459 u91 91),Z1974,Z1974⟩,⟨(R (R Z2740 u54 54) u61 61),Z6126,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7223,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z7240,(R u1 Z7 1)⟩,⟨Z859,(R (R (R Z4936 u14 14) u22 22) u127 127),Z859,Z859⟩,⟨(R u7 Z1984 7),(R Z5466 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),Z6150,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4162 u84 84),(R Z7528 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5050 u14 14) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z5570 u29 29),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z386,(R Z4414 u29 29),Z7845,Z386⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5153 u84 84) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),(R Z5737 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3425,Z6811,Z3425,Z3425⟩⟩,⟨⟨Z646,(R Z4659 u117 117),Z646,Z646⟩,⟨(R Z1790 u36 36),(R (R Z5264 u22 22) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2503 u128 128),(R Z5843 u117 117),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3672,Z7068,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4063 u14 14) u91 91),Z7287,(R u65 Z27 65)⟩,⟨Z922,(R (R Z4973 u14 14) u29 29),Z922,Z922⟩,⟨(R u71 Z2021 71),(R Z5492 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z6258,Z2836,Z2836⟩⟩,⟨⟨Z293,(R (R Z4187 u84 84) u127 127),(R Z7593 u28 28),Z293⟩,⟨(R u71 Z1171 71),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2191,(R Z5608 u32 32),Z2191,Z2191⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6610,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4458 u32 32),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1649,(R Z5178 u84 84),Z1649,Z1649⟩,⟨(R (R u109 Z2345 109) u125 125),Z5756,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4692 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1853 100),(R Z5283 u22 22),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2548 121),Z5860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3753,Z7096,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4105 u14 14) u117 117),Z7419,(R u1 Z44 1)⟩,⟨Z973,(R Z5006 u14 14),Z973,Z973⟩,⟨Z2059,(R (R Z5508 u91 91) u127 127),Z2059,Z2059⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6370,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4246 u22 22),(R Z7696 u28 28),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5104 u29 29) u84 84),Z1223,Z1223⟩,⟨Z2223,(R Z5633 u32 32),Z2223,Z2223⟩,⟨(R (R Z3235 u61 61) u64 64),Z6713,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4556,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1700 65),(R (R (R Z5209 u22 22) u32 32) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,(R Z5779 u117 117),Z2409,Z2409⟩,⟨Z3550,Z6895,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4718 u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u109 Z1902 109),(R (R Z5307 u22 22) u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2635 u52 52),Z5978,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,(R Z7136 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4131 u84 84) u91 91),Z7483,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5027 u14 14),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R (R Z5541 u29 29) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6438,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4362 u91 91),(R Z7754 u28 28),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5123 u32 32) u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R (R Z5652 u32 32) u127 127),Z2243,Z2243⟩,⟨Z3353,(R Z6754 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4602,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1744,(R (R Z5230 u22 22) u29 29),Z1744,Z1744⟩,⟨Z2459,Z5804,Z2459,Z2459⟩,⟨Z3620,(R Z6982 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z808,(R (R (R Z4917 u14 14) u84 84) u117 117),Z808,Z808⟩,⟨Z1959,(R (R Z5436 u32 32) u91 91),Z1959,Z1959⟩,⟨(R u116 Z2693 116),Z6050,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3829,Z7195,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R Z7248 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R (R Z4956 u14 14) u91 91),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1992 7),(R Z5470 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z6178,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R Z4166 u84 84),Z7557,Z247⟩,⟨(R u7 Z1141 7),(R Z5054 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R Z5574 u29 29),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3021 57),(R Z6538 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4430 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1572,(R Z5158 u84 84),Z1572,Z1572⟩,⟨(R Z2291 u76 76),Z5741,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3437,Z6825,Z3437,Z3437⟩⟩,⟨⟨Z683,Z4668,Z683,Z683⟩,⟨(R u100 Z1794 100),(R Z5270 u22 22),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2507,(R Z5847 u117 117),Z2507,Z2507⟩,⟨Z3690,Z7078,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4078 u14 14),(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨Z935,(R (R Z4977 u14 14) u29 29),Z935,Z935⟩,⟨Z2030,(R Z5496 u91 91),Z2030,Z2030⟩,⟨Z2843,Z6306,Z2843,Z2843⟩⟩,⟨⟨Z297,(R (R Z4203 u22 22) u32 32),Z7608,Z297⟩,⟨Z1177,(R (R (R Z5088 u29 29) u84 84) u91 91),Z1177,Z1177⟩,⟨Z2197,(R (R Z5613 u32 32) u117 117),Z2197,Z2197⟩,⟨(R u116 Z3105 116),Z6634,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z473,(R (R Z4466 u32 32) u127 127),Z473,Z473⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5182 u84 84) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5760 u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3512,Z6880,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),Z4699,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1859 100),(R Z5295 u22 22),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5866,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3758,Z7100,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4110 u14 14),Z7439,(R u65 Z64 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5011 u14 14) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u100 Z2067 100),(R (R Z5515 u29 29) u32 32),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u116 Z2910 116),Z6386,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4251 u22 22) u127 127),(R Z7733 u28 28),(R u71 Z327 71)⟩,⟨(R Z1230 u84 84),(R (R Z5109 u29 29) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2228,(R (R Z5639 u32 32) u117 117),Z2228,Z2228⟩,⟨Z3321,Z6731,Z3321,Z3321⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4570,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1712,(R (R Z5215 u22 22) u91 91),Z1712,Z1712⟩,⟨(R Z2425 u45 45),(R Z5783 u117 117),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z776 12),(R Z4730 u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1925,(R (R Z5311 u22 22) u127 127),Z1925,Z1925⟩,⟨(R u116 Z2643 116),Z5994,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3801,Z7148,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4139 u32 32) u84 84),Z7501,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R Z5038 u14 14) u117 117),Z1109,Z1109⟩,⟨(R u57 Z2099 57),(R Z5548 u29 29),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2951 121),Z6462,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4371 u29 29) u32 32),(R Z7759 u28 28),(R u7 Z343 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5139 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2249 12),Z5712,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3373,Z6779,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4609,Z599,Z599⟩,⟨(R u100 Z1752 100),(R (R (R Z5234 u22 22) u29 29) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5808,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3639,(R Z6995 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,(R (R Z5440 u32 32) u91 91),Z1965,Z1965⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6070,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3835,(R Z7205 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R Z7253 u28 28),(R u65 Z19 65)⟩,⟨Z909,(R (R Z4961 u14 14) u91 91),Z909,Z909⟩,⟨(R u7 Z1997 7),(R Z5476 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z6198,Z2826,Z2826⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4174 u84 84) u117 117),(R Z7578 u28 28),(R (R Z271 u14 14) u22 22)⟩,⟨(R u7 Z1148 7),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,(R (R Z5582 u29 29) u117 117),Z2175,Z2175⟩,⟨(R u57 Z3031 57),(R Z6554 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4443 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u91 91),(R Z5163 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u109 Z2328 109),Z5745,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3446,(R Z6839 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z699 u94 94),Z4675,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1817,(R Z5274 u22 22),Z1817,Z1817⟩,⟨(R u57 Z2516 57),(R Z5852 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3708,(R Z7085 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R Z4086 u14 14),(R Z7358 u28 28),Z35⟩,⟨Z942,(R (R Z4982 u14 14) u32 32),Z942,Z942⟩,⟨Z2044,(R Z5500 u91 91),Z2044,Z2044⟩,⟨(R (R Z2872 u117 117) u127 127),Z6330,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4226 u22 22),Z7627,(R u7 Z314 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5093 u84 84) u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2212,(R Z5618 u32 32),Z2212,Z2212⟩,⟨(R u126 Z3204 126),Z6654,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4531,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R (R Z5186 u84 84) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z5771,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z6887,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),(R Z4706 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5299 u22 22) u117 117),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2599 116),(R (R Z5871 u117 117) u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3762,Z7114,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u14 14),(R Z7447 u28 28),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R (R Z5017 u14 14) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2071,(R (R Z5519 u29 29) u32 32),Z2071,Z2071⟩,⟨(R u116 Z2917 116),Z6406,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4330 u91 91),(R Z7740 u28 28),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5113 u29 29) u84 84),Z1235,Z1235⟩,⟨Z2235,(R (R Z5643 u32 32) u117 117),Z2235,Z2235⟩,⟨Z3328,Z6737,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z550 12),Z4579,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1731,(R (R Z5219 u22 22) u91 91),Z1731,Z1731⟩,⟨(R u109 Z2429 109),(R Z5787 u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3572,Z6913,Z3572,Z3572⟩⟩,⟨⟨Z794,(R (R (R Z4907 u14 14) u29 29) u84 84),Z794,Z794⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5422 u29 29) u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2647 116),Z6010,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3808,Z7163,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4148 u84 84),Z7513,(R u12 Z158 12)⟩,⟨Z1118,(R Z5042 u14 14),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z5554 u29 29),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z6482,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4394 u29 29),(R Z7765 u28 28),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2258 12),Z5718,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3380,Z6789,Z3380,Z3380⟩⟩,⟨⟨(R u109 Z629 109),Z4616,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1757,(R (R Z5241 u22 22) u32 32),Z1757,Z1757⟩,⟨Z2484,Z5814,Z2484,Z2484⟩,⟨Z3647,Z7027,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4927 u14 14) u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,(R Z5455 u91 91),Z1971,Z1971⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6102,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3858,Z7219,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4050 u14 14) u84 84),Z7261,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4965 u14 14) u91 91) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5488 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2830,Z6218,Z2830,Z2830⟩⟩,⟨⟨Z289,(R Z4182 u84 84),(R Z7589 u28 28),Z289⟩,⟨(R u71 Z1163 71),(R (R Z5064 u22 22) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,(R (R Z5586 u29 29) u127 127),Z2186,Z2186⟩,⟨(R u121 Z3046 121),Z6574,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4450 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5174 u84 84) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u109 Z2336 109),Z5750,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3495,(R Z6844 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z704 u94 94),Z4684,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1848 100),(R Z5279 u22 22),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2524 57),(R Z5856 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3715,Z7090,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u14 14),Z7407,(R u1 Z39 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4987 u14 14) u32 32) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2053 u36 36),(R (R Z5504 u91 91) u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2876 u127 127),Z6354,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4231 u22 22),(R Z7691 u28 28),(R u71 Z318 71)⟩,⟨Z1210,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1210,Z1210⟩,⟨Z2219,(R Z5622 u32 32),Z2219,Z2219⟩,⟨Z3231,Z6678,Z3231,Z3231⟩⟩,⟨⟨Z493,Z4543,Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z5190 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),(R Z5775 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z6891 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4714 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u45 45),(R (R Z5303 u22 22) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2613,Z5962,Z2613,Z2613⟩,⟨Z3778,(R Z7130 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4122 u22 22) u84 84),(R Z7452 u28 28),Z87⟩,⟨Z1054,(R Z5023 u14 14),Z1054,Z1054⟩,⟨(R u100 Z2075 100),(R Z5536 u29 29),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2939 57),Z6422,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4348 u91 91),(R Z7747 u28 28),(R u7 Z335 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5118 u32 32) u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2239,(R (R Z5647 u32 32) u117 117),Z2239,Z2239⟩,⟨Z3339,Z6749,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z557 12),(R Z4587 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1739 100),(R (R Z5224 u22 22) u29 29),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u109 Z2438 109),Z5800,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3579,(R Z6949 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z804,(R (R Z4912 u14 14) u84 84),Z804,Z804⟩,⟨Z1951,(R (R (R Z5430 u29 29) u91 91) u127 127),Z1951,Z1951⟩,⟨Z2656,Z6030,Z2656,Z2656⟩,⟨Z3825,Z7184,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4153 u84 84),(R Z7523 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5046 u14 14) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5566 u29 29),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2963 121),Z6502,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4403 u29 29),Z7812,(R u71 Z367 71)⟩,⟨Z1490,(R Z5148 u84 84),Z1490,Z1490⟩,⟨Z2271,Z5723,Z2271,Z2271⟩,⟨Z3386,Z6800,Z3386,Z3386⟩⟩,⟨⟨Z637,Z4651,Z637,Z637⟩,⟨Z1782,(R (R Z5245 u22 22) u32 32),Z1782,Z1782⟩,⟨Z2493,(R Z5839 u117 117),Z2493,Z2493⟩,⟨Z3663,Z7042,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4932 u14 14) u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,(R (R Z5460 u91 91) u117 117),Z1975,Z1975⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6130 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z7224,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37282 ok37282)
