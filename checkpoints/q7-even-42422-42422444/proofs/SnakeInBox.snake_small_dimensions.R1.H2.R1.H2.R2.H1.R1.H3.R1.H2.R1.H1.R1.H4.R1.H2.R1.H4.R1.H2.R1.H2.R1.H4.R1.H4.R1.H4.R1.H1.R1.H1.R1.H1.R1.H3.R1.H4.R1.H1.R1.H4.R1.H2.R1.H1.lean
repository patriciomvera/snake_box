import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s39210 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 7969741122048971030554) (lf 155653)) (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 9150503900445091135552) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 1130522264061280282) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3539327) (lf 7969876238833885413418) (lf 42334217707533)) (node (lf 96768634470540) (lf 128655075131446) (lf 96768634470540) (lf 96768634470540)) (node (lf 6510157841) (lf 9371900864724097204300) (lf 6510157841) (lf 6510157841)) (node (lf 140203773485231) (lf 134703329247300) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509573) (lf 1144034161448697946) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669479) (lf 136353804124246) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 9371999951612480929882) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161176) (lf 828753600028393480) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981871590655615114) (lf 15033172008) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 1103489670241091596) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 855785093665898508) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3490145) (lf 7453232293481722200100) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1144008871808286764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455107) (lf 8486484164185122619456) (lf 113813212455107) (lf 113813212455107)) (node (lf 16711983305) (lf 1103503965503078436) (lf 16711983305) (lf 16711983305))) (node (node (lf 7527046286980775231620) (lf 475147) (lf 882809992917844030) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 17046683706) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150639015030982262860) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 105563585773596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228341803) (lf 128658162139236) (lf 4228341803) (lf 4228341803)) (node (lf 16711885013) (lf 9150666050922397696102) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884026638398) (lf 855785093397463048) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302559) (lf 131948912001064) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 963880277192015930) (lf 55531042021443) (lf 55531042021443)) (node (lf 8265145767599913156766) (lf 1130496974890811412) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457321) (lf 7453223277486374420500) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 7453367401470543560740) (lf 10000343173)) (node (lf 1333091880732491784) (lf 9371900847131911159852) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5167947789) (lf 8265060189303468556360) (lf 5167947789) (lf 5167947789)) (node (lf 13355938164155175485482) (lf 1103503965637296166) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 16643981323) (lf 8781560010671462629438) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 119860189937736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 8412697199984778100822) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056371) (lf 5682227753418909384712) (lf 2056371) (lf 2056371))) (node (node (lf 1237129) (lf 954848888547131420) (lf 1237129) (lf 1237129)) (node (lf 69823350956091) (lf 1008906378532044854) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 1130496974085505032) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 8781623031379431981064) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1080976068271767592) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 1144031961552699450) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806307) (lf 1130494776001740822) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 6493947550754970746902) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 7453367402570055188518) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8855491092258906521644) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8265123239698251857992) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291535) (lf 1103512761998884906) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 131948912001035) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 136353133035596) (lf 1466419) (lf 1466419)) (node (lf 16577667287) (lf 9371999949413457674326) (lf 16577667287) (lf 16577667287)) (node (lf 7986798679) (lf 7231799291609604079624) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684649324680) (lf 954857684640038952) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140200551833759) (lf 7822320307239519846454) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832738461) (lf 1130534357481406472) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8781343810401557757964) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880251736208) (lf 1053965465221333032) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15503909065) (lf 1144046255204073530) (lf 15503909065) (lf 15503909065)) (node (lf 195719848542244) (lf 1103512760656707606) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 8781415873493153955862) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286727) (lf 3342681) (lf 855785094605422618) (lf 286727)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 8412670166292385923136) (lf 13490495625) (lf 13490495625)) (node (lf 15504007335) (lf 1130494776941264932) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000834017446539126980612) (lf 94560953106439) (lf 8191327239711350259754) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 12885426234) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473472877395984) (lf 8855401037858544992332) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 9372026984762366017710) (lf 138003206307928) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537312403) (lf 1144040758518464614) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322647) (lf 126458467762266) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498056) (lf 9150612004428334268512) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1121531563521802424) (lf 6494019600652427411464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 16107044904) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 9371981917422762115126) (lf 1614019) (lf 1614019)) (node (lf 140202833862871) (lf 1103503963892465676) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162395) (lf 7453340366678639755276) (lf 3162395) (lf 3162395)))) (node (node (node (lf 873787397950750852) (lf 3424613) (lf 7010528450110397169700) (lf 873787397950750852)) (node (lf 127005875298467) (lf 7896107278036934131756) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 8486511185782886891584) (lf 129206375243971) (lf 129206375243971)) (node (lf 131956832239816) (lf 1103475378334548006) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 385055) (lf 12886040640) (lf 909834889216999492) (lf 385055)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8265105231896812109908) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 1103503967650562116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 117658213859356) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843240136) (lf 9372063014101892137072) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1148555360443547838) (lf 1071957875511640072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4228112407) (lf 1080969471201902632) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1117002666804314170) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371950412022486253726) (lf 1103486372243030036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244331) (lf 7969759133148945661972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 58827831861283) (lf 8855419034664868462636) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849485) (lf 7896161336625625464904) (lf 121509793849485) (lf 121509793849485)) (node (lf 1126030764498763946) (lf 1103478677137915946) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 3288473613) (lf 100059450884103) (lf 8191327254005001420868) (lf 3288473613)) (node (lf 106114751783085) (lf 128656283091016) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406084) (lf 9371927891819419615318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056518695862450) (lf 8781280757807751200776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563860617) (lf 1144000075715264540) (lf 14563860617) (lf 14563860617)) (node (lf 69823216672815) (lf 1080963973643714614) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 138001058430984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023))) (node (node (lf 1581215) (lf 1008922871206674472) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 1117012562409111610) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 1130500273559961622) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 8781343815899115896854) (lf 3277119) (lf 3277119)))) (node (node (node (lf 109960827576452) (lf 3473785) (lf 8781559997477323096102) (lf 109960827576452)) (node (lf 3020251173) (lf 9372026947921477763116) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 8412724213885960978504) (lf 16040714443) (lf 16040714443)) (node (lf 110621361574202983892762670) (lf 1103486374122078256) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5570256915) (lf 1008911878976176192) (lf 5570256915) (lf 5570256915)) (node (lf 12282388643) (lf 123159530176596) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 8486511200076538052698) (lf 16577716439) (lf 16577716439)) (node (lf 16712130791) (lf 8781325793804024987656) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 1035922479140667432) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287591070) (lf 7896125297933001785398) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701915) (lf 1103466580496564236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 1117021358502264872) (lf 2886000675) (lf 2886000675)) (node (lf 117661570236610) (lf 7896107289032050409536) (lf 117661570236610) (lf 117661570236610)) (node (lf 125909316706469) (lf 1130494776270176282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 909828289865531414) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 7453340374375221149722) (lf 548899)) (node (lf 1026915284114751620) (lf 8633895976193365557292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 9371900858127027437632) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175128805) (lf 1130500274499485732) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293049477) (lf 131950724382760) (lf 1071957878195994672) (lf 95118293049477)) (node (lf 3154468903) (lf 14362001466) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8855419052257054507084) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 138004682702958) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295474325) (lf 10469310492) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 139652607492186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 9150639026026098540640) (lf 14564384981) (lf 14564384981)) (node (lf 2056413) (lf 7453250292487068925960) (lf 2056413) (lf 2056413))) (node (node (lf 10537361557) (lf 918834384642424872) (lf 10537361557) (lf 10537361557)) (node (lf 1663171) (lf 963875879145439290) (lf 1663171) (lf 1663171)) (node (lf 122610245099727) (lf 1103464382010146836) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293467) (lf 6272568606372032331796) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 828759099465662500) (lf 2483101701)) (node (lf 126456052375714) (lf 7896125292435443646508) (lf 126456052375714) (lf 126456052375714)) (node (lf 8043708269824413548682) (lf 9371981922920320254016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 134702523793446) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 13691347020) (lf 972888582535184458) (lf 1302673)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 8855464092651374805076) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251))) (node (node (lf 14429905047) (lf 126454307012636) (lf 14429905047) (lf 14429905047)) (node (lf 532539) (lf 136355146301546) (lf 532539) (lf 532539)) (node (lf 1558297154224275530) (lf 1130484879457419272) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 1026930672914726952) (lf 1302679) (lf 1302679)) (node (lf 117111478853827) (lf 1080976068271767610) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321437) (lf 1103500665894404116) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 7453340371076686266388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 855785095410728998) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 8855446056262632734764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960038027404) (lf 9371900862525073948744) (lf 120960038027404) (lf 120960038027404)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999))) (node (node (lf 401425) (lf 1008906381418037302) (lf 401425) (lf 401425)) (node (lf 132504104607917) (lf 116561923440716) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 8855446079352376918102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 6493920521460625080328) (lf 2023543) (lf 2023543))) (node (node (lf 1777813) (lf 8265096193911231774748) (lf 1777813) (lf 1777813)) (node (lf 96114251527134608588390430) (lf 7896071254737473241142) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853205) (lf 1130511267736879112) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 1581213) (lf 1117009263874179112) (lf 1581213) (lf 1581213)) (node (lf 7822338331541218279556) (lf 1117015860944044090) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 1130507970141470742) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 828753600967917590) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 3219847) (lf 7969786166841337839658) (lf 352267)) (node (lf 3288702989) (lf 109963377180726) (lf 3288702989) (lf 3288702989)) (node (lf 5302231113) (lf 9150611991234194735176) (lf 5302231113) (lf 5302231113)) (node (lf 132507192090799) (lf 1103492971191943216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 963886874261880843) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 136353669906516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 9371954915616207143002) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7453178234893030866952) (lf 17114783959) (lf 17114783959))) (node (node (lf 85232590831888008332066826) (lf 12214255656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592305) (lf 8265096208204882935862) (lf 4362592305) (lf 4362592305)) (node (lf 52232909938767) (lf 1103473177566429196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 11543199788) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178882) (lf 9150485886046581620800) (lf 126458200178882) (lf 126458200178882)) (node (lf 61029808365607) (lf 138001058578458) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 8191210135125922136086) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 8191264180520473935898) (lf 1335429)) (node (lf 1368103) (lf 981879282807029804) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8855401031261475225664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175128777) (lf 1103489671851704356) (lf 16175128777) (lf 16175128777))) (node (node (lf 6346382602072256233604) (lf 1053936880133685292) (lf 7969876242132420296752) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 15435874362) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 9371954907919625748556) (lf 6107586579) (lf 6107586579)) (node (lf 16175194289) (lf 1103500668712976446) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 8264916049926136627228) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 131956428636256) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885015) (lf 9372063005305799114848) (lf 16711885015) (lf 16711885015)) (node (lf 69826438225983) (lf 7010555456314998652936) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230797) (lf 119852807700520) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 1080969471201902650) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612319) (lf 1103472078591655956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 8191029990041315360788) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3539303) (lf 855785095276511268) (lf 4630618117)) (node (lf 22542605918217) (lf 9150503889449974857772) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 9372062987713613070400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098570) (lf 1103489671985922086) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 15301640203) (lf 1071975470918910040) (lf 1433739)) (node (lf 62125695672361) (lf 139650862661696) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531270608053633044) (lf 9150639019429028773972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 1130525566756962392) (lf 2023635) (lf 2023635))) (node (node (lf 963870386419851410) (lf 139648446742556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532509) (lf 864791188308705334) (lf 532509) (lf 532509)) (node (lf 12765570287405265141786) (lf 1103472077786349576) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 981896874993221672) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 1053958868151468090) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8191327227616722354196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3424627) (lf 999900283486847014) (lf 319495)) (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 647243) (lf 8634040106774604464200) (lf 647243) (lf 647243)) (node (lf 62129856897103) (lf 1130514568553513002) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187977) (lf 1144014369366392843) (lf 1187977) (lf 1187977)) (node (lf 1080969475564880044) (lf 125358016593996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151126) (lf 8855464093750886432854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 8781316786604770230280) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515657) (lf 11543085096) (lf 1515657) (lf 1515657)) (node (lf 140200686117047) (lf 8633941017687197483062) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 1130522262853320712) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 1581201) (lf 1008926169741606952) (lf 1581201) (lf 1581201)) (node (lf 8412670172896167501956) (lf 1144040757645852730) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 1103500666028621846) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 7010528442413815775254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1400971) (lf 3408255) (lf 999900283755282474) (lf 1400971)) (node (lf 95119232770189) (lf 119858981978166) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583932489) (lf 9150666034429723279432) (lf 7583932489) (lf 7583932489)) (node (lf 140203773485287) (lf 1103512762401538096) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 125358687682646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 9150621008329054142554) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 7231862342004387381256) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407060603027) (lf 13690830888) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575601) (lf 8486466144289054965814) (lf 12953575601) (lf 12953575601)) (node (lf 69825364418591) (lf 1130500272888872972) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227925) (lf 7010555458514021908492) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 8412634137495366893632) (lf 48933166948361) (lf 48933166948361)) (node (lf 1612353545167495206) (lf 1130511268944838682) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3473749) (lf 8781623039076013375510) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 7453250302382673575962) (lf 286725)) (node (lf 55528088969251) (lf 126455380754476) (lf 55528088969251) (lf 55528088969251)) (node (lf 1777865) (lf 9371864829330008408128) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 1130525562596212762) (lf 2023655) (lf 2023655))) (node (node (lf 42334217805837) (lf 10469212167) (lf 7969903260431649685546) (lf 42334217805837)) (node (lf 95119165653132) (lf 131953610063926) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396644405983100600336) (lf 8043744298613848326220) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 140203773452495) (lf 134703731900490) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1243008891726479364) (lf 1117015862219309152) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642841255) (lf 139652339056726) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 9150666044325327929434) (lf 66526426865737) (lf 66526426865737)) (node (lf 25233924184) (lf 7231871349203642138632) (lf 25233924184) (lf 25233924184))) (node (node (lf 981870491076804746) (lf 15301640232) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570601027) (lf 9371927874227233570870) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195727) (lf 1103492968776024076) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7969741127546529169444) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 8633941012189639344172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 8855419045659984740416) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081609) (lf 1130525563267301412) (lf 16712081609) (lf 16712081609))) (node (node (lf 253969) (lf 1138746) (lf 909831590682116158) (lf 253969)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 9371999943915899535436) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 1103492972534120516) (lf 811091) (lf 811091))) (node (node (lf 10256777044239291965446) (lf 109961632350236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341787) (lf 131956697071716) (lf 4228341787) (lf 4228341787)) (node (lf 15101272265) (lf 9372063008604333998182) (lf 15101272265) (lf 15101272265)) (node (lf 140203773386943) (lf 909828288926007304) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 139646432919592) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 981894675969933370) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918371161194654) (lf 1103478675661520916) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3522857) (lf 828753600833699860) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 8191264186018032074788) (lf 11074084997)) (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 8855355999663247949896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 1130525563401519142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 927837191354318986) (lf 16644137080) (lf 8191327250706466537534) (lf 927837191354318986)) (node (lf 91882494582086001678942224) (lf 123158724870216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 8634058128869695373398) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 1515671) (lf 963856087936090140) (lf 1515671) (lf 1515671)) (node (lf 69823350956087) (lf 1026920777309962294) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1103478674856214536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 1302685) (lf 1117004865827602472) (lf 1302685) (lf 1302685)) (node (lf 117111478853765) (lf 1035947767908483130) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 1103475377260806166) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7010456384819777716246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 7969876236634862157862) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 9150638997438796218412) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 8634058121173113978952) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 1130534359763107882) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 139646432919563) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 139651667968076) (lf 3959873587) (lf 3959873587)) (node (lf 14564384919) (lf 9150666042126304673878) (lf 14564384919) (lf 14564384919)) (node (lf 7986798647) (lf 7453160220494521352200) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 963864884028997672) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 7896107283534492270646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265136760400524181660) (lf 1103463281961631756) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260685) (lf 6272631652368769122316) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1080987063388209192) (lf 1335331) (lf 1335331)) (node (lf 15503843523) (lf 1144050653250650170) (lf 15503843523) (lf 15503843523)) (node (lf 195719848296484) (lf 1130534358420930582) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244363) (lf 7010555464011580047382) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 909828290133966874) (lf 548871)) (node (lf 125905692565637) (lf 139649520484396) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 8486457142587358347328) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 1103475378200330276) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 94560953106443) (lf 8781650071668893925418) (lf 81000834017453136196747268)) (node (lf 3288719399) (lf 13422362682) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473472743178256) (lf 9150548943038434689100) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8855513644349823500462) (lf 134705074077790) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408787) (lf 1080992562758418538) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 128657491050586) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 9371972933313251541088) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089211) (lf 828755799051681800) (lf 2089211) (lf 2089211))) (node (node (lf 1946378261) (lf 16643981352) (lf 1946378261) (lf 1946378261)) (node (lf 13624713411) (lf 9371999931821271629878) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 1130525561656688652) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7453367388276404027404) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3457381) (lf 7231889378995314442276) (lf 1089541)) (node (lf 127005875364007) (lf 9150485875051465343020) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 8855446067257749012544) (lf 129207314784459) (lf 129207314784459)) (node (lf 136354878750920) (lf 1130496976098770982) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 647215) (lf 13422362635) (lf 972885284000301124) (lf 647215)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1103512763743715396) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 119857237147676) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 131956831289446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1103458883646619656) (lf 1794139) (lf 1794139)) (node (lf 1148555359906676926) (lf 7231979435594699227144) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375596055) (lf 918844280247222312) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150469) (lf 963882476215304250) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 1130507970007253012) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7453277320681902964756) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 828759099599880230) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 9150566939844758159404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126030764498567338) (lf 1130500274902138922) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 139277) (lf 100064886734902) (lf 8781623064364780814404) (lf 139277)) (node (lf 132503030849709) (lf 131954818023496) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406036) (lf 8412724221582542372950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 5534689829625983565832) (lf 2040053) (lf 2040053))) (node (node (lf 14564139159) (lf 8855301932278463594524) (lf 14564139159) (lf 14564139159)) (node (lf 69823216672799) (lf 1116992771199549494) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224362949183415074970) (lf 1103486371437723656) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 1843359) (lf 1026937269984591912) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 1144034160575987770) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 134702523662358) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 6493992586751244533782) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3506553) (lf 8191327237512327004198) (lf 1138699)) (node (lf 24741897609229) (lf 9372062976718496792620) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 8634085142770878251080) (lf 1827023) (lf 1827023)) (node (lf 132507192090855) (lf 1130507971886301232) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 1116998270033264704) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 125358553464916) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 8634085152666482901082) (lf 14967038103) (lf 14967038103)) (node (lf 16712130775) (lf 6125012661583527231496) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673615379) (lf 1053936877918584872) (lf 32437673615379) (lf 32437673615379)) (node (lf 9371810785588483047582) (lf 8043699250522946633782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701911) (lf 1130488178260787212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 3422904355) (lf 1144042956669141032) (lf 3422904355) (lf 3422904355)) (node (lf 126457663258818) (lf 8043681241621995257920) (lf 126457663258818) (lf 126457663258818)) (node (lf 15369543845) (lf 1130496975293464602) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 999900282413105174) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 8191210137324945391642) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8855256905078282829868) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 8265105220901695832128) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999717) (lf 134702523777060) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479093893) (lf 136348770959400) (lf 7231979457584931782704) (lf 112710479093893)) (node (lf 4228243499) (lf 14630469690) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 9150566957436944203852) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 1130511271360757822) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 1116978477548240924) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 125359358771296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 9371999954911015813216) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007261) (lf 7969759126551875895304) (lf 2007261) (lf 2007261))) (node (node (lf 10537361549) (lf 1144014369366392872) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 981890277923356730) (lf 1728707) (lf 1728707)) (node (lf 140202699612375) (lf 1130485979774369812) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309861) (lf 7231799298206673846292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 7010555471708161441828) (lf 4630585349)) (node (lf 126456052433063) (lf 8265060173910305767468) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634004080183119200394) (lf 9150639008433912496192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076801099) (lf 138001058676774) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433745) (lf 14227767307) (lf 999910180299456586) (lf 1433745)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 1103503968053215306) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 128653330300956) (lf 100615985488019) (lf 100615985488019)) (node (lf 483373) (lf 139653681234026) (lf 483373) (lf 483373)) (node (lf 1558297154224275482) (lf 1103464381204840456) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 1564831) (lf 1117002666804314152) (lf 1564831) (lf 1564831)) (node (lf 125907571876035) (lf 1117004865827602490) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321433) (lf 1130525562193559572) (lf 15101321433) (lf 15101321433)) (node (lf 3211569) (lf 7969849205141493235732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 882806693175001126) (lf 7231862348606289805445)) (node (lf 129204361732267) (lf 9150593961442522431532) (lf 129204361732267) (lf 129204361732267)) (node (lf 990904631520952460) (lf 8043744296414825070664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 1103489672254357546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 1035927979182309430) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 117661435084876) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416360585) (lf 8265105201110486532124) (lf 12416360585) (lf 12416360585)) (node (lf 96114251522628260181950494) (lf 8043645207327418089526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853197) (lf 1103492968507588616) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529))) (node (node (lf 1843357) (lf 1144030862041055272) (lf 1843357) (lf 1843357)) (node (lf 8412634141899923931268) (lf 1144037459110920250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7453232285785140805654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3416479) (lf 855785095679164458) (lf 614411)) (node (lf 3020201997) (lf 112162400469046) (lf 3020201997) (lf 3020201997)) (node (lf 6510207049) (lf 9371981927318366765128) (lf 6510207049) (lf 6510207049)) (node (lf 140203907735783) (lf 1130514568956166192) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 963886877818667092) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 8855464095949909688410) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 8781343808202534502408) (lf 17114783927) (lf 17114783927))) (node (node (lf 85232590957989897477251082) (lf 475176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451415) (lf 1130494775330652172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 9371846814931498893376) (lf 1646665) (lf 1646665)) (node (lf 1612353545167495266) (lf 1103486372645683226) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3375445) (lf 7969876227838769135638) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8781559990880253329434) (lf 1597573)) (node (lf 56628540153895) (lf 1035922479140782124) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 9371909865326282195008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999689) (lf 1103492970386636836) (lf 16711999689) (lf 16711999689))) (node (node (lf 7526974222789667537028) (lf 1144008872681259052) (lf 7969903263730184568880) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 15704342586) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8855464088253328293964) (lf 14430150867) (lf 14430150867)) (node (lf 16175186096) (lf 1130522266477199422) (lf 16175186096) (lf 16175186096))) (node (node (lf 47832446984211) (lf 9371720694350722990108) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 9371981942711529554020) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884563640414) (lf 7231916385199915925512) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10537312397) (lf 123151745237032) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 1116998268757737530) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 1103473178103300116) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260711) (lf 8781325800401094754324) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 909828290805055524) (lf 4630683653)) (node (lf 26940786663433) (lf 7896161321232462676012) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 1103492970520854566) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 15435874315) (lf 7453367415764194721854) (lf 1695883)) (node (lf 35737416572945) (lf 112163608428616) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237843) (lf 9150666041026793046100) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023603) (lf 1130534362850115672) (lf 2023603) (lf 2023603))) (node (node (lf 1237141) (lf 7084369465202851627036) (lf 1237141) (lf 1237141)) (node (lf 368669) (lf 918834384642457654) (lf 368669) (lf 368669)) (node (lf 122610379350219) (lf 1130493675550572552) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 8191264170624869285896) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 1008918473160097832) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 981902372551442490) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1103472078725873686) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 8781623037976501747732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3473779) (lf 1071957877524906022) (lf 1122313)) (node (lf 1053937981860438154) (lf 8855473077860397006892) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 778319) (lf 8855401035659521736776) (lf 778319) (lf 778319)) (node (lf 69826572574799) (lf 1103500667370799146) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 119852807700491) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 126457528238156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788950) (lf 9371972927815693402198) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 5682272789415183171592) (lf 8523800679) (lf 8523800679))) (node (node (lf 1777801) (lf 94561892663336) (lf 1777801) (lf 1777801)) (node (lf 140200686117039) (lf 8855301946572114755638) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101304989) (lf 1103503963624030216) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 1843345) (lf 1080983764853276712) (lf 1843345) (lf 1843345)) (node (lf 14430052547) (lf 1080992560946430010) (lf 14430052547) (lf 14430052547)) (node (lf 8634112179769926238370) (lf 1130522263792844822) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 7453250300183650320406) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1663115) (lf 3441023) (lf 7453340383171314171946) (lf 1663115)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096333) (lf 9372062992111659581512) (lf 7584096333) (lf 7584096333)) (node (lf 131407411994831) (lf 1130534360165761072) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 1008923973604081750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 126458199326806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769431) (lf 9371981937213971415130) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 14227767336) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526449) (lf 9150548930943806783542) (lf 12953526449) (lf 12953526449)) (node (lf 105784551419033653416149022) (lf 134702523580428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277077) (lf 7453277316283856453644) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 117659287601196) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 8486421113790339317824) (lf 5973286921) (lf 5973286921)) (node (lf 1892579) (lf 1103492969715548186) (lf 1892579) (lf 1892579)) (node (lf 3490133) (lf 7453223280784909303834) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 7453277323980437848090) (lf 548869)) (node (lf 55528357437477) (lf 128654404042796) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646729) (lf 7896161332227578953792) (lf 1646729) (lf 1646729)) (node (lf 1892519) (lf 1130534358689366042) (lf 1892519) (lf 1892519))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 8191264189316566958122) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 136351656640566) (lf 96768634421388) (lf 96768634421388)) (node (lf 12396716463577138528272) (lf 8265105227498765598796) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140203773452463) (lf 138002266783818) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 1080990363735162982) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841239) (lf 123159932829786) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 9372026973210245202010) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130777) (lf 7453232278088559411208) (lf 16712130777) (lf 16712130777))) (node (node (lf 981871590588432522) (lf 15435874344) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570650179) (lf 9150593966940080570422) (lf 5570650179) (lf 5570650179)) (node (lf 140202833862875) (lf 1130514566540247052) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293463) (lf 909828289194442764) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3375461) (lf 6494019616045590200356) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 9150449846254446313516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 9371927879724791709760) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664420122824) (lf 1103512761596231716) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 385041) (lf 12885426183) (lf 972881985465417790) (lf 385041)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9150666036628746534988) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1130514570298343492) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840811) (lf 136354743648356) (lf 3959840811) (lf 3959840811)) (node (lf 16711950553) (lf 9150666053121420951658) (lf 16711950553) (lf 16711950553)) (node (lf 1148555360443678942) (lf 972878683709308936) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228112411) (lf 954868679756480552) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1053952271081603130) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161129118) (lf 134702523645972) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 7453232284685629177876) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8781559996377811468324) (lf 13221568645)) (node (lf 58827831877675) (lf 9371909854331165917228) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 9150503904843137646664) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411765419) (lf 1103512761730449446) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 17046683655) (lf 8781650082664010203198) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 125357748158536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 8855419057754612645974) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763))) (node (node (lf 1777815) (lf 1035913683047759900) (lf 1777815) (lf 1777815)) (node (lf 34638576148511) (lf 1035927976698921014) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029675210) (lf 1130500272620437512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 5682263784414951669772) (lf 3416479) (lf 3416479))) (node (node (lf 12953313437) (lf 1144026463994478632) (lf 12953313437) (lf 12953313437)) (node (lf 125907571875973) (lf 1053962166686400570) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 1130496975025029142) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 7453178242589612261398) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 7969903258232626429990) (lf 9740205152083120300038)) (node (lf 3288703019) (lf 9371999926323713490988) (lf 3288703019) (lf 3288703019)) (node (lf 1695947) (lf 8855419050058031251528) (lf 1695947) (lf 1695947)) (node (lf 110621361578709332567638062) (lf 134702523875376) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 139647305891898) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 117661971955796) (lf 3691405347) (lf 3691405347)) (node (lf 14967038163) (lf 9372026971011221946454) (lf 14967038163) (lf 14967038163)) (node (lf 7986667575) (lf 7969669054559328321544) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437673631771) (lf 981879282806915112) (lf 32437673631771) (lf 32437673631771)) (node (lf 1144019871287656622) (lf 8265042165009354391606) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 1103464381473275916) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 828752500785184780) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 1117015860944044072) (lf 2617548835) (lf 2617548835)) (node (lf 15503909059) (lf 7527172407557188288576) (lf 15503909059) (lf 15503909059)) (node (lf 15369789637) (lf 1103472078994309146) (lf 15369789637) (lf 15369789637)) (node (lf 3293515) (lf 7453277321781414592534) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 972878684917268506) (lf 286739)) (node (lf 94569074278532) (lf 819749694074175532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1130496975964553252) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 94567328481320) (lf 909828291610361904) (lf 95118293082253)) (node (lf 4228259887) (lf 13690830906) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 138003608961118) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525670547) (lf 1117021359777448042) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 131956025983066) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 9150621011627589025888) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 7010528434717234380808) (lf 2056427) (lf 2056427))) (node (node (lf 1946378253) (lf 17046683688) (lf 1946378253) (lf 1946378253)) (node (lf 14161584323) (lf 9372026953419035902006) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 1103512759985618956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 8781559983183671934988) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3506533) (lf 7453250307880231714852) (lf 872488965)) (node (lf 100067236438178) (lf 9371846803936382615596) (lf 100067236438178) (lf 100067236438178)) (node (lf 129207314800843) (lf 9150593972437638709312) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549855944) (lf 1103478676869480486) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 81605370723245044590002182) (lf 13690830855) (lf 999906881764573252) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 1130534361507938372) (lf 2056437) (lf 2056437))) (node (node (lf 12282224791) (lf 123155772080156) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 1130480481410842632) (lf 52232909905995) (lf 52232909905995)) (node (lf 9408965512754617893054) (lf 7453340364479616499720) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375858207) (lf 954873077803057192) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 981896874993221690) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 1103489670777962516) (lf 6510338137) (lf 6510338137)) (node (lf 3309867) (lf 7969786154746709934100) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 7453277330577507614758) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9371927868729675431980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027460) (lf 8855392028460266979400) (lf 120960038027460) (lf 120960038027460)) (node (lf 1126029114627145898) (lf 134702523826218) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 3288473609) (lf 864791188308672523) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 136352864600136) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 8486511197877514797142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 5682263782215928414216) (lf 2007269) (lf 2007269))) (node (node (lf 1220745) (lf 7896161312436369653788) (lf 1220745) (lf 1220745)) (node (lf 96111964126363120197550110) (lf 1144014369366425654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 1130507969201946632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 15101075615) (lf 1035944469373550632) (lf 15101075615) (lf 15101075615)) (node (lf 125908377182341) (lf 1035951066443415610) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 138001058545686) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3539321) (lf 828759099868315690) (lf 106507)) (node (lf 3288703013) (lf 12214288438) (lf 3288703013) (lf 3288703013)) (node (lf 1958095) (lf 9150593976835685220424) (lf 1958095) (lf 1958095)) (node (lf 140203907735787) (lf 1103489672657010736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 100067571941522) (lf 126458065109076) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577650839) (lf 8855446081551400173658) (lf 16577650839) (lf 16577650839)) (node (lf 16712130743) (lf 6272586614173472079880) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 1116987273641295912) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019320927797406) (lf 9150503894947532996662) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701903) (lf 1103472078054785036) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 1144046255204073512) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129730) (lf 8265042170506912530496) (lf 126458200129730) (lf 126458200129730)) (node (lf 1099004218327990436) (lf 1130500273828397082) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 7453340372176197894166) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 7453367395972985421850) (lf 1138821)) (node (lf 1026915284114751620) (lf 9371765739143089799212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 8412679173491640680512) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504023753) (lf 138001058660388) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552835717) (lf 11543085067) (lf 7453340386469849055280) (lf 112711552835717)) (node (lf 7449468971) (lf 15033172026) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 9371927886321861476428) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 1103492972131467326) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 9150666047623862812768) (lf 15101272279) (lf 15101272279)) (node (lf 16779215068) (lf 8191120055436793167880) (lf 16779215068) (lf 16779215068))) (node (node (lf 14832345243) (lf 109955995090984) (lf 14832345243) (lf 14832345243)) (node (lf 1859779) (lf 1008911876090232890) (lf 1859779) (lf 1859779)) (node (lf 122610245099679) (lf 1103466581033435156) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 1035927981531652258) (lf 8412634126500250615852) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478226456714) (lf 9371999937318829768768) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076604459) (lf 1103486373450989606) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 14362001419) (lf 1071967774337515594) (lf 1695889)) (node (lf 26941189365801) (lf 131954281152576) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257522516036) (lf 9371972926716181774420) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 131951865233436) (lf 118209782145171) (lf 118209782145171)) (node (lf 483357) (lf 136355548954736) (lf 483357) (lf 483357)) (node (lf 1558297154224209946) (lf 1130485978969063432) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3219847) (lf 8191237149027105013768) (lf 3219847) (lf 3219847))) (node (node (lf 1826975) (lf 954875276826345512) (lf 1826975) (lf 1826975)) (node (lf 117111747289283) (lf 963886874261880890) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305049) (lf 1130534358286712852) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 7969903248337021779988) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3359091) (lf 909828290939273254) (lf 73735)) (node (lf 129204227498147) (lf 9371954890327439704108) (lf 129204227498147) (lf 129204227498147)) (node (lf 120960037978252) (lf 8265105225299742343240) (lf 120960037978252) (lf 120960037978252)) (node (lf 69826572574827) (lf 1130511270018580522) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187981) (lf 1080963975456096310) (lf 1187981) (lf 1187981)) (node (lf 132504104607889) (lf 119860458373196) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 9371954913417183887446) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 7453151213295266594824) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563844233) (lf 8486484144393913319452) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372719) (lf 8265006136212335362102) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 1130514566271811592) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 7453160222693544607756) (lf 3227913) (lf 3227913))) (node (node (lf 12953297041) (lf 1008923970718318632) (lf 12953297041) (lf 12953297041)) (node (lf 8412670170696942895236) (lf 1053968763756265530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1103492969447112726) (lf 15504007331) (lf 15504007331)) (node (lf 3457347) (lf 7969741119849947774998) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1155211) (lf 3359103) (lf 909828291207708714) (lf 1155211)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583948873) (lf 9150639012831959007304) (lf 7583948873) (lf 7583948873)) (node (lf 140203907735759) (lf 1103500667773452336) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 1008922871206674443) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 119861129461846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603593) (lf 9371972930014716657754) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 6493992579054663139336) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 12885426216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 8043744286519220420662) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 1130496974353940492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 7969759128750899150860) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 109962706092076) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 7822338327135587500096) (lf 5973286981) (lf 5973286981)) (node (lf 13208400242012121219110) (lf 1130507970409906202) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 7969903249436533407766) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3342687) (lf 8191327230915257237530) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1053936877918699564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 8265123235300205346880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712081637) (lf 1130514568150859812) (lf 16712081637) (lf 16712081637))) (node (node (lf 7527046280383705464964) (lf 12214255627) (lf 8191264192615101841456) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 16107044922) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 1130525565012131902) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 139653010145376) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 9150666049822886068324) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640382) (lf 7453277314084833198088) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14832345229) (lf 126450682773544) (lf 14832345229) (lf 14832345229)) (node (lf 46734412128323) (lf 1144019866924613690) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699579551) (lf 1130494775867523092) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 7453178241490100633620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 972878685588357156) (lf 4630814725)) (node (lf 26940786647049) (lf 8265096202707324796972) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996997) (lf 7896125307828606435400) (lf 5167996997) (lf 5167996997)) (node (lf 1630363545428901930) (lf 1130514568285077542) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433759) (lf 15436177510) (lf 7969876249829001691198) (lf 1433759)) (node (lf 62126769446953) (lf 116561655005256) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 9372062998708729348180) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419))) (node (node (lf 10134659209) (lf 8486322014807327686684) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 963870381587251254) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 1103473177297993736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 8781559980984648679432) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 1026932871938015272) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1008923970718318650) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 6125012669280108625942) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061023700435124228) (lf 3539315) (lf 7453340380972290916390) (lf 9740061023700435124228)) (node (lf 1053936882281627786) (lf 9150620983040286703660) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 909391) (lf 9150548940839411433544) (lf 909391) (lf 909391)) (node (lf 69826438324327) (lf 1130522265135022122) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1450129) (lf 119856096297018) (lf 1450129) (lf 1450129)) (node (lf 1080969475564880016) (lf 128656551526476) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564384979) (lf 9371981935014948159574) (lf 14564384979) (lf 14564384979)) (node (lf 8523800663) (lf 6272568599774962565128) (lf 8523800663) (lf 8523800663))) (node (node (lf 1777849) (lf 864785690750451752) (lf 1777849) (lf 1777849)) (node (lf 140200686117023) (lf 9150449851752004452406) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))) (node (node (lf 1843393) (lf 1117012562409111592) (lf 1843393) (lf 1843393)) (node (lf 14430101705) (lf 1117021358502264890) (lf 14430101705) (lf 14430101705)) (node (lf 1876069) (lf 1103503964563554326) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7969759134248457289750) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155085) (lf 3473791) (lf 8191210146121038413866) (lf 1155085)) (node (lf 792728653582860428) (lf 125356540198966) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510190609) (lf 8855392030659290234956) (lf 6510190609) (lf 6510190609)) (node (lf 131407411994799) (lf 134702926594110) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 1117010364661170262) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 128657222615126) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 8855491117547673960538) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307161176) (lf 7969732104954111623176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 711654513434574986) (lf 14362001448) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272048) (lf 9371909859828724056118) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424664121374) (lf 138001058463756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 7969786150348663422988) (lf 3162391) (lf 3162391))) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 8633995066380284166208) (lf 14564270277) (lf 14564270277)) (node (lf 15504007335) (lf 1130514567479771162) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 828753601236353050) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 7969786158045244817434) (lf 155655)) (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 8265096213702441074752) (lf 14564270277) (lf 14564270277)) (node (lf 16040911075) (lf 1103473179177041956) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 8781559999676346351658) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 12396716473472877428752) (lf 8412679180088710447180) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 9372026984762366017742) (lf 134704671424600) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1243039678052057092) (lf 1117019160754192486) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642742935) (lf 125358956118106) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565960) (lf 9372063002007264231514) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16711884985) (lf 7969741112153366380552) (lf 16711884985) (lf 16711884985))) (node (node (lf 1286173) (lf 15704342568) (lf 1286173) (lf 1286173)) (node (lf 11880144581317376901187) (lf 9371954895824997842998) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 123710025162959) (lf 1103500665357533196) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 972878683977744396) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3391845) (lf 828755800930730020) (lf 1597603)) (node (lf 100617059360931) (lf 7822320301741961707564) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410282221763) (lf 8412724209487914467392) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549855972) (lf 1130534359360454692) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 253963) (lf 12885426187) (lf 999903583229689918) (lf 253963)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 9372062994310682837068) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1103500669115629636) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 116558702215196) (lf 10671546515) (lf 10671546515)) (node (lf 3959775259) (lf 139653278580836) (lf 3959775259) (lf 3959775259)) (node (lf 16711885001) (lf 9372063010803357253738) (lf 16711885001) (lf 16711885001)) (node (lf 1148555360443678910) (lf 999900281473581064) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375596059) (lf 981890277923356712) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1080973869248479290) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918370892693662) (lf 138001058529300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 828755801064947750) (lf 10000375941)) (node (lf 58827831894059) (lf 8634058105779951190060) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 9371864833728054919240) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764498763978) (lf 1130534359494672422) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1140957193) (lf 17046683659) (lf 7969903274725300846660) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 126457259802696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 12416376969) (lf 1080949679992553500) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705591) (lf 1053942375476838454) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 134702523547656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 15100797085) (lf 963886874261880872) (lf 15100797085) (lf 15100797085)) (node (lf 125908377247941) (lf 1080983764853276730) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 1103478675795738646) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 8191048005539336503318) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490004101) (lf 3449251) (lf 8191264187117543702566) (lf 13490004101)) (node (lf 26941055131661) (lf 9150666019036560490540) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9371927884122838220872) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332299202606) (lf 138001058758704) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3422773267) (lf 954868683447631936) (lf 3422773267) (lf 3422773267)) (node (lf 3691405331) (lf 119860995244116) (lf 3691405331) (lf 3691405331)) (node (lf 14430134423) (lf 8412724223781565628506) (lf 14430134423) (lf 14430134423)) (node (lf 17114800375) (lf 8191029983444245594120) (lf 17114800375) (lf 17114800375))) (node (node (lf 50029725442067) (lf 1008900880973791272) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287656606) (lf 9150485880549023481910) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690034775) (lf 1130485979237498892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 7010501415318493364236) (lf 3326221) (lf 3326221))) (node (node (lf 2885984291) (lf 1080992560946429992) (lf 2885984291) (lf 2885984291)) (node (lf 15503909071) (lf 7822320312737077985344) (lf 15503909071) (lf 15503909071)) (node (lf 15369789605) (lf 1130493676758532122) (lf 15369789605) (lf 15369789605)) (node (lf 3391821) (lf 7969786155846221561878) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 999900282681540634) (lf 548883)) (node (lf 125355869642914) (lf 8486322023603420708908) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 9150539929242110165056) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 1103478676735262756) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 1138728) (lf 972878686393663536) (lf 112711552868493)) (node (lf 7449485359) (lf 14227767354) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 8265123241897275113548) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 134706147819630) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537312389) (lf 774704900767809564) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 136354072559706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043093) (lf 9371981940512506298464) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056411) (lf 7231889363602151653384) (lf 2056411) (lf 2056411))) (node (node (lf 1946329101) (lf 100059450884136) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 9372062982216054931510) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 1130534357749841932) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 6124994653782087483412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 7969759141945038684196) (lf 1409359877)) (node (lf 126455515504802) (lf 7822338316140471222316) (lf 126455515504802) (lf 126455515504802)) (node (lf 129207314768067) (lf 9371972915721065496640) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355549839560) (lf 1130500274633703462) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1187979) (lf 13690830859) (lf 1071964475802632260) (lf 1187979)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369477) (lf 9371954912317672259668) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007267) (lf 1103500669518282826) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 125354795368476) (lf 14429708439) (lf 14429708439)) (node (lf 11584834533905444192282) (lf 139653412798566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909840411) (lf 1103463281693196296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 7969849198544423469064) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 963880277192015912) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 1053954470104891450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818520) (lf 1130514567077117972) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326251) (lf 909828289731313684) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7969786164642314584102) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 8486511174787770613804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713499443340) (lf 9150539933640156676168) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224444022773874507946) (lf 138001058709546) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 139273) (lf 954863185889493046) (lf 139273) (lf 139273)) (node (lf 106114751766673) (lf 139651399532616) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 8634085150467459645526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 6272559592575707807752) (lf 2007253) (lf 2007253))) (node (node (lf 1515669) (lf 8043735265026314502172) (lf 1515669) (lf 1515669)) (node (lf 96114251527134608856825886) (lf 7527136373262611120182) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305051) (lf 1103489669972656136) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 6124994649384040972300) (lf 3383707) (lf 3383707))) (node (node (lf 1286289) (lf 1080980466318344232) (lf 1286289) (lf 1286289)) (node (lf 8412670172896167502018) (lf 1053965465221333050) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1103486372377247766) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 7453223278585886048278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 221195) (lf 3187075) (lf 7453277332776530870314) (lf 221195)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 9371954905720602493000) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090831) (lf 1130511270421233712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1117004867103031372) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9150593986731289870426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 6493947543058389352456) (lf 17114783975) (lf 17114783975))) (node (node (lf 85231410240267290920763402) (lf 1144008871808172072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 9371864823832450269238) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 1130493675819008012) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 7969741114352389636108) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 126458200178888) (lf 8855337980866691924032) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892455) (lf 134702523695130) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 7969849206241004863510) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 7969903251635556663322) (lf 1204357)) (node (lf 125355869642884) (lf 918828887084318764) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 8634040102376557953088) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081639) (lf 1130507971080994852) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552966797) (lf 11543863340) (lf 7453367408067613327408) (lf 112711552966797)) (node (lf 4228243495) (lf 15301640250) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 9150593979034708475980) (lf 6107586627) (lf 6107586627)) (node (lf 202317723713584) (lf 1130514569895690302) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 128657893703776) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 9372026976508780085344) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 828759097586614280) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 112155286781992) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1053947873035026490) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612367) (lf 1130488178797658132) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 7969669061156398088212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 26940786663461) (lf 8633995055385167888428) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058123378647646346) (lf 9372026958916594040896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 58830516477995) (lf 1130507971215212582) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 14630469643) (lf 999917876880851032) (lf 1302667)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 9371981933915436531796) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651))) (node (node (lf 118209782210711) (lf 136349911810076) (lf 118209782210711) (lf 118209782210711)) (node (lf 532525) (lf 139654083887216) (lf 532525) (lf 532525)) (node (lf 1558295504352788506) (lf 1130488177992351752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 8781532959386884407304) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 963882476215304232) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1008922871206674490) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095064) (lf 1103466581167652886) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309873) (lf 8781559987581718446100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3391859) (lf 972878685722574886) (lf 188423)) (node (lf 783720904639398026) (lf 8855464070661142249516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 8412679177889687191624) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1103492970789290026) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 123158993305676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856315822162) (lf 8486529212276024311894) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8121147479) (lf 7969660047360073564168) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139157) (lf 8486511165991677591580) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372703) (lf 8486367065097252634678) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1103500665089097736) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 15101075613) (lf 1117010363385823272) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172895966150788) (lf 1080990361923141690) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 1130514567211335702) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 6494019608349008805910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1269899) (lf 3383707) (lf 972878685991010346) (lf 1269899)) (node (lf 97318390292621) (lf 117659958689846) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510190665) (lf 9371999941716876279880) (lf 6510190665) (lf 6510190665)) (node (lf 140203907735727) (lf 1130525564072607792) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013756563) (lf 1008922874092453972) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 123159664394326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 8855473103149164445786) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 828752500516749320) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 13422362664) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575609) (lf 8265105215404137693238) (lf 12953575609) (lf 12953575609)) (node (lf 69825364451359) (lf 1103478675124649996) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195157) (lf 828759097855049740) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 8265060184905422045248) (lf 4899512329) (lf 4899512329)) (node (lf 1612353544697692198) (lf 1103489671180615706) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3424597) (lf 8191327228716233981974) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 828753601907441700) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1116987273641410604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175112393) (lf 1103500666968145956) (lf 16175112393) (lf 16175112393))) (node (node (lf 7527046286980976582794) (lf 12214951990) (lf 8781560002974881234992) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 16643981370) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 9371981929517390020684) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 1103512763341062206) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 10469457948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 126459138850916) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 9150639029324633423974) (lf 14564368585) (lf 14564368585)) (node (lf 1720444884563509310) (lf 7969786148149640167432) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990878240020267148) (lf 128649974464552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505150531) (lf 918844280247222330) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371954918371161194702) (lf 1103475377126588436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3424553) (lf 7969687075554907602964) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 7453340379872779288612) (lf 9463472261)) (node (lf 1333091880732508196) (lf 9150539918246993887276) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5167996941) (lf 8043699260418551283784) (lf 5167996941) (lf 5167996941)) (node (lf 1630361895557480490) (lf 1103500667102363686) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695903) (lf 16107266160) (lf 8191264200311683235902) (lf 1695903)) (node (lf 62125695639569) (lf 117661166649416) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 8265123247394833252438) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 5534653800828964536328) (lf 2056403) (lf 2056403))) (node (node (lf 12416376981) (lf 9371765730346996776988) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 981884780365168694) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 1130494775062216712) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 8191327221019652587528) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 1053954470104891432) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 1053959967663112250) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778806339) (lf 1103473178237517846) (lf 6778806339) (lf 6778806339)) (node (lf 3473719) (lf 6272586621870053474326) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 8191210143922015158310) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 9371981911925203976236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6375989323) (lf 9371909869724328706120) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 1130525563669954602) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 128652189450298) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 131955086458956) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967054551) (lf 9150639020528540401750) (lf 14967054551) (lf 14967054551)) (node (lf 8523800631) (lf 6493929528659879837704) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139145) (lf 918828887084204072) (lf 14564139145) (lf 14564139145)) (node (lf 140200551833775) (lf 9371810780636921724982) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832803997) (lf 1103512759717183496) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 7453178237092054122508) (lf 3195149) (lf 3195149))) (node (node (lf 15101075601) (lf 1144034160575987752) (lf 15101075601) (lf 15101075601)) (node (lf 15503843529) (lf 1144042956669141050) (lf 15503843529) (lf 15503843529)) (node (lf 195719848542276) (lf 1130525562327777302) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162443) (lf 8191120063133374562326) (lf 3162443) (lf 3162443)))) (node (node (node (lf 24740152582149) (lf 3506559) (lf 7453367404769078444074) (lf 24740152582149)) (node (lf 96768634470564) (lf 126456051843126) (lf 96768634470564) (lf 96768634470564)) (node (lf 7584096329) (lf 9150539935839179931724) (lf 7584096329) (lf 7584096329)) (node (lf 140203773485263) (lf 138001461477438) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190509587) (lf 1053962168901124186) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 9150639022727563657306) (lf 53332287332425) (lf 53332287332425)) (node (lf 25233924214) (lf 6494001586253917896712) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043492070650799079562) (lf 14630469672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 105785658223678075989245982) (lf 1130507969470382092) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211543) (lf 8781442889593360089100) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646789) (lf 8855355995265201438784) (lf 1646789) (lf 1646789)) (node (lf 1958119) (lf 1103500666297057306) (lf 1958119) (lf 1958119)) (node (lf 3408215) (lf 7453232287984164061210) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p39210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21bc3ca51b7842e46d68d491b0a36721c43c551b18e1a0a041428079054e46b28d7c285235b07bc12f51ab90e21daa8d4c1b30e160a848d3c37906d1085e10b8e90a34b1c3c8d1c0770301085e10b919ca34302c416b519f8e621d4402e519d8e1606cc8cdc37706d1465e0dc917e842f1c2c8c3910f1cc6085c1508e7b04c6389c1338d8f0556391c0f48287017a0bbc17f8de300920834011917f1c0a068c07291972336054c6b0519b80b208ec08e821d23331e0c422879aa32f381407281a300b236d40ac8d61005e08ec0669195823a01748c8c77d231b21bc3a8432590e21dda10bd1911d220dd473d81b3042e0c94385820f1c4e08dc723918d05fa0db28c8c1b30e160da48c6c217064a0aac1508e471cf608dc1078e26a3170ddc748518590ee2152887c70d145701e48c5472181be0394515424980f6443a123c7410f39085e387870d12ca085c0e081b91d7a38142978366842f085c386896b12b622348c68e63048e09241928a010b7a2224445870f12ca1c2c4b791850d821ad419e919106ca0da417782ab0542391c1888e7b043a1e6439c876d0e4202b4066919382b23582390c40b082a1c8431c8879107b21cc41e51919d220dbc386896b12b622348c68e63048e2224445918506ea293473d518f8f3a02b43a0877094c71c3c531518d8e1a462e153825aa30b461470281a31bc6085e8c48e90841f083c00c8216a3131c2c17f918786ee0d928c2c1a1014e028c3878077030206140c881870326037c6da8d8f006a02148c1c76114d71ce43bc810294cf07a410e4a6381e6061252ec2c114ab02b43d88a5390de1da2526c70f0e1a034416087b10e621da4056845906cd226e023809888171c3c386845f06cf44ac75b432586ce102c50f870b067a294c15582a11c8e39ec192896d21be25ba192c23b1ac23a44526806902be226c1924a5388161c2c522c1b306d9287e3858851816202cc1b6474f83da08b21b3c3670817102c50f87071d211d260f6822e8e8f1d24428440b88161c2c535870d14c60cf43a7861114ba170c36d85f3106a1d1c43d871c8e9f25b4533874f1cf6289615080dd05b51d3e15e8a25062e3a42205ca1f09e21c2c19e8a4b08161d3c36a86d714be2914308870b14d228b428a847f14a9293635e86ad008601142f6474f867a287c2788a4b0e161c3453286fd10c21d3c4188a5314d218445268a5e94a7287c27886fd10ca1d1c42788610e9e0cf4525870b0d2e294c52f896f02b6358411d86051c8d294e418870b0e1a2994526c5c30be5102e385870d14ca13c4205861f0c2a35845348a5f12de1b542e186fd10c221943a787471062213c2fa823b0d2d292e369915d0e39287e526870d1496287c5314a4b8d6a1ab418d8708947f006c013820c943f29343858a6b143e299c3088a5d0db6170c51f887b0e8e20d42f94a3f8e1629ac19e871c943f293419e8325143d28ae8bf8e04943f28ac75d870f0e1a0fd41fd847908fe3ab46b08a3914a644ac02291090e8b034c03443258e1e1c3438591810c42185451f8a6314d6292c50f8a5d09221b6c2e1871d10f21d1441e88570c760c9435451818e221afc35683c1099145fe387917d80ee0612526c33d11371c3438590df14ca226c516861514be170c36a86ff148321843a788310be5226e385870f149a288444d8ebb0e221afc35684fd0a06291452084cb229a042c0c1891b02d2381286fc6d321bd45ee35f86b507d60fb48bcc46b09dd45de17e8e90a2eb1b4c37f43678e160d9418e8e9086cb0d9c05e8364a2e721d43a788610dfd45c6386870b055e1a448b7c0bf06d145b637c831702620ba4187516b8d9e0eec2ae84c88e9b1d343e051698d9e143c384516783ee07e4364474b8e9621aa8b2d15122bb457443a516382620c428b0c6d50df9457e369871ea2bb1d3c4308700a2b71b8426b51598da61c028abc2bd0d2d455688b8028a2a716bc247881f0fee12da8a8c6df0e3d453e43b87b8a29b1b3c24d85110abe0444265514b892212da8a4c5530e29216642c86a88fef219c3fb51478e161b9c3935145809a0842405c8771015450e405887710c1450606e82d6a27f135c3f987fd90ee1ff289ec2d5059a030a89dc2a704ad44e61528258a26f15741e3844ca26b154c215844ca2672194433881ea26313d4897c48f096944b600b802507a143ce1c890f2a25701ec2328391087144a616191278f2a449643787b0a2471c2c38a5121908a1e0a88fc465223b0fac88dc5fb0c061b2288cc0bb0051445e0f881f30d91445637a846507d5444e23283e8a22301ec3868d5d221f119c21c510d8dce1bac2cf510b88de030a884c55908a1441e35b86c309dd44160da85a0a2071164243481390de204a880c55908a943fe36586e70e1143f605e81e0a1f71c2c3868bdea1f3036c03450f7881201a287ac0dd06f60b72879c07b08ca10c2878c6b509de168a877cd550a5e35722d1c70d177d167e2d180bf0b3d43b62b08714a1d70aa412d50e983ea095a873c6ff0bc24396431882790e6209a871c5590e2943862098536a1bf1bfc38e90dd90c2436e43b8874a1b31b64380494792960cc419c89469297252c19a8b98a1af127c2508028846b07d41528234a1ab159c869c4950a61434686884fb09fa2fb2868cbe90a0a304a867c21b047d433623c847f192d) (ReplayFast.packedGroup 6 0x6cc35a86c10e160abc1b6866123360c444d191d323120da41b7870f0e1a25bc4ad8965111a22248ce86910d1a030c2f78693018a07540ef91ed121e16942ba81691c05467622b846f239a15de0b685771c05466e157870b03660db4330910f0e1a0c1c30086890d2208bc349845708de008c8cb91d323aa1c2c1b6830706d20dbc6e680571c9e0a2406887b6a3130a241458e2aa25311bc2d24d6f88be488a523c23d1c1125a606991f28cc30acc330896923c925ae30086908cc319844b4c2af2339222e385919a8cc3056433047358e1a2812330c661014e06841458059221e1c3c385870d0e6a291c4b58a1d14ca08ec912816d0aee350469b81e922fe09340118017004a037c07687a904224444698885f0bd6355439b8d51070200ec00947358cc2029c0518217221e46248ce80b90182222c8e48d4104761cd2445c28b04320164387870b0e1a18d4445823b12d225bc2f78655225644a2445c1a10e1e1c3469a8d55034610e469b802522fd198610b828b00b2443c8c48d6f245e222c11d8159029e34d46a08d3100e207a4070811d0f0621140688660a423047407280e11b2d198602c876f0f3602b43308224911735bc10b828b00b21c3c386896b1116195432f912b14aa0564908522f8e160bbc8c3521d849a47a605691ab0f4d462e43787a49adf1c2c505499da43a35bc6ba47398e1e1c348958e588e63016414780ad0eda1ce43cc87690e621ec4386870b03d247a4533918b0bde0bbc4ce836513d60dbc32b82c6a45b01e4153870d04b6097c13081e3231548ae42f8798a45304746e25227819a03246965211819a484431a8d54a44b08dc11d8d3aa43b09bc1338e0ca42b217c3aa520d80b208ec90651e5a31222648f2921d042e1c3c3868dc1242a06840d18de9233a01dc8bf91c101820a9c01291b11ae61a6c715843904ce1a5471e863514c14796386806b00de01c46f48e2b0372479290ac8991b82485402b821708ba0a3c38580ad0eda1ce43c0837706ca0bbc08e5223a25638f2910c1d30b49487e02b80ad23ae049290ec0cd2437056469f521581be039490a521981a202b290bc38b08a948568cb8de8a42702fc1b65211a21e0334907c1591a811cd688781b922fe03b46d091a5030e0164147870d0e160ddc8e083651aea0bbc01a80850eba1d7c39887350f2a1ecc11182c30ca6195c5324d6f84c635ba906c02f00b9482e38586c10d6a06cc8ce831106d94826438875e94ab2954161520785de299a902c7690f4a02b40b68250a407479c6c551858d5246144125201809202628ffc07100b207a48f491fd849a47ee3cb91f990e21e9a8e7d1cf0f3147de02c91e8a3cf11ac8f351299c7a35548f480cd225147d63b4886f0eb947ce03a803f01311d0e05687430ee547c63b680aca3db06f44d1870b06d20db41b782ef058e1ec439887690f2a02b411191eca3df1e548f451ed82da37a28f5c1e304bd47a60f4821ea3cf1c3c38591bea3cb45fc15391db8046097a8ecc2a704bd46de38582ef236e0d928dfc4eb0b5146de1bb8e6694c744ac73949a380ee298a004c07104ce03240044899934646c488791b71132393a6bed12b1bf922668df8217134646dc8d882ab0e1606cc1b4836d060e22646be4a5180ba000408e47b78f6e02b244ccdcd23ca068c44c4a4988ba476a44cc0570192099c1b7829500e2226452480c308ae4762524c70f0e1602d40ef869b0b4a1a547468a69149215a452848998e1a01ec44c86351d0947966f891e383a246928f0c08505821d7c43887b2a37f399c8dbc2ab2339268e15589a303da46fc0d991b6a3bf475c05647218e4202b28eec85f0f01475e3c091cf90be1db2390c7210edd46de15580d5134601d48db82170e160da41b680c306de0c1c8e091cf04c2474c8eb8e671b9a015c22b91db851e03448ecc0ad0d2a1ede3b882c50e831d043db51d79b9a068c6f851d5a3aa380c0d58db8a3ab068c0d38dde80130a3c387870d058229743d8800900ae1cc46e287a52256093431a8dd6a3a701bc0388deaa39f07b48e3c0490419268e1558075236e085c38581b306d20db41b782fd060e035406191c11346471c7278dcd1cce37c414a81a3239d474632e8a02a39f01bc22b8057239b034452e51cb9bda068c6e451c99bd6068c6e251c79cce471c70a489b80ea066c44d51c784c6393a8ddc86f0ef9268e38582ab06da0bf48dd803f1345294e0568a530ea146fe17e822ca37b21143c751bb855601d48db827f0e160da406a81d10131268e70a8e67047a35224cec70b048a268c32e899c92d31c34385896b12de19744b451b78e1a07d412f518d8e160dd417e83648e7b0bbc1b791ba842f085c8d48e7a8e431cf43c1811c842f1c8410b82b304fe0a9c8ce8e90a3170a2c02c870b015a29743b6836f0e720d943cc82ef04391c860d98720a2ef46343ca4721a36e085c13d8e7b237a35848c58721047645dc7234721a36e4704702918b05de46f46b08055042e09ec73d82791cc60a248df87310efa1e545338e47060e378c39091c5834604728dfd18b236e085c13d8e7b237a3584066805504f2398c14482610e161b0435a87510f6201748df82c1005e0dbc6da8369029e470e1558310a383064c8d2518b8e16462c1b251bf80aa04ec02e802f1b6946f60ac8e90a3770b04893821ca373)) (q (ReplayFast.packedGroup 6 0x390c05e8119241638dc38c829b1ade06bc6f4806f034202fc05b80550e1e1c2c386825f04b6009c0f782610872382471e852f184a38cc1bd8e2f019a4622946c055047200c402e528b86560d323dad2150f694a265298064a45f02f405b870d03c607a4917528787120fa2713ce632462389a5dcc1af017a08ec11c8bb91bd94a1614982891cd54a0e1988bcaa50302fc05e870b0e1a11844b58ebca31308f452e4d9d805a00bc6b991891b3935be387870d1add49fe14d8e62a4fb033c056527b817e02f493cc70b0e1a25aa8cac05514a2206c3ce821d001a000c8ca4a5180aa1d643c28a508817118c20551cfa39e088a93bc70f0e162e0c1a08b3ea4eb02b41a8876f24e721143e45217a462394405f80b1017a02dc388870f0e1a0b745d286991d4218d474b8435242e10e2938d25b1acd49be387870d08be44ac6eb526d9cd60bcc6e451cd8e160a848e6526b81ca068c038832b05e605bc6199269a3ba1e32933d125172d46ae00980ad23561cca932c81b0f59498e34c86889c231c347088e4b235b01e48d647cb8e161c340f487cb069a0d44195871924b238123e5c70b0e1a1f1c3e5885f10361e643b88225015a17bc231840b05461a42930d2611c0948c60f79230a4c30cac73147db90be1f6a92fc1ef0501497634c82dca4b701d4386827704b5496615192578d321a3292ac7cb24a7206c3c85251a3ea02b2927c04904f249360f7820ca4971dac05652499c960cac735524780f22c82922c0d705ad48c6386807904ea09728dac055018e021402f917fa42a1d82619c0e502392f76195824a944712542b385328f9f1c2c0dc87a385420da239ac49109690866038824a830348c43568735248a2c5c0c08a23249608623cfc70d047f0cc454d4219934601dc36086b50e1a06bc8e091b5061e0c5410c8b2105020acc06e837b053e0b741178617047e1e8c3cf87d310ce21b43e7917518662f741a083729447060458b8077035e45fc8e080232485060658b89a30e6a49248e4807724621ab438786c10d6a06bc0c091c11c2a07440e7924d062a385c511899d248e3842926d1a905fa384411d8e08a4932c5c3569249041a492e4d186c10d6a008c0f691970629492603b870f002e06bc0c25247853e0b5a559cab315351cd6386873506662a6a39acb1700ee08040d791c122fe008c39a92438e1a0a141419211853a097a559c33115654796619833117b92c863868b20986b0cc461a47c390e61f0a899c8450f552c5e58b8d97029e37c287dc7f10f9a1d9a878c7ad177f206c3b24bb99bce2e9606b827b05ad2c5e35682ef246203f46f8814302b205746dc8d371c02015c0178b171bea06a4908877d10de1d441fd80cf00bd2c5e17e91a9162d2cc603a80d704f64802594d1a91bd91d0e3a187f0964307d4152825e962f37a411d8dec95030a7c11647a190a61e8243ac6b50d7e050c0ae84ee8d5b1c3454088750d5a1c2c386834716652b263e0853290eb1c3454d474b8e961fea3a7c29f0e9d1ee689985ae8d5b1ee458b923b1bea1c3c38688df1cfe04645948dab1592060438886ad0d7e21d474d84cb177212cc7498b2103a62f3a590c70d09fe0ffc5d248758e1e1c3473f8119178a43ec3858875179e15a474e859f0a322c8418f48758a4a21d418f4ac982321c3c3868bc521f61afc0dd8ac91d392ca6387870d178a43ec35f80ed22fe06ec74e857302ae43c2590c11910ea39fa58bd2310e160d9459081b906da0aac1508b29162e38cc73382371c292ca638587b906ca2c844d188758e1e1c345e290fb0d7e0c7443a8bdc96430ddc6f84875a2ea218443b887522be1594564c5730ad22efc8788515179d1ee63868a8106621c3455987b9159239fc58bcdf115bb06cc8d491972382008c00b91b104192b261bb8df500ee1c3c0d781d1030122068f28e2e901b181411947b986621c343dc8ab28f8321cc40647b9a48a49243868b310f721c3c3868b0b0dbe1f043e98881248e1c7a3dcc2e30f7221dc412870f0e1a2c2c36f923105f20bdc08c821b1652184c30d8b2115922c5c8a8887910e61f0c406832f06660cd41218533140a24cc14186a3012e177c1d28adc962f1c3c3868b0b0d6a1afc58b47b98e1e1c3458586df0d6a1afc3dc887505f21c7c08c8b178aca15cc2b48afd24862c5a924c6df0e1e1c3458586ff10c221dc43a915f248f0cd42b4893303ae2c5a922c70d0e162cca921c51309dd49068ee87a8a47f16bc899870090cb219c432523d8ee202b291dcdf51346374291ccdcd246f268c6f847f590e61fd2918c70d130d48be12f8e50a24b0dbc3869231245e43ea3d2c7a5224a0b0291ac69517b5288e385870d143a29941a08a22a3fb07a48fe8a66a3d701643868a67043a47ac6f5523386ea37c2918c70b0e1a48c419f8347186948c6385870d17160d045ac522f86862d1a8f6c6dd0ad61c7a8e4c0770e1a47228e6c1b906d9472612e825b004602f48bf519d83c609724d1c1b71345462603b870f2311466e03b870f005a00bc6bf8dab231303b40cb81829137035444d50ef90ee21d48af47778eee21c43a946618cc22562444cdeb0c6a37f2330c2b3111222643308e33046e08ec70a8d4901b2010c4b2c40500d1222633086c10d6a1c2c15781b306da466c18888891c6608ec0a08d48921f43bc69b4889a21e) (q (ReplayFast.packedGroup 6 0xa54750527d84660b5c177836f069949ee0049247035e49de0c092759112381220fc635083d49c6149927ea4df0bbc116521789a647ae072811ea31b4634746519fa42a1fb28c7c63504a2093c006833b02dd4626149832b001e00440ba841704a138363b480ac9c1349ec0044bbfa50a0a3472840098362002222fc70f0e1a117c6be4b9da33e1da25afd2931bd92d565aa8299053638da5aace47052e3a82526d12b1d69263e3a8929491b30c8c5e541c78c6a2f12004c1b5001206bc0d080bd016e01543868db91b82377c03781c724de23646e2825f004e07bc6de8239131e378c14c8a4d1276033406392711b91293605f86b50d7e17bc4dcc3f107d6264620184ee931f00240d78db9036a377c05b80bf0e1a02f446c8dc504be37040f78dbd047249bc0e3806f0342015438586910bde033c49d82972416374249dd18f043d236600481b51bbe49bc6e081c7035e36e403781a1017e02f402a870b0e1a0a4446c8de30d2217bc49d821f0f3a206c3b8927c927708ec9498dc891b300240da8ddf035e36e4387870d2522375c29788cd8c6a0c9c5e247cb8e161c3492b41c7817a02dc38681e303d2097c6e240098d821ad408c8b9d11b2002419e82f3062a071c3e588cd131e031c0da82f3127603941798297017e02f405b80550e161c344c8832b134e088c10e85ef03c60794348825f1c2238347318d750e322cc40e28b5e934f0684387879d0f32206c42f87850f8e04941a8856b0ae62d4c0e68b7e931f06841798297038e465249dce8d1cee0dec5a98bbf167123365ce88d900120bcc08c86c10d6a0cf418a81c70f960a5c02a80cd119a24ec0da8ebd00de0a5c4d38e5f0656263a4d3c1a1017e02f405b870f0e1a097c12d802704c210e452e84611d6924ee02a829705e6071c06688cd0f9601bc0d781a1017a02dc4c8893b0e32118c93a493b8e1a2934930826104b5233605f80bd0e161c34348868d0bde1a4c4dc82228f970a5c0d781a1017e02f405b870b0e1a24fc8f587950f3221bc42f87b10f8e0d4438c8e050d1a1a4c9498ded019a0b1a0e3c2f3052e06bc0d080bf00aa08ec11c81c7127e37c46f68de706f648c406788cd0f9637aa0e3c23904760bcc0da81c723123a341bd8e76838f02f43858991065638444c9837b16a62d7c0b485691276071c5aa49939c9e48c470a49918e1e382459f4009973a04640d780bd036a264c93b8df500de002411d82391cfe39ac1bd9216801306bc93b8df5173a046436086b5062a02f40da899311b2264473f8009134d4a4e05f870d0e1602f492b49a7835e269c6fa522f8c6a39424d3c70f0e1a44ac74b852f134d00260d78df500de48bc0d080b1017a02dc02a870d038a0dec93680cd05164a4c750846314ba098412d8e510012098c6bf92011c2d4a4e14580bf017a1c2c38686910d1a17bc349821f1373449c16348d9823206bc05e88d9036a26e49058df4937301bc46c836f173a046405e8993137208ec11c920b242f068405880bd00aa48bc7358e1705ae0b749188ba50d32485c1308e511afe3a8414880c708c648724dcc0bd023223644c98b9d017e02dc388870f0d821ad43869277062a2644949828b052249b4728825f24b6009c6bf843908a23a5c21f852f13714a4e91780e500de068405f80550e1e1c34067845b015a1da43b5876d10de21c442f87510e661e2c3f08799043e17bc8958e970a5e05c40c3929306fe001494ac3eb07e60182949c0b1016e01540098419005600b421d809b1afd4a46387928f8e1a44aa911c87310af215c3544991a45e068402a8991244608724c8c0bf017a02dc388870f0e1a0a2c1488e6b1ca2097c92d80271afe10e42288e97087e264293bc119017a482a911c79d10361e146194993a4163a7246cc36f173a04640d786c10d6a0cf4179831511b224fc0da918913252efe0378297017a02dc02a870d065605a472f825f04b6496c0f182611b160874063802d010a2efc3ce49938e16264c1a0898ea31301bc14b81a1016202f402a823b047239dc71182d705ba48c45d2869904c2397c6c58ebd03d20cac063845d23d2092a5dcc85f0f0230ca49fc1b51c05236689282f324ee0a5c1b781af017e02f4385870d127e236438c8e05170f17fc34848d9835e068405e80b700aa1c3c385870d11b246242b38571170e44ac0678dfd015a104c3b68b6f10be44243cc8bb923d5462638588d9035e068402a87110e1e1c348958dfd08be104c5b780cf015a487c3b6800d10be1e6410e8bb908a124fe93b870b1c120d040b481c3127d38263858b4d0ad2072c5a04b9d823206bc05e870f0d821ad43868de9241606d418a8e371c862e748c48d6f8e1e1c2c93b833f06862f2a5cec1b51c8635bc05e8119241638dc36086b5062a06bc6f4806f034202fc05b80550e1e1c2c3868b9d1c8e1a343498e091c56097c12d802704c210e471e852f16a60b4471780cd051a1eda5a9c70f0e162d4c6128347172538260da8e43017a04649058e37035e37a4387870d065638245c991898a5e488a704c0bd0232482c71b8293017e1c343858b9d1c8e1a3434981b51c8635bc0e28e091c5e0dec7194e09835e37a403781a1016202dc02a80cd0f6e098413382631ae648047044b9d836a390c05e8119241638dc0d78de90e161c648c48e2b065607245ce5189836a) (ReplayFast.packedGroup 6 0x4af43ca91e71bad4b0e385870d12d54ade387870b001211ac2d484d300aa47ac95b52bd8e1e1044385800908d616942d585a909a60b04149806f034a0154056876d10be1e043b588710f4e1da443787e906561c3490b81e904a2104c3ca92b70bfe1a1c3499102a56f479c6f14795834a01bc3ca52a580aa4a928c7c32b05260694037918e85834a4495b845d256e0a6c0d2841100de002402a870f0e1602b43b6885f0f020b0492391e708d645ec6e242c1a56e104495592c30822069414d806f00aa02b43b6885f0f020b0490bc00900aa1c3c38591e708d637048bdd2170b510b0603c829b00aa02b43b6885f0f021da443787b1067a0024387870b0e1a4b1c06085a909a6479c26f92c9047645ec12e826106e20b028bdc76d10be1e643b4886f0ea2015401381e303de087c10e85ef05e645ec6de83f325794b2602a926d02463722963c07900121c3412d825f03de0a14235927aa58b000c02e52c380f21044004829d258311ac95fc0dd01854aae14d806f034a0024387870b1c56479c23592ab1b894ade20892a11d6e116473180791642391c19e8b55034a01bc004870f0e16479c2358de3255716a407282f309a6487a713c76910de1d4473180791642391c9468e26a5431c2c386846f254225ae156896aa543002423781a5133e49648f38e231c56392c6e292818476496e1799194a4b30a3414b8e2ea31b1c3c385846f0b52134c0d2806f23ce388c71587951b89388e385870d05522e1a4cfc70b08de203638692588f2b0394179921e88231c3c386912b019e10422bbc29d24b51046955880d1d7a3ad423084111d3a1e5472f86350aee390c8c688988aef4aac4068ebd0f2a397c03781630e161c347118e77047627ac3988577133d388e004870b05424adc1b4479580120154385870d00f22c84153910f1c86097c1b6836904c20a640f181ef05de0dbc7118239043a1e5443787b105824a02208d2ab101a3af4230806f00aa069414d80ad0ed621c43c587a70822491c72f863506564a84128800d02dd1046955880d1d7a118403781a500aa0a6c056876b10e21e9c72184111cbe18d419581e904a110464068e4325563af4230806f034a015414d80ad082239dc11d8695053602b43b4886f0f620dc4163441180f21dac43887330ed221bc3ae880d00de0154386829d24b6096c12f8d8b04c2078c0168b9d010a10440b38012a57b00c403052b5816a0b72440c8811c654a661c580d708a93a8610b8ea0973b00b4044480d8e1a1c3c895880c869f0dc41a748e5862a050c186480da55614bc75b840b034e01bc02a80cf101a0a1c056876f108a1f244728e59173a3a5c15582a11c7a39cc70ec23b0e612e762978eb70e160cac38c8b9d053e38725cec52f257a3ada472ceb70e160a9c14e8e970d3639cc38c869506462f82406c52f019e4aac75b840b034e01bc00480550e1620344c78e59052a02b43b5876d0ede21c442f88450f4e1e043cc87c9173a239474b836d05de4ad2472ceb70e160cac38c88e50186037470ec69b1ce61a545f04b9d852a00243858e3d173a3a5c1b6836905de4afa5cece3d03d20a540d3806f06561c641258337069d263e02a870d00f22c8412f8e3d004e078c0f782991c3a02b411c80310ed224ec43785ef131d203629780cf25563adc20581a700de002402a870b173a396414a80ad0eda1dbc42f88450f321f24406929906da0da417792bf1c7a0bf474252bf80aa299c11d8e8506ea39ca406c52f1d6e0a540d3832b0e320d4c177880d257b0cac0d382950e320d4c2978e3d05e64a7c957c1431d092e7605d92ab0a5e3adc20581a700de01543868b2104be38f40f782991c3a02b411c803117394aae387870d22564aaa956d2150f514aae9568eb500de0154385870d019e116495580c1050e0a8c15682af055239dc7218e9d1cbe08ec0f481a5255d4aee343869304ca2952893c23b058e449c53352b98e161c345c352b786ea3a3295ac30718664a7a93cc0550e1a2c8412f8e4303de0a5c93c8e22a56303340638d78a55b4aac15682a3050e030429781a700de1c3c38692ad22564ac2704ce0901594ace43787e909094ac602a870b0e1a39cc71e80cf08b607a411d92af815a24ec3b485ef10de1a1c3d8869304ca0b0a956d2ab055214bc39c52ab8e161c342368b86a54f000402f529584c61982940d1a91ced49ee06a80c2a4f302b411c80311c131db490a80608013033c00480bf017a1c3c3868e09225649e493d4e09835e002492391d3034202fc05e80551c1206c40d981b525364a04056876b10e21e2c3d387e124f24aac0b892a725294aae386870f22564ab495492ab25454aa66f192a91d414ab66e292ab81ca0cd40ba52a981ca0cac0ba52a782e205cc072832b1ba14a96002805ea54737446eb9189083d1dce3b980ac9c1306bc004924723a6068405f80bd00aa1c3c38681b1036606d494c929b252e4a0419580ad0ed61dbc43888450f161e9c3e48e0922564a7494f92a301ca05ba951c32b25423ad438c8339069d4a8619586350676093a94fcddf0a5e375a94ecebd0a5e0d9a94dd29b05260a5493c8ea0a537491c728927924e149fe938927ea50302fc05e870f0e1a49e4205928114990d9e387870d06cd4a66387870d1d3a44ac2978e96a52f1ce42978e5ea52b03946e2527f9ca2)))) (q (q (ReplayFast.packedGroup 6 0x2406387870b0e1a341467e865d19ed15fe5aa92bd042d052e0a5857f08ae117422c92c306cd2376387870b06561c645e5457f80121c3c3858ba30afe06940d191a90f97264c8df8dd08aff46a45d1814b053e0b04037800900aa1c3c386929b015a1db442f87810f964b0c46e8ea11d3a44ac960857f1d2d237614f924705820024387870b038e16a4466832b11ba4b02466c4d300aa13ac8f58dc4838f1c3c3868e5f1d7a44ac19581c71d691f2e0a5924705821c3c38687cb119a2e8c0a5829f248e0b040b180090e1e1c2c06e80c311ba240438c92608f97052c14f87cb174746a45d14bbb9a0233ac2b58cc297472e8c23589929747052c923846d05821c3c3868ba3119b3944750912b119a3a5a5d1c14b248e11b493f806f00aa02b4160870f0e161c345d188d917760cac5e28bcb0cba18145e14bbb88d6397a46cc70f0e1623624c9c1a5034e3a720a5d1a9029523fe8e780ac901b0a44533457f8e1e1c3403c922f11fd052e4c9857f029601bc00480550e1e1c2c23585a9101a134c5aa92d2970f21c43f0457f8afe264e22b845d08b220341b3457f834a052c160806f00120154387870b0e1a15fc2d484d3101a2d54056876b0eda21c442f878b0f4e1f843c092b7242e44ac8f3879525464aac06e898f80f20a74061473180f610d22bfc46b02970b0403780550e1e1c34398841102963a7471b81a722563a5c4068b551d4202b43b4876b0eda21bc438885f0ea21e2c3f0878117760dfc0078b8707e60fec1f48e9b09a6138c08f8dd088231c3c386845b08b229320a5c73105820024387870b101a2d540a58e431c8e1c645e58901065638ac14e92be82971c34387912b00de069402a80ad0ed621c43f082c10e1610441fd814b0afe0cac5e58cfb034a01bc160876b10e21e2c95481451d7515fe3b7884510321dac43887e1034a0b0403791b71c4d052e1f9806f034a0154056876f108a20643b588710f160b041bf800f00220fac1f481750bde134c195893b0f2a389c11c857f13263ae40a58dde88231dac438878b0ed221bc3a881a5058201bc02a8411131e0cac72ed2a702e933ee20f9278931f1c34387912b0ede211440c876b10e21f840d282c100de00243858e2719f61c642be8c670b5a397414e898f258e106423d8d049cbb1ce472e841907fa10f472a52d580aa02b43b4886f0ea20184001893aa58f1c3403c825b1d270b4c0614731858201bc02a870f0e1a115c3988e9d034e44ac2368e9716aa3a84056876b10e21e2c3f08bbb001e05d419a81709777107c20c8e51087e15dc6bf4b878e1a1c3c8958e97058201bc02a871106fe0014007838100c205c47498239030e385c1ff85eb00a22cc422883d28e63115c160806f00aa1c3c385870d034a11b45aa80ad0ed61dbc43888450fc220648958b870e622e8c5dd91b70656107c5e592798e323ad28dbc7110e1e1c2c67d87190afa11dc20c8c950e7215dc2284cfb9d6a397c20c8577087e362a5ddc055058211b422b806f034a2d540568ba30ed621c43c5876f108a20645c3873107f60fcc3b6885f0f320dfc007801102ea0cac5dd84d307da17bc10f822504720bbc19f899306f62d4a5ddc1a508ae1e542bf8ddf028a3ae25d1c76b10e21e9c3c581a500de0d9c713918917452e1e387870b1c86391c46cc71911b11cc6386870f22561dac43887e105821c2c2088b8717461cc438c8d0118ce0f7c67d86e10b86194c682861f0c46277c67a8d070472439a398c1a508ae030405d82c100de1cc25d1c76b10e21f843c581a508ae02d405d82c100de0d9c7138419065610ec21e843f02e63ab46c781870096026a5c3c70d0e1e44ac3b7884510321dac43887e105822e1c713832b17460f745dd4b87834a115c06080bb058201bc2bf8731a4f23ad420f8e5e8aff1c642bf44118ed221bc3a892a48583033c96382c108224b0c750845d0e622264735828f25a91cc6208829f23520b04963841125863a8422e929b25a9104638784110e16002496385a50b5616a426982c1170e3a8422e92d723521a6c95e91e709be482c15391b70d2a1cc40d1816d1b8208ec4d047318d2a11740378055015a1da43b6886f10be1fa43c08489242e0fec11d87311cb946de03781632396372407291b7243d4b5e5aa92d588221c3c3858009258e16a426982c100de0154969d1e71ba203940d19289815a475c08f4b87a58e1c2c3869289050e2e1a944c2c1258e2034387870d25a24a2489584591d2d4b46385870d055e2e1a944c4110e1e1c2c00492c70b520b0403780551c6e39ac11d91e709be374474d81a307f64a22967c30706d94b36387870d259701ec21c52c788d6104295ec28f053238ba160c0cf05814a3e1798635168d463e14f80c2a2f71e2c3d3918e92d71c2c386845d12d60d9a160c70f251e0b0232fc3f709050b06160832b034a1044037800900aa1c3c385917b08ae16a426992bd23ce375c072811f0f0621143d5865f2586117475b465f9bae115c149833d0d821ad43858e3d062a07a41798251169a465432f823b1d6e203473952bd88b245ea406c70b101945ee1608293034a1044037800900aa1c3c38580ad0ed61db4438885f0f161e9c3c092bd231e479c235917b1bad4af6160829300de069402a80ad0eda217c3c0841100121c3c385846b0b52134c95b92c3242e) (q (ReplayFast.packedGroup 6 0x2e8c75d877d0f0621bc42287750f36041411284b30bde3ab439cc3ff07d50d9e14e870f00ee00240c280df1346039c0c080550e161f8420589010e720d9c71e8dd703d21c641798b4d023a09143c18a15108a0b2c3cd8b8d0ca60892480c70f00ee00240c280df1346039c0c0805500e6118431a8e2b1b8a0bcc08e8783108a1dbc05680c7238235d2205c0e70fc21c3c03b8009030a037c4d180551cc63af45d1807108161e0c422876f120202b25e5c0e70302002402a870b1c0a37a46fe8bc300e6118403c92310aee0a7496392c11bce35ac3f08e0303ca08e406387191276194c4f64901818e24025e1c0e724ed222606080bb11b2039c004870f08d61f845e1924724e222245e3c185004618141174bc381ce11ac3f088d916aa033c06080bb00121c3c38688891346061401180df04be44ac5a9c45701ce060402a8b5300e202b43b6885f0f022e8c31a8e3d149a375a5d1c0551bc629347234b5388ae030405d805510ae38ac6e2807305e602b48eb92289113033c22b80c10176039c0c080550e1e1c34702912b111237f4918857704b601cc6f38d6b04c202b4018843f23ea0222590c1a91bc6375c531c6351b892936179811c920347046c748d98e1a1c2c151846d24ad233614b8e2a910301dc95f483381ce0024387870d1bea394403b883290af039c004870f0e1a37f472c8833a3b606123f0c1a9035a377c4d18e0281cf033c073457f82860c522bec055224d107e6b78b5286cf1c3c3868a4c858309741308a5481cf0b04004870f0d821ad438680e708ae117422c841106ce25ac968912b23ce3a5c71e92a1062a375c0b9c32b05e62cfa0a5c70f0e1a298a073c14b05821c3c073869b02e6226410b841f0d2a276c11d8880883f052c07381731132085c2bf869b00de058c00480551c5e107c05681a72396479c73b441f80120154385870d0ed61db4438885f0fc21e6420f8e4b00f20a9c12f836d1c22078c17782390439107e386870f225639cc160806f0c6a107c20e8cfd070211e473783ff18c505ce0a580e70d360b04037800900aa1c3c385857d11b205cc923927f17960694056876d10be1e0442b869510662f1c0e3832b119a16a242bc0e702e6491c93f806f00aa0b040a5869b0afa2f2c0d280ad0ed621c43f087a70f161da4437875102c61c3c42b417391b20024387870b02e6039c5aa857d02961a6c160806f00aa1c345908ea11c6e2f2c34a8901047601e42f78a55127609848ce4b2181ce2d540378055015a1db442f87810ed221bc3d8857d02961a6c160870f0e162c8434a88331a0a2f1c1a082c70476485c7214b21964201e40738b5500de0154056876910de1d442be88d906ce391c11d8ba300c20fcc1fd83f71d763ab41c483e909a6138c3ca8de2974701bc02a80ad0ed621c43f0878b058200ac0028001000600b420c81711746363c21d818704c20282590c0e716aa01bc02a80ad0eda217c3c0876b10e21f843d3878b0e1a1c3c160857d22562364004870b164216a490b92b7255613ac2698795254523662be814b01ce1a6c1608bc3248e49fc5e581a511b12f2e387870d1d42394434a912b19ed23660378055015a1dac43887e10f4e1e2c3b4886f0ea2491c0a580e70d360b040b1870f08d6071c46c885786ce398c930918910ae330a5e1c46b13261c3438782c101ce052c34d857d22562d5406080bb00de01545e18ea11c6e3a5c34a823b19fa295431a826104b639425e1c2c101ce052c34d846b018202ec3868b2104be096c0f182611746391c4198e42974701bc02a80ad0eda217c3cc82c10476297410e82ef1add2c860378055015a1dac43887e10f4e1e2c3b4886f0ea2052c073869b0582058c38781c710660d9c73192612312389c42bcbc708f21062419c70f0e161a5438c8d048afb052c073869b058201bc02a870f0e161c347358e7b17460694895829b00f22c8473980ad1c5e1db442f878110ae2f0c73b8719106615f25e1c0090e1e1c2c2d484eb09a64b222bec1a500de015414d80ad0ee2206c423876f108a20643b588710fc21da4437875105821c642be866708fe11ec952841890af052c03c8b211c5e090c14d81a5058201bc02a870f0e161c34060846b04be384473b81e304721c6449d88339a02194c68240e781ce11b496840e781ce1f2e23692c281cf0024387870b08da039c0b9c1a503461f2a073c85708da0b0403780550e1e1c2c38680e71c6e44ac711823b05163a5c72880ad0ed617fc43886910d0e1e2c3f080b901661a4c52a826104ce098c6bf8e170092027404c843b030e1074122817281cf215c32882c100de0154387870b0e1a0a34056876b10e21e2c67d832b178a2f2c0ba80e901ce17fc5e185c30db617cc911883299f7215c146846d1c4633ec2ff83f307ee0fac1c48e5490af19440a582c100de0154387870b0e1a39ac0d2912b08da388c73992c31c96492492c8bc5179617fc056863717861dac36d88710be61e2c419817510e603a4073885692031a544804e27858201bc02a8e5c99f701bc02a80ad0eda217c3cc876b10e21e2c3b4886f0f621d44160870b0e1a38ac728823b25aa01842f7800100061a1c0ba821d0d260cfc1634cf79d2e18d467e4cc3858201bc02a870f02ea2f1c000800d00c20ae41254ba38e1e1c2c38692491cf62f145e58655178d) (ReplayFast.packedGroup 6 0x52e00481411a81039e0738293052238da073c8cd1ca1029e151925c8013029c8d4800901ce052c0534009814e039c0049247030210d48e091b1042e198456e899c842f039c0538435113200240c0807705564694385836906da0754061846f060e085c6e481ab1ced060605380e700121c2c155836d060e491c10b91d511fe2f0a073c70d0e1e44ac05380090e1e1c342058077030a008c8ec870f081601dc0048185002e008c1b380a701ce060421c895b238246c4330820d1339117e422877a88170d9c10b80a30152029c073800900aa1c2c3868de91bda08ec2058079221e0a9c12f826106d20db40f1873c8817039c10b80a30152029c004870b0e1a2f0c6f582af06d20db41b782ef0afa1a4c236868c8297052c44c4217a522033c053821700121c2c1558369248e102c8f180a701ce37ac1448b288817029c10b80090e160aac1b480550e1e102c03b91a5030a037c0ea80c308ae117c056807100e6215a22fc0a700121c2c155836d05de01543b6885f0f02047405380090e160aac1b682fd01ce48e221ad1a9014d102e053821700121c2c155836d05fa039c6f84217814e1b0435a82170816268c44087cf239a0dd4188440b819a029c0738b28842f029c10b82870816268c905440b814e0024385828706d2039c6f4828b246637b210bc435014e102c22e82168817102c21cc0a713460abc90544358816029c21a82a7087201c40398e588873039c0c08367014e102c21a82a7055e256c10b8055015a1da44378751106618d470e8e3c886b268c90580a688170d9c0738ded1bfa37a422c823b01ce37f403980a70012015438580ad245a1db45e18deb10be0abc3cc920706d90d9e05380e700121b0435a870b05420da41b68375246e0c42053c70f0e1a029c21c80e7014e48ec6fa870f00ee00240c280df00460d9c440818100e6102c71b92471ca210d431a8ea1055a222422f81ab1d3a23fe23792c288bf015422f80ac9113115c961445f80aa1db442f878124de0472205c07301ce029c6fa870f00ee00240c280ed1b5646940c383671102466c735920d0ea621c43af91c11afe10fc04340a78e1e1c3489580a684471a54242414b88d24b0a053c0e70302029c0a592471786268c59080a70296491c5e1870f00ee00240c280ed01be009401183671102268c93880550446375c6d78e59005e01c420580ad08ae25aa205c0550ed21db4437885f0ea21e0402f811f023a0fcc26982ef0815088e053814b248e2f0c38780770012061407680df004a008c1b38881134649c402a807312ba039c0c09247137201543b4876d10de217c3a88781044618d46d09229005e0bbc02f811f07e6134c205c22d058303041f442238eda217c3c0876910de1d4402a8db5005e017c08f83f309a618141f6414b814e0d9c07380090e1e1c2c5aa82c1234a052c3f0846b2441052e1b380a716aa0b0444089a3044622240a54223814e2d541b382c100ee268c440870f0012061401180df08be1b0435a8315081611648e4826100e61c3c03b8009030a037c8d281871102268c02a80ad0ed21db4437885f0eba1d443c08ba311fe088c6ce80851ae6017413c8a46844701cc02a80ad0eda217c3cc876910de1ec43ae826101ce060411d82c314ba194c6b7893b0446104c00181e505e602246de82791acd23fe02a8dc9149a38ba205c70f00ee00240c280ed01be00948d2818713462404631840a8583039c0048e05178637b46fe8de900e6118416081a90fc2479c6dc42c18476033403c80e70302015438680ad0ed21db4437885f0ea21e645318db905e623fc10e865303c60b02531c23b019a039c53180eb241a365a531c07901ce0154946805d1bce00ac01981ef00520e246fc49b994c6378a4adce731c9618d473d445f8e1a030412f8b52814f11b4961846d06ce039c004870f0e16117c03b89a3234a06140c380ed25720aa44ad80a703521f846e48d931b8a16a426f802f2382376c6b3826707f646d24adc36708da117c03b89a300122204387818525720aa406f925900aa1c2c4dc85a909a6256c7158dc11c7a01c408f8783108a1dbc4aec4590159256e236870f0e1600244dc85a909a616941b3845f00ee268c8d28881030a4ae415480df004a005c01192590e1a17fc3438bbf04760fac30f91c103ae0a04108899d12ba256c1a0896e977f39cc9368dc900e6116490f49b986ce11b422f8077134600243878185004a17fc35a86bf1371117e92c80e700121c3c3858ded1bfa37a4066823b08be16a42758db90352496a22fc0e71c4637ac0398ded0476033402a870b0e1a1f84701845f0bfe4aea444ce3d2502375a440c00923824ac2419c70f00ee00240c280ed1c9636849068e2a8f3718041174435a50a2efc725436781ce0604387870d11b20d9c75084350c6a10e68958e96886b0d9c419829d1ca10d9e46c80090e221c3c386888906ce491c14f8881178601ec21a84392532463a1b3c70f0e1a44ac46c8b551112039c0c0800900aa1c3c36086b50e162f2c03b89a3234a06144408315030e009406f80ed053a0d9c2d484d318c6330c31a8e3d1bae36bc0f484df05e600bc75881210efa1e0c43788450eea1e6c0828225096617bc39c8ea49987268c72c8dc503522402631c70f0e1600242d480551bc636d47318e4703520bcc01781e909be))) (q (ReplayFast.packedGroup 6 0x11840e385770eda056438580090d821ad434a8143062a34d41798b4906822e322bbc5771ccd102e385840b06822dba0e3c07f02e606040da835108721b0435a81c70e7a0c3472783678e1a0cac1b3473d8d361cf421cc4391d210d4692c81a500de0dbc1be843908c20d442bb876d82b201e4004870d1a7e034402c80ad0d2a29243b4826110de09743d881ef244a0b1a1a8c37d08721a6c1a8873d82b215fe004870d1a820cac31a923486a30ac40da80090e1a35144ad924901b2237c23580c283030604004878a8303060403f800906a21dec6ae43518d821ad4297873d0afe107a183c0091a82243c46e8d5c830301fc004837d030205646aa418180fe0df40b980090302486c21c857706de016418381590012243c6ae87190e1e1c2c4ef924f24490c1e230857724b206940378159001235749138719015a1dbc42287c906a20bbc0a183068aef00240ac8d44830301fc1be80090aee06043b68d3e8aef01fc1be81730d821ad40d88576830305cc36086b5030215de18a8159060d06060b9807f10ae15dc0c04857801215dc6a044398012464a20bc0790e1a46bc12d41c78d821ad4385870d12b6492473d8bdf172e1c648928e7723ce0c520b9c41700fe1c340b980790552096c12f81ef050a03540f192590d821ad438580bf03621a4434683150bde071c42b81b50362002469f890f1aba489469a80591ade087c07282f3134d105e03f870d02e601e4154825b04be07bc14280d5082b11b406141c7803200243e78d4482e7069436086b50e161c340e380bd017e1a442f781731c7a39640d881b5062a375c20a8eb482e71c3438581c7017e02f43468691016206c40da84170872215c0b944398162002442b8d40882f01fc20b843902e5215e01f87cf8c3201a20e3c009038e1e2e6aa81591d091dee0ac8e8c8ee305641be44179cbe14bc39e8009241d092e3b780ac838f01fc0e3824b082d1db63b68e42849701fc0e39259034a01bc387870b00b215dc23785a50f161dec19581e910ae09843e7824b0f5a206c3b8888188b2486242bc0d903a647ca3e7c1591ccd1dee92c8e4b01a21dea3c5c46f0e1e1c2c2d484d30aca4964388828108a21f3c3c548338826285a3e7c4590f9e35e406887952406359a3e7c4590656032c21f8795142e099c0a08dc88f1749647258d7501921dee22c918c8aef016492c81a5087215dc19581e90eda116406c806f1cee0344056876b10e21e2c3d3824b04c247cc44d81871b66038c0b745778eda397a21cc7110502114421c832b0aee362c3b6c52f02b21cf636086b5061a0df420f45778e1e10fc50b8bad04ce14bc73b44398e1e1b0435a870b1aea397c297843f175a32541a38159061a2daa0e3d259034a01bc0048d3f1a82351402c80d108b20cac0f480ad0ed621c43c587a70496098413382631a5a34ec03a804911360354698809901c6061c0b7407f80121b0435a870b0d7e01fc0e38df51a6e37a421c8e05127e159438c81b102b60c546dc8e0109de0bcc26a8b7c88730acc5af41c7838e10d6004857c838f01fc05e80b700121b0435a870d0872071c6aa8e3d086a0c546eb82f30e7a15dc72c473d9d6e1c2c1958b4d0e3206d475a4435a55e071e03f81b5038d0d9e31a9266842f016493541c78d821ad410b8315087201fc05e80b70e1a071c12f8435060f0024387870b1a7e34d46b0890f1aba0bcc18341c786ce0cac0e3873c86cf398c7158dc505e60d9a39ec70f0e1a2d1c59f8635253915de21a825e88734a4c03f441585e6039414b80590e1e1c2c19581e9167e2d341128573082a1e72205c70f0e1a2d1c59f84131675085e0d8807f80121c3403f8079053a097c10b84351a6d085e03f870d00f20a7412f8009042e10d46a6421780de102c03f870d00f20a7412f825b04c215dc91881a5042e10d606d801912c9085e0048d55001235842308d3f00b2085a20bc1591c65102e03f846d0e1a0a7438592c70d19085e0048d3f1a7634b414b8037087e032c0a5d251011101fe03f814b042e06940d1899323ce37420a5c14b1bea267c3f0414b933e264a03fd1d30012052c46c8217081615f436086b5062a039c387870b0e1a0cac03f8e3d1bae3adc02c81e901ca0bcc5a68b470e32197475a822508d616a43ce84d3082b206c3c2812480ff0cac36086b5062a039c387870d086a036c03f8417082a2f144dc863505e6391a20ac32b086a036c03f870f0e1610542d484d30872391c6e0917b00ae0394438877f023d10e6195870d05e626e46e691250871105e36086b5062a11ac0e3c415038e107c46e837b1d211056297929f05e6390a03fc32b0e1e1c2c38688c911962cfc5a384150a5e26e431a841701ca391c75e846b03d216a42698795024a1e0c3c0884510be1cec3d5878d0026092c0b7802b00fe09840c380991b1d15f66a681591cfd10e61bd8b96886b00243868d3f1a6a4a3c6b0440b91b2085c36086b502960c54073870f0e16394472c8e2b1b8a398c179846106ce11ac2d484d30f2a1c3c385846b0b4a00246a080db0e22032c6ba803f081643dc226440b807e01d406d81d301350d9e387870b1cbe4a5c183c719170505ce36086b5062a00243878d3f1a6a353448781728297052c46c82170282060210bd275162d0606004870f0e1a35346aa8d61065618d45e291e7121d) (q (ReplayFast.packedGroup 6 0x217c3aa920d069f053c7d8417581aa0334037807504c2098c44d903f1f62012490680990ea2061c437878902e102b621a83df209a41247828fff1fa601c419581a501ca1e0c0ba816f030e14ac066805500e20a3406a878f0f521e9c42f88710f021dac3e28571015a419c22b81b5023e134c2d48717069d15c60668055051a15c23c7c07100ea094412781e704c2480481045718f521e9c42f88710f021dac2b8811e8f070cac038828d0f1e21143d58251049e078c0f38261238e408223ac1a5019a01541958071051a30cc3be87830f0221bc422885f0ea211d43d587c7049e0adc945447580aa01c4528881b0f5a4b1412843df852e0f7c20582f31f8a3f947718fdb00de0cac0f482510f52217c3aa80cd029e11d2356c06f030e066c0b780e31f2911d69068f9487bf0a5c23a8ef1200a3f14066823b07bd11d614b805900de069423a832b03d209443d487a70f5a217c438881b0f021e643b587c50f22299c94583530afa1ab46198fe48d5b14ac38b81a500de0a5c02c823b0576215a2bec1a500de05d435680e51fc911d60d282970f2a41ba21ac475086a102c2be904d20923c147ff8f6d051a01c419580cd005a099c12787ad10361d9404281890ebf053c7d2457d85e615f47e2443588ea1d7c23a843500de06943ce904d20923c147e98f6d051a0cac02a8267049e2ee43d4479d834a01bc02c82970f3a3c748378fe51ef60cac0f480e5018e00b412887a90f4e217c43887370f021e643b58013024a0894056837f09a617bc22b83f08f3b0a5c02c81a500de14ac3ce832b03d209443d487a710be21c43c087990ed61f14533928b06a608ec15d871710af3b8c05680e5024a15d422b883389a63cec0da85a88f3b0a5c0d287959fb63c4411d879c8edb47743e345718ae202b22bac2970aea15cc3ca4475a0ba4254808907b1e5a3fb47c48059051601bc0f4823b019a068c0168267049a1ea43d3885f10e21d543b587b300c202b423a82c2886b1db421a875f9ffe3bc48028f5f2006016414b823b00da099c8fe44358eda01bc0d2875f034a01bc14b843520de3f9419581e901ca05d43c5c57f04a110d614b81a5086a0dbc3c581a500de3c44771832b2516039492a8174886b0a5c0d2843510661e2e11d80cd232a1e2a419cf1106562ce221ac297034a1ab43c580e5086a3c443cec0cd23291e6e2d285a70946152a21ac29700b20694037832b08691e2e14b805900de3f6c7aa832b14ce099c8fd824e8d5b0a5c0d2806f04760adc7888ee30656039435647718cda1caa3b6c76d1ffe0bcc7e2476d80de06942be875fa09a41247e98f6d051a0cac07282670d5b05d4127857fa2661e3a2bec06f00b20a5c1798fe51dc63f6c7aa823b019a0cac0f4802d04a21ea442f875500b910d6533817524a61e7220fd08d04763c8a205d05505e63fa21efc1a9232906168d4807e81cf21bc3c4407f883e3a1403f841f1cfd01fe03f89a3083e06bc0b186c10d6a0c3c35680e7248e1c3c03b8185004608b4156857e81cf01fc0b186c10d6a268c20f830f0d5a039c1be81af23821c441ef84510815107e073807f001205646aa8d4d00e606bc8d28191030e47044d180091a8a34d49138d2d1a620a3402b81a9006a107c042875f10e21dac440441f8012098413391c91a810d9e070811c81cf039c14f807f00ee1c3c0d78bc681cf01fc03b870f035e061401180e7038f1c3490840e780fe268c36086b5062a0024073857d0e1e01dc0d7818501be469406e91c102c61ab44d1836703a20f7c20f81c70e22114421a8e591d6e375c6c280710352047422e80cb23bd107e03b82a30829102e205841e87bf0f7c6e64769801235221b3c37b02b2107c00487111a7e355469a82f3082611441b3457f9c9e18d47484435883e26e4209836705e638ac31a8e468817104c1b343df85e638ca1b3c40b169d0c1e34c82da838f015c02c8dc0838b02b4959876880ff10d403f8e7f038e01fe3b6807f0d821ad40e2830702b2050418783df06ce3a421efc2ad0d821ad4187860104650c1e0e283070ee107163b6832b060e01fc92380090e1e35141ef81c50afe26645c982b7143209fc3bdc1ed0edd15fe00488ff121d071603f876f003207121efc0091a8a35546b0869b0afd071692383df01aa01d40048d450e1e0ab43b781ed1a7609fc131809914320714885890e8edf0ab43cd43df801235146aa87110e1e1c341408d2d04ce287450c845110650c1e03f86c10d6a1dbc3b68307028205641878e9107be0d9e1b38e8487bf01fc3b792470eda0c1c36086b50f161dec141803f028203740ac830f053e08cc034807503920f7c8c7477b81ba0a7c36086b505b60b5c42b837b00321dec540430786560a7c92380090e1a35546b083070c6a06d446f92c08f1705643c5485786f6037414f86c10d6a050418787cf04651dbe3b7807e8f9306c406147b1804e0f5a3c5c6c10d6a1d3c3bdc141061d1dbe14f870b0e1a1804931476d80fe00249238d4102b2393a39ec1ed042515de09480fa887347a4128407f80fe10d66f8800902b234da1a8c07921d501fe03f8434838f00240ac8d4c83030aa43484173808601a203fc0090f1605cc03f81810d361b0435a8351087215dc0e3830d06e21a543858b99186e0d1c5ad41c78012486c03781a500fe49640b9869b0872) (ReplayFast.packedGroup 6 0xdc60c483128577051c15d8371047615f683a81591e210dc60a382bb20060c2c7b9907b0f063c441b890748aeb294c3ca43718aea0dc42be477d89220e8c25a457d805a0324145827110b915d60c48353829e3e9a15dc14705160c2c05682ef03d20d4c15d8f5f04ce09343d4922b043a08ec23ad00b02b23bc215dc1e9051611d43d487ab245649cc10e823b0576050479642bb847607a44ad82b705760504763841f0f12053c3ce4353828e07a4145830b015a0bbc127835320223d7c7e282670efa093477887a9047648ac406435383d20a2c23a87a90f5647e48ee922b237a49cc10e823b06a615c47964353847601c41458059065606944ad835305761c5c925845702b23b8c2be80e5024a14ac2ba883288eb0944126832b04ce3e22185c147015a0c2c1779095200a42340a1906f06560a4c0f482510f52477449f8fe486170c2c0a380ad08ea400c78880cd04760a2c3c8907b034a0bbc8ca8fda88eb051c18580ad03d20a2c17784751e5a08ec4068797048e47e43ac824d04c2226c3ca8fb088eb0bbc23a878f0286107a3c7c1e9051620343cb824723f21d64128824d06560984778889b0f2a3e7223ac1e9051611d411d8ef11dc60cac12887a923ba24fa23ac1e9051620343cb824723f209441958ef11f8a03340d48a508627038c1b3430b815a05640a0824f86161aec18941479ffe4174824904d06560a4c0d28147049e0d360a79054828f4174824904d015a0bbc0a38f051ffe11d43c78fd282eb1eac939834c828f4174826814702e91e9614487a48f130a4c3c4485d80da47820a5c06d0295216e88a84ee90b30e4488f436785260d9a42ac07117b9197e067865e90a701b48da484980da2e72423c29123fd2116387911080c30154030405d80aa0172031c05500c5017e02a805e80cb0154032416f80de05ba10ec059043902260368088811701b4045424d80e209320b8c06f02e102160368084883701cc20d422180b20882112c0590449087e02c821e824b015c092411f80ae047a090c0570241048e02b8122823b015c08e441980e6106220ec0730839021e036808684a301c412847718e161dc2421c86710b120d643388349003219c40047bd90ce1ef2414c86710511f9e43987e68e6f217c39b477990be1de2411c86f1c191cbe437872e8fbf21bc42147d390de1f7a3e8c7d30fa1208641188209007208c40147fb90461fea1c3c853070d21064298840906f214c41b482b90a620aa39fc8770e7d20ee43b883a906321dc41847cd8f9a212240ec7cd103920263e688088fe31f343f847dd8f9a1f7240dc81b108d1e4e40d87929033211440c4807908a201a399c8710e651f6643887d88d53217435447d590b61aa239fc8550d510e1e3ea838680271cfc009473b8e76004a39bc73700251cce39980128e5f1cbc009495b86560694149834c901b0164406493f81ca015c8e2493b8dd645a2487c0792271240603c913a886301ec21840a180ea028204ec075013910ce03d8432886f01ec21b46498e1a192212fc07904bd095e03c825684b301e412c425b80f2096a47fc07921d1097603c825c8e5b1c2c396472b8e161caa393c70b0e4d1c9638587248e531c2c39444cb8d9e132a2a3c70f0a8d1936386864c8a931c3c2a4454b8e1e152a2a2c70f0a89026e03a809a813301d404c409f80ea027a2f6c6cd0bd9134636784d0899b1b3c26644c98d9e1322267c6cf099d192e386864a8c9f1c3432746478e1a191a384c6cb0e1105fe03b817e82fb01dc0be418380ee060a2a6c70f0a99237e2068184838f01e40e347e1834a1f8246ec3912225236602190f8919b00246b048cb80123562464c0091aa922660048d50911300246a248818012350242bc0091a7d1f1e0048d3a8f8b002469647ad801234da3c5c0091a9902b6056878b0f4d1e963d2824c8f4f050c85147558f52217c3aa87948f3b3b540c48ec6849f01c47b68fa504ce038c0c4824f0afe05ba3c5c0ad0f16050c846478b815a1e2c3c847998bae00a23c8c14320e91e2e038828d0f1602b43c881e9028604ec3cc885f0f520944195900a8f331d547918faf0f2b03349064791815a1e3e0a190548f170504056478980e20cac12887ad10361d941b3800101090d9e03881a506561e2c0b74147828e4152056c0ad06ce15c60ac90a286cf0d9c802904d20de3f94037832b052e07a43c743678ae21e243c1843503d201c414681a905e61e447af8267049a0d9c3d4477d8efa1e460f48071051a0cac3c7c2510f521e0642f878108151e2614690491ffe3f4c7b68071034a0cac0728267049e1eb440d879102de06240a68fa48ae305d42b8878382b241d22b8c5710ef90d9e42f900b00b21e041b381531f391df60ac900a8ae307a4038828d065609443d4885f0f02102c21ac1591fd1102e0d2805905e630ca0bacfff1fa6015c0d290490656034c146840b030e1e3c0ba87a888173f4c0728057034a0cac038816f0f1a05d642f87811866056420540ad886a02b482e9095202241ec7968fed214605d42b8834e8ed701bc3a8886f0f120c9c0b7457181ca068c06681e900de08ec1458059005e48343a8886f0e5e1df49028013023e115c1bf84d307bf01641ef83f10ea217bc43791ee87bf0174032803307e64a1c85d417581ca068c06681e900de0a2c0ba824d0f52))))) (q (q (q (ReplayFast.packedGroup 6 0x41240f380d700ea3ffc037837b019e2d4c82e82a1028643d416b8fd30d3209840ae81a301ca41a48328295083d2d4e598902103ce0a4c19582510f52485459890210062017c1fd8b52800707041b14001801a1d4402e800100060d9a006c32b0526039c8c58b55001a09425adc85f16612d5619581a502dd2d4e0ae906496530704594441f80ae09343d491f923ba492c08f845709aa107c061468d8d1e1a342e8864c969f143424d916a969b19bc061441f8382419a009c013083e423259dc5ef07d5107e009841f20e92ce618483050d910e1e1c387d496530abc88549b98b96193220fc013083e402a056c46b07d1004e00980ad13724132590c0e702e121ce1358872937341bc8028f7b02b23c744dc814f1f5526e614881e901c600b4063806f00b2050c0ae8fe52136068c1fd89b890e300b40638870933b0624071802d018e267402e4b178882021a56ec13f1e911d7e2ae84ca815b02b414580130ebe400c7af81e904ce032412687a9242a0564778823b14bb00b402e475f815a004c20f8f7302b23c4411d80c90ebe29460a18fda8ebf00b402e8753064a03941a985758312040a056cfff0ebe4122009c0ad02b2004c82685751e3926e602f87512376208c397811f08ae11741bf84d3213e269e2ff83f092d7445c1094575a00a01bc8378143029e3f947d581a3005e0354148805900ea033c4b58239206a269c2ba805e934f0fcc1fb83fb212e426c2f587070c5618bc2ff869a92d7033c148805900ba15d63a88a511045004e0ac80ad002641247888353019a400c037828b00b201d406a896b02863f6c0d1857480270354009478f804e0f4a009ca5d02b2004c11d841f1de1004e52e815900263bc43c7814f028605747fd8f9d1f8a269c024802f0f2a0384130875301320c944dc4a8183d20a243ca87512316299e132824c94c71b2c38a4a5d8ebe3ffa528c45b14a2070484e4a5188ae117406182af213d25ae22d896b038242124b5c45708ba030c15790868f6712cc08247a5830e045a39dc7a506c5117e22f873a8f131c8c1b2441f8ebe02b4009841f047607a43c482890f663e147d782670192062401a88708f670a243d9824d24ca1d94068815912d51ece13381591d8d107e3d980d5083e00fc4b247b381a2053c11d81590286057476a8ee31e72038c0d1823704763bec024837701aa06cc02c828900e21ecc79e82af14a20bbc49f912106d2092c391845b1e7529461578a4d86ee29260d983628f6707a402c828900e2117434a923d0f66499421d824d04c20272523c05d005a3e123aac1e923720874177836280271d5400980cd0ebe07a41448a47029e3e14185c267005a0c2a523c75500261d7c52380cd03d201641448071028605744d382671e923d54071802f0f2a068c4d1c751104646ec8dc872f08ae047c8fb837f1345269e0f48289049a1ea490a89a6948f07a41448f851f5e099c3ca92ad04991d56009875f0eaa02b250cd1170429285e90a806093bf11b44cfc38907d51d5606681e90512267c3aa889b02a2098412687a9242a01941fd90b08eab267c3aa804901aa277a3b5c0cd07f61daa4efc1e905123ebc0718795005e1d443a9918b064a093413080991373061c081499f8eaa01240668377029e050c0ae89b9048e1d644cf49b981aa06cc06681e900b20a24038821d05de269c3a8875323160c94126826101320d8c0c382af1372038c017810293733e547db81a308ba208a4d3c0cd133f1e5403283fb1f691d563c7903b0f1e03540668059051201c40a78143133e1d547d08fcf030e09840718795034602643a88823003646ec8dc8457023e47dc4d1c4d30bde0fc24cfc75504c63e840718795005e26763a98847864a040a3aac0cd03d20a2443b824d0eaa3e823d2c2af0e49004e06880128cb31bc439240138ebe19640f48059051201c43d28ec704ce211c12685ef0f5249948ee876512d604ec77181a301ca047c91e84d308ae0fc41bf8389002600e4798496b9d8e1e744b58ed48f4b05340ac8f8504ce07a41448071049a1e9493287651f5e3e1419c896b806a021232cc659029a053c79146598ebe02b44b586591e4526661c483ff07a9196676a82650cb11ece411824b0fd24484243848509f2047a32cc37701c606cc0f48059051201c4423824d0f5247e493291dd24561ecc10e82c305de050c0ae8ee31e72068c08f923d09aa196479d8f3d13271c8c157836a92d700fc06a89648577021415d876092bb0fcc1fd9065098a17ac4adc38907a921de0f38031061521ce01b81e710e30214437d0f104991d7e3af8f6d04ce03240a38f05005a41540a1814f02ba3f4c7d29065034603940c4808510a61d843bc91dd020a13d408f438f85de0bfc49f8fd2871b0e3c1c686c890cf069c411485d80ba464449f475f815a38f471d81471e0a1d7c11e902120aa217442fc19d0e2921761bb804901aa06cc42e475f8ebe41523b5c69508ba12123afc1471e0a0334056878f0ebe4084024837701aa06cc71e8e3b02863f4c3b5818710bb026c87181e090670d8c1b282af0f2f1bc43c8c5890e491dae01780e303461dac02e478f819a0a24018826303ce0c2e12687a90577485402e414782b24152056c0ad028e0c2c15d900520de3dec84a81e906e23eac149832b05de09443d4922b043a1e260a6814f083d) (ReplayFast.packedGroup 6 0xdd45d28ffb251a0dc43a881a10ea90dc6150829100e20164946875110461d5422d81c1203105ae1508009052207a40b581a1034e068c1c3823909260dc474190b31f0a03741bc82d704c221c438a81870b6207821b8c375001205ac0d183870472124c15080dd05ae09840a181e905223d541b8887103123e52249c4931d062d6c81d43df88d60fc21c3c387092e05ac0d082a105220de41ef4387892e05ac0d181a70542002403a80d70eca1e9c1c3846b20863acc5ad47a7a07637545ad476583420a84148928d0ea20de43aa449782d6068c0d082a105220dd43aa8751251a0174016802f09262b747aa449386ea0a845d281431f9d05ae14881e900b205ac24980dd092d1ab622e90b50bfe1ce224bc2a100e2125c91e9265049a09842b8c37905ad125e150837905ba1a6422e90b4892703741ba82a100e20b5c16e8261049a1ea48fc9265242a492c3b28493005a2124238805e89271a6422e8f8c87bf1d543a88a46870f06f4061416b85420a441bc81b3070e1d443aa823902d50e1e1bc82a1251a05ae06b829103d201c402c8ba505ae0b741308699049a15c48224001800240440b581a91f8a050c805416b827a0004009800d02d60e1a1cec3f307f60fdc80b9015071201442f583d507a613042284387a022402c7af802d052207a4038805901ba0dec0a7838700be1d448c58823049a098416f869908ba406a1c3d00b1ebe00b47ce838707e60a440f4807100b20bcc070811d0efe1e148908733048e092c1bf822508ae2cea0b5cdfb2022002406b839d02d60f7c3a8928d00ba3fec0178b3103363e721efc29103d246e48c5880d068a09421ced00b01ae37ec004839d02d708e40b58ffa873b4044148925b070f050c7e2434f8de21624394400180260374000434d805a0fdc220832d80be05968bf8086800300040d287a70699000609e800d000208e414881e900b2004c0b2832d21463e241bd834f005a01c4071818910e2098416f82d70d261a6406090c108ba48f48f8881b242a1cdc331805f06fe17bc1f983ea865b003414881e9065609443d491dd0816004c09e800104720594196813b06e3053c7f4432d865a050c4d18f84865b3d541b88f9482cb00240b28e95207e05ae598804904f643b404e4165852207a40388059065609443d487ab23f247748de924b0816059422b80750362030c151816b030e2d54071819b08ba3eda0b5cb31028640ea0b2c32b1f9e1ab45984001827a003414881e900e20164009899d023200040d2832d1f1200b402e87510ea6462c904832504a209340b2816b04d604ec043872f207e3ec421d837f020a12b41ce90bb00a217ac1eb432d834a0a440f4807100b221dc44d8fb101c600bc02e87510ea646e48c5872f064a20348fb82510b8a1b8c1968165020a124c354874d05f10006009800d027a267414881e900e2016400083df04a20cac1968f89005a01743a8875323724824192880d23ee1b8c1c3813b1f610e1e073838687bf0a4403880590f5247e490a922b2496017403291f708ae00cc01683f30bde267c7c540018026003409e899d00020a4443b8075052207a403880590362226c7d880e3005e01743a888230e5e115c1bf80c305460f7c86084eb08c642fa000c29103d201c402c832b000209440c387a923f22cc490a922b24964a3402e806523ee115c01983f30bde267c820438781c606243978171010e04142e28497073a0e1a4d1c3711f5d267614881e9133a3fb4195800104a2061c3d49215251a01747e7802d16a52676148834d232a0bcc85180e5134640fc5b58f89133a0d3a5b5ce9500122d6a4d1c29103d201c402c803113464a325a9cb311ea921de130827b10ee40fa09ec00d002604f45a9847496bf19fc3924b5381ba0e3c0a3c1471dc60bfc7914571a3f2117492542ff837a0a841ba82ff06c510d6336864a871f050421a814783660de4150829103d20d8c177893f0efe0b5c8fc8261049904f600980dd08ea003409e81e912ba051c7968371042e0e3a0a3c1470ae10c1e1518306828f07a41b88217028d257603e829103d206241b38f2d0f3a0cac12887a923ba102c09d8ee286cf15c414881e9065609443d491dd0816051e0a0814d1f2904f60a3800d03d204f47968367042e038c1c7cee302763b5209ec147001a07a41c78f8906ce085c0718f55027a3d221c7c147001a05641c7819b083f428c0f4836701c63eba0a3c147030e003414881e900e201641c78f2d1d8e0cac0d2807504a21ea48fc91dd2496102c22b87c91dc50e3e006829103d20e3c7c4832b04a21ea48ee840b02823d521c7c29103d225a4130824d0f5247740a081592146102c7f4434d834a068c7f64147830e0034009829103d201641c780bd03c2004c1518071069a107c79681471e79107e01f806901361564200844c871f0b241bd8f8512d23c8a1a6c0711f123e340a3c32b034a117421c400d8026051c20f8f6d001a3ffc782834d018e06cc1bc80dd054200b416b8261010a1d848ee8363071e4152439c29523e100360a38f05083e3db4063802d20923ffc82e829316a621cc00690210eba1d44042808700be09845af8fa5009a0fdc4ae906096bf00343ba80e306e204140f183a3041a01448304b539ffe107c7b6834d83120d347d2441f9c7a38ec42f81471e0a004c598902120aa)) (q (ReplayFast.packedGroup 6 0x11946a84d979f2e137c7cc4d7f83720a9c1b142df81ae027216cc2df01660b626acc34722c9212e42583351ab235fc0ee8d8f83a224b26bfc335066236744904d598dce1bb46ac884b06620cd46bf86eb0dd21aac35a86b91b1e2aa44908a6f068e47b443c87f50f82365c38a4daf88f62a926cbc55f0ac215545538aa51b2e2aaa6c7c333066a363c0e889149b1f0c7419883351afe07444988929123a15ac1a391ed10fa21fc3a388211b5e0df40e481d91b1e16bc1b6892709e213e415384cd0996248c2ae8db89b5f0acc1688db3126935fe55c81d11271212e3738daf03ba2a8454a8daf063a1ba46ac8a990dda1bac37386d10d722a442b581d1123e0cec4f88dbd06fa0b446da8a9d1096195c6bf4dbd923e0cec4f8856b067a47b443e887f0e8e20846da81c903b216bc6c7836d09e213e454782a7151613348b58db985020f0c04d4db585660b4454e8db38cae1a5a6d7c6ed0dd61b9c35586b515422a2419c891f152229b41a18daf152a47b443c87f50f821c542af85610aaa2a3c5468d97152536be544833903a6247a6d5c80f1002135a6cbc48f09e612d421e90d49aff436c38d4d758ab61c526acc6e71ab235d455080fd0dda1bac35586b5152229b454483430672247c0888715151e156c6bf8a949aeb356407e86eb0dce2a845488d75151e365c0ee8a949aeb356435586b50a4207746ba87149b4311ec5464d758dd62a443738aa1152a15ac2a8855d098e44345468d75152e11ec54e8623151613e41d290c89aeb2a3454a861d08f62a726accd750dda1bac37386d1066a36846d58111127224a448e834705c6077449691ed10f235642a8855d1256249424a92230b7624bc30e847b126935663558d589b57368419a80fd0dda1bac3738dab127224a448e8927068e35fc0ee892c9b5707446d0c335066203f437686eb0dce29bc4908ab915520d1c0888aa71afe36760e98aac9b2f13cc2b591529b2716ec2f04d85906220926bfc48f1afd35d63748d851ae9363e2798d8b8ad647b42d7882110fd361619a8331156207444984d7f89e647b425b8d798fee21ea6bac6e9153135ce2ab87149adf155c2644d6b8946151a6b3c0ed02f9358632a871c9abb1b2c6a24d598d6a1c526aac49d099135461c883ea9a9b177c414883e87b31c3c38a43cf879e006c1ec4d498096111c1c583d09a8b1c3438a4d418ad216ba69fc551093a132a69dc86322b134de3fa88270bbe1a8c25a4d358752110a698c5730a7134b624787f5096933ee366871499ef12742674c338aa61b4c2e5842b0a8a30cc3234cc38df20c3a631c3c1186f126c2664c338ca2159438d4bdd8936132a5e5c3c70bd92f1e37c8131061d18f632a863c9787172c3234bbf8aa610ac2a24bb98df204c428884ee8a6b15a429a4bad90d61c025d2c2a706d12e8e4318700973b04542674b998b9e17340144b978a0212d41cd8454972712742a24b8380e601c431e4b6b85963a4a5adc67701852d4e168869a967707bc12c4add80e601c45234a5190ca20fa524c80f10ca1c02523c5bd0c7d0cbe1718347065d268e2488536933b01cc230882292d301d493d495d802e083244dc5530a9521de1c483fd07d121c6025809a90bb1cc4965838b2201211e0268212901b211c0d1880c908f211c7e181ab2025211e0d481a5035a3f1a406c1a7034a3fc23d5d1bb0eb91e9e36682128f3317443234783807e026a2c8c591094615123c0c1b701e605f23b2c6f10e4d1d5606d860b808a43da2edc1a905e60472185c0cd04760a440f4830a8afb128c2a785810a8915c607681af032205f224bc0cb00721104044449382fa468c07c854488eb00c403044398bb21e6220fc02501de03c41f8840b8c0e182c364439d8bb61b221c9c55d071f1b3c38a437180ea067a1b3c23910190c4e2af871485ff1bcc392416b872a0e4c364401380e20a4c1958438801b156422640018002003400980cf1e21051e179840b23320872009c783001b0004067847500020034009816b05fe03140a342ff818a0e3a0b5c00d000202940b580fd06ce0dc4791416b801a0004052816b083e00340f48001014a05ac0ac8f2d06263b520b5c18712ba0dc40b581411e4505ae0f4816b05fd0dc60a1815905ff07a47968ee30656102c920825082d73e144b48261049a1ea485187811fd100060068013000205ac1b882ff20e90dd633a872486a70a8406e857085ff0d4c1ba82ff1fb50dd62498239205a0dd41508ba51ee6400c0c480e3073a24fc17782a11491124e1a9900301c600bc02e8753064a124c2ba8f72892700bc02e8753064a400c071810301ae01d4017805d0ea246ec07183750542061c0a18fdb0346217408f81b305de07841b5815d21061354842858d01850dc60009075000241ec006816b00260dc411c814f1cae39648168b5b1ee6400c7d380e303120e742058a50873b00b43bf912124120c943ab8085010e041402f82610746083c2f5907e86e341ec1b89002870f0794946917704390dc614b81a524b629420b5c0010af904f601a88468003003400981e9052204f400082a102d60dc47af838704723fec80583751ebe00b406e82d704c20e7412692ad00bd0e1e016805d0ea2402c0f482912316093413082a106ea46843aa437182d60a841b882391ff6402c1ba8ba486e305ac80582a10522) (q (ReplayFast.packedGroup 6 0x2dc05c81d106c50c9e0e88e01229a01e403b81d3119e41cc1939008919f234428088e7067e233a468c8e9067e2342700c07900ee403483b832b214923ae00e80b7028a04e445181d1028637f419888ea9bfb1bac3844843908621ea6fcc66d0d3537d637585190e1137c615281f5045d37b614f87489397012c04e49ad939626d41d289ac9bd71a7435184d69bd307ec0fe86c89bc701c4144923c8e730e2439c4ddb81ba0dec16b4dd181ca377a6cbc4332596154c6b54a67837205f2528c6db0e39293606e899d8366030a4c9c0dd10df06d4061479d87ee42aa3c8c46d07dd1a8614e86a08d53420414e90988d4309d4332c1ef04ad181e0d982a10aeb0de41b1440fa1de21821c1c5bd21cd0cb62f1830ba1ca1bfa17dc4a509d20e5436442f994a218ea17ac6970e8e21a209ec46d0e4903a617a86a105f5022e26f83950e4a181c1f54081805a10fc043400b87f60fdc7f940018d8a1aec363837703660bbc0ac815d029e050c277846b1bd6264c3c88a81070601f43548de301d200047788ecd1dda3bcc01a82950c6a10fc6f882ab05423bac77781e90192099c4378088800305640ae814f02861b1c35d84ef1bd60bbc0d9837713261e441c1807d0d521b142358a811bc603a400584d30346039408f877f236637a40008035027a3b52000c1a301ca047c3bf920900fa06cc2358a8105de0ddc4c9808105f23b54788879d1bb6022c12283630556000217cc1a301ca047c3bf832505de15d409ec1a301ca01b47678ed9052a11846ef80c90f763b42040c1b308d62a04040843f1da9020607281a300da06241b1828705560a840408f091e2203242078dde8103047c3bf920923f201b404080851bbe099c2078f1c810302040648f1d1dfe104c0f4824c801706cc2358a811dc63b2c7748edd1db600d40c4800a80230a8416b400b88c218d414a80cb087e021c3ae918b0fa6106c20e800b002226740b6825081d31b1435d86c702ba050c17781b306ee13bc4c9846b1bd62a040a78791070601f43548de30aca00b4063813d05f203a41858a4d087e1164196805f07f63e5c7fc8fe703120a5431a82a105ba021c1b586930eba1c5c3ef8664949b00b47f28f951fea0a840c483fb1ba10cb63ad87f10ea64824063802d010e061c0c481e11b2e3e6c2d583fb08ba120a185c0c7005a3f747c88fdb07f6062421f832c81d3031c01686c50d761b1c17784ef1326378c0748fdd1fc23f6c1fd845d0d2a10fc02f919f090903a617786c70d7613bc4c9846b05c20cf407482ab06c503a61338289018e00b41858f9b1f1e08ec074430b818e00b40c48a4d1bd90be636286bb0d8e05740a181b306ee13bc4c9846b1502053c3c8807d0d52378c7e28fc91f7e18d41b182ab05423ef41858fc0827b0e0c063802d00fa06cc35d86c702ba050c2778deb05de0ddc3c8814f027a299c21f8df105560a846fa875324120be40434df580ba017c1fd9007047640026f8c377029e1b1c0ae86bb028613bc0d9879108d60dac061858903c2067c2b088b094cf04f4063802d0d8a06cc1bb899308d62a043c8807d0d52378c80d901707f6017c3ac875b0e821fc453383629ba30b5c130885294cf400c14a80c705560a847ff900504763742526d17f01091aa60d98a4c827b06cc2358a8106ee264c36286bb09a6068c072811f0efe46cc6f4852b1bc600b406380e50346047c890875700be1dfc03683fb0d52062409e46a99f6a3ea47dd8295070b033c22c8dde87070bbc0d983770d8e057435d814309de11ac6f58a81070a0e0c0a781590f22299c0d986a89bd306cc0b882f9830e0be23d9c03b0f65379e31a8664950301e415380c294cf134c07281a300de06cc4c98363050e0aac1508a671501378e324912a95033b147bf80cf1bcd299e08f91210eae299c76480d11bcd299e0678de9005e1e5402f83fb1edd0e161bb86c702ba1aec0a184ef1bd6053c0ac8384949b16040f08555033d0e1617781b30f22264c35986c106c60d9415582a1054e164c52683850e291dde1fc84b30eee017a526cf5b1eba3d147608f611eb2378c540479181ee45f42c9836487070bbc0d9837702860e0c3c88f530f770a841b147778eee04123c8c1430d761b1c0ae81b309de0ddc6f586a9870a1acc2f8c6c10e290e162d8819d03c10e0e17781b306ee1aec0a18deb029e0e147a186a905f31e440f040e980ba1d4c03881e900b201743a891b923ee17bc37185f105f21eec91180e90e660dfc1c183eb07fe3e4a1c2c2ef02861b1c0ae86bb09de37ac52682a705560a1c0d983771326056419e83650f22164c0f0838501ee45f21c2c18705c21aa475f8f51070a3d3a354c6b30d82217a1c2c02f00aa08ec3ca81e90ea21d4c8c591b9064a47dc37182f90e9a299c03886310b8644ac6f886351f921aa407183850e5d37c67e28ff50d52038c25881049bdb1e5402f83fb1fa937ae1bb81b305de02cc1b14de99e8e3d2c7a280710512068c0728de788ba377a6f1c6310c6a44ac7af4ddf80ae4a226edc0e10312375e0d1816f24d2047a6e8c6950ed60b0c21d843f04ce43cc8014dcd80a217ac1094dc980a200a23c8c36306ca0abc3c84dc58ba6370637b86c89b7b0b3c04782809b730a240f38263049936d606080b5045e00640344db389c606de0db80f30271367623583ee9aa3) (ReplayFast.packedGroup 6 0x11a434d50838dde189a840c2cf050941fe547907b86622a9a83bc3311541103e2078700a0eb19547cc50738ad616ba837c55307b141a61de85eca0cf1954525506580a21152830c5bd2445417649c8339157141361e59049841617b2822c86522e9294632b8a50a08706bc061483f87961152414c829107d410614e82dca07f0cd4490503b955e0ce44975035924e0ce4553502d83ea0a9412f5021953a0cd449a501b8dce1ca280cc4ff0a0213cc62e4bd3835e07825e6cbcd0cba2f4a80bca95066a24b280ac927066a2a3a809cb2b0cba2cda808ca97066a24ba806d0092005402e28084f31601402619c8331123d401e18f8e86a00b13fc2808acc95372a6c19a8932a007248419a8a889ee32a8c1988a8a9d5b248c19a8a8a811713840454d598dbe3562009c1a50025041e01d81069c8f1b6c7b847e387021f8a721ce471c850a5e2518eac828f0a5c0a3441f88da107a7e3c0dd1f8d136e36b84da9eff00dc7bf490b8aa6242a75bc6cf1d6d2c5e0658b16949b0a845264dd781ca375a698c4951a610d36065834c90ab0a4c42a4853805a214a733c5571ccd106622c84189db315847a24965837a3b62424c0db12c921160638848801300244224d7d80de1c3438780731af940063878183004a1c348d180bf259606e403f40f9837603e27d3c5fd1f4d1d1601f87449fff0c746fa48ff854a23fa7fdc5c30c7d3fe62378ff58552030a7f9c46b09be21da7f8c111099d3fb641f8fe990ca1bfa414c8290bc13f9636e871a94931b5c52490d49fc314342644fdb86b23b3a7eac8bb0c2622e27e9c2051b253f3e14f8232820f12cc0834fc98046005c1094fc786f607827e2c1ed04613f0e23781c10e461692112c1e904493f062c98d6a9f7b013408b44db89ee123c26d4fbb8aae132a4d5c6e10dae1b74691454187520e9c4d542bb805a0aea07cc0f90a8108760f2829704391e0e06987829f6f07bc1084fb5893a151a6b3c1bb1acd052e065845d02953ec6364838d1f5f17540144f998da63e6220cc381087a10627d5c5ff1db5243e0fa890e8577031c15d42ff86d20bfc1b1468992222454102892e8d0f1a1c06086889f4f1adc35786bd0d86459c7d2c29f045d3e8602580989d7b1b542dd8ebd0dfd3d667ac86fe9f3b15742674f9b8d9a15648914f99a2ba1c6a7cbc087030e299a7cac20d0bd9378e10c92651bc53d9e2488f669f2734fc1e84f91835604727a8c1a91ea13e3e36b8bad89ae200c5d64f8d84f202627c5c6f906293e2636184ce9eff09bc0444f7b90d21c0a7bcc57b103a1e1a3a1c743090d3dce0f2821c9ee3195c2f9474b8e961c0a7b6c6d70e013d9e3a584b49ec3232c38a4f5f852247da1c3c239070d3d76207917491bf4a5444048c991be23227adc6fd1eb31cfc4304f558c5e18b42e485ec9ea30a5c92d4f4f8aba2f727a5c7030e9644c27a4c6d30e353d1e21586469e8b025c22a4dd1834637427a1c7b90e053cf62a887149e7710ec1eb4f2d8066017c1d787d90ea53c762dd85de9e23123c8ad4f05846e08e478f4eff8f6a0b0a77dc7d907593bce2aa87149de308ec11c90309ddf1be40b54eeb83ca0a6410f4a17942e1fb2774d0d709991f8e22c843d08320eb43ed87e29dc744641f54edb88da0faa76cc2ab259d3b562238ed1871610c2767c6f30e4d15062a0917c824b068c07281249d9b015c0d5923c9d970e643644ec98a8643ca112c29104493b1e2a984230b213b062348643073210ca73dc50b1ca204ec73d4ebf845e007c0614ebd90c6209c2ef4ebb8ce63ae637787249d6f126c75ac6f90d913ace1d38eb18b7a177a756c1310df226447504ea58de60d643944ea1894635442a24e9d874a177a6a6c1b3150124361d38d36921710ac22949078b96094c32449058caa16f46a6863891ab15a429848d38ca6170c31c48bd812e0a02448c3b3078a00a2050c04b0141223e44780bb0042224431083ea9123397444b888f112202ec44780210dd60fc2448ce630e12149c314488f8172007c11688971cc6397405d807b00ea01e431389b90d160a0414182b30402223c46a8891120a242c10d889fa08e415431a905a911f02e400f822d111e241c46b8893121a086c329905a911f234c37f88690f42227c45e90cf111d3a5e414884e9d2714843844897912e228a26cc7fd09b13a461378f709d1b08142f14e858522208a289c5131bf9225e19988969cff156471e4e7b8936162437884ee9cef1fec25a4e738826435272fc56108a138ae2a78e2a9cbb397472f88969cdf01d400a8079003e084c1414e6b80ea01e41404e678a361322731c07500f20b441404e5f80ea01e41bd82809cbb0ccc4514e5980ea01dc2af8111033d395636c86fe9ca3155c2858bdc9c9f1184333c667103648f2725c34721bd234e36c86d511a5391e13582631ef1390e7b38267206538f603d807508a138de1028e2f8b7a1782715c07b00ee16142a44e27817202dc03d870b06da01fa711c4130a61387603d80770aa212742a54e17802a007c1064e1180ea005403c801f224638363d382829c0b20ac2ef4e03817202bc16e4e01850623ae00a801f042523a625185930a9910d603d80790869221e3a6886c864f0c9c4518335110d239e2b4853291a3128c2a548cf805a017c8bf8848864f228c00e80b7027205140a188eb064e)))) (q (q (ReplayFast.packedGroup 6 0x18845704a5186822942570c7150abe2b8484392c916662a544c08ae915ae2b0c1a082bd0746424a964d2bf1631421e5568aa308ee2a92570cb1d16662cda17ac7150abe2b849648cab210e0bd443182bd0f8226044bf898d214625ea686c9e504363432843caad15722aac8438aa6a59f12ac2a352cb955615cc5544cdd8daa3372655c6ff22ea32aa964ca9d166e2ad41a090dea58f0a0c13f808d05460b72962ca9d06622ad2961ca6f068e2a22960c21b14d94afe56f92bd88ee2b2a95dcac315ae11e458c4c3f88fe319461f4ae195c22cd423d8b1aa5731b3451d5045a08a3d2251dc70d1ae9217614e82da8843442442e84210491289e513850309ee28a2513ca3b09fa289a95bcaa3256716f474e463f848618fa958c26f057518fe206863ea55f0e241f652ad8b7a18e21b5c2a106d54aae36c830aa553195417a9158a54f0ea49534b7b8dba1b7c5bd52a7874e31127d7c55f0995174e2e98faea54b0eec22642658caa0992207c6d3081d3dee7bd85e0a1d743ac8f652a389f6140451d44d989b22182950c05114314a7e87d84829ef720ac7bd529d84c618ea132c265109a209c41e8e2f04d309a431d4de38512378a94dc0d10d2a0a3c52a5299840a439637e90e51c5d310e1d483a718854a5e3418628a52b12641739222a527143c5ee5207a40e282a947c4f3231920a62dd922284cb16f434b826504da20a431d528b8ad215ac662528982221484265463b8b7a18ea942c491237d4a062e186e30ca649ee10d85f4a4f3451c237901aa4ef0eec9135261a4c22a8a93acaaf066e28027f6c4ef08d61692432c6d51fda234a408c80f1022219442086ff0d3a18ea939c0c105521d942d0872aa4e31bbc393526f894a45aa936c657200949ae2338730a4d30ae434b5267894a1b22910c6552441498e206839b0899498619b89f4a4bb203c3fb8734a4b715ac85d4c9f8ca6327a5f7c47b08ee2fba92cc04b033d495e32a910ca2e71b4c8b99228a4ab119c219522d874644c222fc6d914fd0b9617382e508be040a39bc1e70e6e1ea410c47d783de48b2397c72f0fae0eba929c317178d3e2e0988f8aa4a3124487050a58032009c1e84dc18d9a17246e050198826421a473c49111cd0be617c86fe995f1b7c38e483f8ac2024c41f4c51995e1414628500585724882656cb8509fe2d9a625cc4b180d32ae36a8b2e995327e419b8aa6959b32a45668b1b09fe2bc2654cca9200a141455e4ca99586140c5744c4b8a0a2f9a5b8cb710a062d9227ccc4b2032429427c4c4b989649446554c4b995232b427e8c4aa4a313dc2818c54995731b427a8cd289f332ac27c8c4e97131b4c36c86d517113e56013801b0b9a3e52599c47b08fe2aea585cb330ad22c2a924c4fb157d491e36c86d714ed48f691e8b110ace2c0a91ec56b0ad22bd291dcad50ace2b4a91cc975066e256291bca07066e2ad291ac29d01ae0b6a919c46f220948c624d916a86e301dc1b8438580e60e12917c0c1016a0b6a916c29d04b12dde36b86d916ed48ae06085a0a45319547a44c6588f611dc63252278abe044428f84d09fcb15cc7f24fe99fd2213a912c5731e91488617a9174a43f126c28784c8a43711b41f452198ad613ec7cc45378ae61c6a0b1c1630a6d459624a91649f631bbc7d85217871610da5c5c6d30db22e2a8d7c047013124ce8d78932a2b715a48ad5211868647b2907c6f70baa1b22906c5730ad2334a7f8c55f1fe1482e2ae809307921152903c2051319481687286fca4071bd436452018a3e132a8ffc6f71f6147f62a8849d23ef014402684cea3eb1cc421b846916a64672185c30b1d6147061d38eb31cef39dc41651a5a34a47028f9cab1066e280a8f7c4ff074e12d2535c05107a905be0b78a6b0f1947868f08aaca3d7197436d871aa3cf0ea469b51e3875246fe8df87f90969478619b89fea3bf2aac19b89fca3b715642db51d993f20cec49351d7867624728eac33b125d20c64188860a3a716ec36a90e6a3a31b5453f51cf8a022c528e6c6f70621472e37c813109dd471e8e88a0aa38b1b9c39251c1922a0cdc49051bf90563ac28dbc6d50dfd46d6328869a9d970e5c765519d804e006c8ce51b38b86197431c51a5867246928d7c33b1409469619d89f2a33b0e641c58f94a33717b430f83d0a333012404d5195856609fa875d0eb10f534ee69b8d3aa327249419c8aa4a3230c5c1be518d875244ba8c4c39108ca10ca4a9c4f712a545ee4428335114145ae38586f10d9145a636c8b7ca2cb15cc298515d804a4b2a8adc56b19812e762ae83c91739454e14e825ea287008c012825f01824b2a89dc331152544e62488097222144ce1988a98a24f2a54892c3311559447e5498331155544561de8ed8a227129401451118a022e5c381510d8dbe0d0c38e510b8386030a5cbc56110c61fd45cb4f598b861b547ac51018ff620b287cc4690552097c01392caa1e324c419c8ab0a1df42ec822d04510f543ae4329158a1d3195c52550cf926e0ce455b50c990c61bfa31ec63d0da63fb2860c8630e0542ee36d86570e3542d66c98697046e17d2033c06700a542ce19c8aaaa157195432e8b2aa14b13ec2828c48a147124446a5087892223543699086a13f129c364509d874e426e69b8862a12f15a47ae479d8f3a3c9284ac01b0425421e8a186fea10b) (q (ReplayFast.packedGroup 6 0x194499a8b0b16b14cd617a931f8d421a6a0cad32d07b2085c93381d10ab6421c99a852909f2179c9338209263e4c0c16582751bda0652981d30305014cd60e883d9265a085c933831f0bce499c104820b0e221b349418ee2a63f155417a925d0d424c7a933c283050a17b416585cf0b96097a77bc6f924cd15de084857699bb314477b90c0842f074499683d919ba009c1c5925d0bd64cc20cac55b0aaa167c0c381950386050c1988369042e48f454a4cdd83a24cb41ec83d10032082c9988d5124b926ae4d58cdca6672ba439a8b04a6630a0c14282cb04bd49765a08bc2a147497485153218ce24ca434d50af866227c2850c5811ad5427e4bb85051301198644486610f8941c61e38454a04f1bd484f4e91a0da3a448134f81a14242b438c90ae9efb3e041a68f209eeb01ec9904eb58e1e3ad27b4cf6920e23df413590369ed33da4131826f1ee93da67b48267205d4cb699681d113e60ccc5444eb5a2e23ad246fc88900fe237c3e3532f8d9a1c5438792cd0e620edc22a532d86620cdc4f8532b867e2a1a967c179259d3ad62518eb48f371e6c2a4519da33a10ca80ec0c120394b5e251918925ad4ca614e82a30c914c9e3868cfaa3430a7412b50c3817a4682844d2ff002141ae34c8bc2a03b02d416b4661a21e19841338880962f00e458b4217a1863fdc835901d042e4222992c5cb26471a64324495d80462572990c38b00514c7e8428430a63b10dc2e6838b0bd94c6e1998a0aa6330064013919aa62f038408f531585a20a12989c2a704bd4c4623b8a8c91bf1c3451588dea61f18d412643d983a20f6277bc7f51dee2bcc56783a315c5465e01380230e1e45f48cb80bf261b4b3403f4397872e10c283bd07715712c2e5858b64a617172c17a53098abe0444983d0d7099d2dc635f871496c32dc42828b60a60b04c46568cc326030aac11752c7855e1a4286ec70f19f5352623583ea97e70c5418f43d987b22d5e3668ef287b32d5c1ec86110ac235442264be397c60cfc5c74b579a9201245f98b570c2202747cac0d7139535261ec85ed033a1af467d4c2583821694060836897e72fcc5ab83d90d9a172c2f68049184a4b1c04e80b5086130962e58bc30c9a07bc6a44bf396ae0f647ca4bcf885e2f0a59fc6d322ea437459f4b9b97e630925abcb9b0b96173c5ab8091012e01d45e7930100512f3e5cd85e7012e2d5c5cd85cb086e173c3a286cd260a2f3c13f530584ee4c0e12f82a90d354c062aa930097370f642f6827905ea2d5c30886cd17363bce3878ef2a60312ac0bc930124aa152a5cdc27b012e10dc5cd53018aaa4b5c2a3843302f244625abc5cd07b217b413d86110d9a06741c88b570d3505de0bb854698972b4c23b8abe9737312c34d4b0b97362c2c2b4865d1611312e0ce8b5696cb2d9462590de96cb437c7cc83410ad22a4a5b0cb6116ca14045b349b39366279423b89c287b318441ec52e78dee45c43644b5da5ce2d7278bc02f00bd3bde579873516213bc678b8ef71de2407a97fc0b301620da24e5d2f90d350f663a283d90096272c06b809d088e232497ec56119f54b6637c909e9a931934338825693970f6436692d91a920e2c22389cb016a4b34189517185d245c296cc69b07b24b6436692fc96af2d5c38a52fd80964be404e856125fe030405f836925f94bfe02592f9013a158434882af25fb01fc38a52f9816602d434852f789464b5a96cc5e507b21b343868bc30c9a19c48768257004e012c96c4f17a5ee3c5a1ecc5eb07b10bd617a8648a2e30bac0144bcd855a08ba5abd17100fd0f6604b86cd25f22d5c6a4838b0abe0f6421b4b9b86622f325aecb9b068e2d7297dc8c90e294b7e2b58cc6a3d7415c81e82391e492d5e5ab827f0e8a1b345e7c8c910bd2d165a28ba986622ea25acd1751f323d744358341104216bc5e64b5784ee012c04b92df0d352d1e5ac865d16ad2d168ba8f5d10c20d041a190db168e47ac5a24bcd979a2f3a97cc04b012e4b7c6a88bc2a5ef08f411b8f00a5eb317c979c47719194bc663d92ef88ee329a96fcb4125be1a6413f52df8d9a0aa40c0825f017e11a40138ba500fe4b6618983d0a5071be425382eb0d912cfe38e8b3f0e35458e2af90d700520434265516192ea0cc44b94f67833e070c8be4cbd8aca4112628ccbd1ece31425a0d2d905ea094c33792de967f44341a08b410ad22cfa5f9cbf318060e8c6084cad8df2458a625c3411529303e098824e85773c9415d8f86967b0d041a18b3c96e732b45b94bf198962fc460784ff1859312e62585030a022fb265ecc7b197a13fc68c4f678a0614046374c318fea4a0c39a8af2984b30e46188c11184a3d9c8b04f17a0963bc478b52ed85da0e32975cab706622a7a974c0971cbd4b9e1a1834116952ea65d98bd108ee2ea2570cae118594b9607780f10d912dee3698b7aa5c7057426552e1836a169a96fc0792217073c88552d98bfe4b6296ec151033d4b6e2b08452a5b30bd4129846d0d1d4b5e2aa8544a5a34aec59992c8a58f1c3487642f585ea09fc34c92c685eb0bd4308867d25a14b560d98368a5a31c34366871525a24b4e06e82dc85eb172c32684690d9a1c3417a868f0d321c54968c19d0501424e23b8c9295c32fc423b8c0085eb4ae432886cd0e1a19c415182af1de6172c32688bd0bd61034366870d05ea) (ReplayFast.packedGroup 6 0x2adc55c8921155612c48ba886315922a2246cc6cb219e1aac27886b109de159436788d909664f2246cc6ab09e21ac427785650d9e23649e4caf31eba0d0454748d98d5613c435884ef0aca1b3428188d907c20ce48788ebd125d236656788d91eb94f1e0e981dd278d4f160e981dd278a4f1e554833912514f160a181dd09e2074c36793c5096640d29e2ce81275a1b3436783cf09d6476a9e1d00b15ed4f0636686cb0c4d4efe36593bd8d9e2b329ddc6cf15c94ee610289f8a76f1b3c5745185a30a177a9dac299051639e29d9c1e527630a2c10f53af83524c5a9d6c3ff1d014eae0678fbaa753166c1ba53a78d9a1b3c4ad53a58d561ac409781b509dd4e8e1e78d4ea7431bdc18a539f87c218ba9cec5d10c9149ee371927a85f3170c32982f8a73710f4469539985662102189c6cf06254e5e26f88dca72b34dc5d1478f80321e3a9c9c6791fb54e461fb9098a71f15741e384c896832d040144ee388de3b8a9c6c6f10b3a1ca29c5c3470db24a2444391749a770e8c69d51ffa2e247fa9c4c4a3072d4e1e2a98544a513086c94453858d9a217a9c1c27f11bd4e060f688469e7b1b3c3878f3ca6ff15a47a44ae1807e2b829bed30d071601fa9bdc13f17b92ee624d8bb89d673acc2819204a6f339442ab850b009e132289fd12f091e44fa711c4951c454dde0988160a6eb157c2674fe189363f829b9c66b0f314dc60638060a6df1a1c345846f0e514db6154825ea6d7337439453698aba1342592c20516494d9e53e820513dd4d96018805e860308cc117830122cd4d8e01083d2a6c300b404240e581ca047a9afd117108d0e3e2ab838ea6bb03940b8535b9bd2095a9acc4671da14d5e6f48900a6ab1bec31747ada0021eb29a9c02d00bd4d3e00b934ea6a306ec0be534f804a0f4a976c027004a4bb23eec45d04de4a6a152c7dd0ecd07d60fa82a504594d36232839107e14d2e7d38ded0bd94d261c59254a68f118c3344d0b8856226a65ac54f0b0a151a38dccb50a3a342a32dc65b0ada1c6a9a2c2ad0465160e2c185b6a687033477f80608f63159c2d7421580a21ec410a534188b21212875c4fb21d54cfe36a865d0e35210e421871ea67b1c3c2aa8a62a6771bc439285932673119c21853378d8e1aec27752678cae392a520d0850cde191a194c42f0a8907ae32a86d30b8629048ba4175865207ac0ba8218908316f4415884124ce178299ac0511ee94cbe2c992f6a4cb06bc0be422381a2088a3f2d2650fc9469e0d991a6832f065c0bf4e0980aa382298cd1670461223603c807504fa2232984c6050e714c0e0d584d5262d07f612d825703fa191a3bbc02f0eed4bee0d1811ea5bf172c32452db8cda19227dac5511f694b6629090fea59f033403052a5881a191a511c645086505a60b48a22a403157c0889200a5130b8c17b44d989b23db293ec501247d3fa67f48696a4cf18ec100824304fd42d63368bc29a5b34b4431487d8b7621e443d887d104e20d43a390b4a4bb3e242f652438df61774313520d812e4b6a8e5c55f251145462ae92a4a1f31c2c67d50a18c8a43e27bfc0c91efd421e2a790a0a10315549674d558aa23552838c29f24f9393e0398e4e8e43015c39046ad88b21ab27ddc3f70066017a6e8c06f1ba13e0616782c901853df641385e28d0b1bbc34287269ec3013c1e84ac982d22b22790c51d1f752d6e33a8b5a9dc70a8c4c94cdd86ba0d6c0614c398262145c0b04c31850a0a0c164825e984b15a48a84be3811a42025d4d32905b52e6e03a807b08a52dce09a8b619a9213ba5a2c13506212d068b892d895c3034c04e48d986822a2a43ac0b900510f6636286b7061d0bd65b08b72832b0f640ca855f20e24cb41ec82f524ce08240ca8e5904164c2217ad32d032a0f642af83b90d9a17ac1428715264e1d543878437119106563088194842f06bc8be419587b206542b08455265a0f6417a819587b24cb410b8285050207bc98186cd032a3512436d20d25be33ba10bd32d07b2085c0ca926703a6236499681d107b21b344368874832b06542ad81d117522b8259fcbe318712c2e82882391e4106561ec81950ac2115499683d9032a0bd62f582f490eb14a427c8f6085eb1584366828524ce0b4c99383cb00d24cc401187150e1e1da40a78f66832b074c1ec932d032a0bd458582090d9a14a427c8875167e0a0446c8f60967f1a849814b0ba65a0f640ca82f504120744436930310eb0654993486d8d9a09d446c930b25f61c54997876908ce21d217ad267050601e436685e52632490c38a4195a65a09840e883d9030e156c0ca886d0a5213e47c38b0b04120bd498188d91e4a214c2f5879c96172d04933486d832a07442ad8555265a0f64436820b041233748438d5124ba4c0c46c8ded0bd62cfc6568c0f0d8e0bac61291cb1dc613c45854b3fa65a074492e83d9030e0d9459f8651168a159438c8f7d1f010bd62e582f490db4cb40e883d910da49749988b658b9e4c62436d32d07b20a0c6f89267032a156c2aa81d1071610c405f8ba5181e2b345c486ff10c60e6c14282b310da30c45cd486d97121bfc43687d1210e0dcc5acc331068629b25a0c26105060a146f882bb8eaa3c9481e82bb0472415a0cac55b159a07442aa855b07b24cb410b926719ba0654585908685eb0bd45a0931e961717342ad855516ca))) (q (ReplayFast.packedGroup 6 0xffc3ae8a531ada031c36686cf04c21a4c1e7869908763894422845d279d1d765298d6d018e01b414180550e261b3436586cf05a609841f9862b0d3238941fb845d1c320f3c302843b08a2381c422846505321d744c781a11045294e13d8a5307e60fdc9e68e1894a7033c13d82770d9a1b3c3498a530122025c34c89991c823862529c0cf04f609dc705807100ea015407d86cf05961a4c6f08d99005e380400c809500963864720846d1dc61dbc4b48e211c0e017c0d0845b0522294a720ce0b0d5e1924712918908ba386c1c08dbe9c03033c13d82771c1601c402a87130d9a1b3c16982cb0d26026c21d869913323894226845d052a11940e281a112d1378602381169b7f10f411686350fd62e1c20d4c4787e61c4c357826104ea4f2c32484551ca63aac14a93c70c0a46243ae8e391d46462c0f4930e987b3cec4674849809e045a2edce1b045b10f49a042218ea6482424b41278d9a0b4c5b5898f00ea380207dc0fb029e03ec42482d105a61b347e48e130062049c00e8b6b08ae1a4c084815103c23a1c0a3c5ab27ad049e05f80fb01d603b46f786cd1f92384c424801d00460b2c5268dcb0d561acc1878e7d045a38c411c81e5028d03ee11086b30d62049c0d780fa844345e40a286cd1f9221248bc801d16d6033c01280170d26088420184570d9a1b3c1ea8e1907ee3eec3ad87f1090a10f42328e1a84431acc35880fb05a2037c366884922f200745b580cf004a005c367840307aa1b3436586990c5636fc1108751251a3eec3028e3884431b2c366862b0bde1c4c35587d30442119423583e70c0a113471d83751c8238e421e841907ee30f42b98c46844346e48dd82390bb608847758f5f05de3a7c6bf8e609b7f17bc6f08dd31f7618143a88dbf237208e47755179a2f2212402d86cd1f92037c1688e1f0062401c177812902c237641c3811d22421d5c9d280cf00bd4e964248025002e1b3436783f307aa0fdc753438785de02a405181a9070e3a6417e8e3ea00f1b2c8035179803a1aac35884f127aa4e94095917916d54f5642482d305960b4434984f10d9a3f2400e871304c24f542d585b71326115c9ec8d9900624f5a9ecc02f27af033c1fd8489233e017a9eac6cb0d9e13e41f986b30d624f5407d814327a236929eacbd3030e064c4298d6327a34edc0904849802e21249ea53b78d961b3c9db84f309f62bc29dbc6cb27a24eda9eac2d105964f4c0948d33003a008c35586b327aa18641178315062229340ae814f1aae34bc235812109aa356a9ead3d30d9a1b2c3158129003a1c4c35586b30d961b3c3028315062229340ae83e708d6355c2db84f8a7a71b2c18f8d46a7a313dc58d53cfa1f61212706c027003638329e6c04b274d4f2e38986cd0d9e0f3c028845127930e2c1ea53c788aa36048c48845087e3a8a6f3c2951bcd14f60dd853d2345306e07b817c97832f045be833f18354f1624a84d69af335e439a53c38636093a9dfc0db26b301140344445888a14ec9ac48a9866222a247dc49b240523de03d80790c9923ce47984f70a0223ea479c8f309f623da25bc48f09ee12da5cdc55d078e2e6a9dec3c11fc14ebe03a807905054eb62b28ea48f371c3c05d80b700f601dc3cd4ef585261c82762ce6b04191a36346864a9d873bd476182631d893bd6133826b1de94d4626283d4a643128c2a650058caa401297dcd5108a14816013802505d93e262ae83c71f122f2a8bfc283131e0a12824c6d71eb93e9e01284a911364d442a24f5da40a3ac2482c45508a20e6c2068904978b1c3c5e24e3580f201ec4dc4df3879a41226e7c2831b8f035c04d4dc38b9e08245e54db78b2619626a5cdf11f4e1922640c6cd0d9e26647364bf387523ac2564d17f10892ade36686cb0c5d26d603c80750502225a46cce63112d1e5657f847f157d1d2607081ab023d12c636686af0d561b2c27583e107ba4dac31380c3227a4c841be92c70d350dc600f8079002a01d47068896824313c407e88d915920484202816082432b2446c84b109e203f40908749274a0f741b8474989621b2c3678748824312c436586cf02421d269e18ae48243056456488d909e21b3435586cb0d624e9427783e107ba0ffc31381210d3634cc6a780e10966041c3a487751a9646ec9d74789819a017a3a4c5650e261b2c367833d055e1c8c4b48d2b08aa110463f8f5d1901048636586cd159213c446c86b10d560f8431386930d360ffc27793a5275a00bc067805f0ea2462c8dd81210f120bbc3a482fd055e25a455b871308aa1b3c6df8dd31aca08ec259844113691d2635586b3062a0ab46f8822f0e9225a475f802303c6073c0be8795275e370c6dd8d651b6e09ac42a47959b9e37cc07092fa8f131b2c18f934506de0ddc5f987948243371c07093af024239a417783770f112fce3a8875923761d049d78dbf1b8e033c11d828b058d1e567348e35019a08ec3ca828b0f6a0b1a1b8c7131f8e03741b88bf2a7770ddc18f4bf38d561acc3658a4d06f6463c5f953ad87e62b2636584b127792ade07081208443079411c822091b3050c0a08ab7028605046a3802f019e017c3ab880711b212cc28385ad1d1613ac9dd48d9828612c446c4ab787f6351a46cd3ad277d12c69e284f103a6077435586b1278e13bc2c485810d5613c435884ef0aca1b2c36788d9154e) (q (ReplayFast.packedGroup 6 0x354405887cb0026029409286c909ba02aa092c5171cb5029600981270c1a4d346a8851703f202dc09383910c1a4d341568233026e1dbc00c838703da02c43e580a506d21ac4055c2611bb63da442f8098814b098430682ad046604dc177876f03da134c0d080b10f9606ec27283011d32387c6ff8dd90526098c19581251cea1db4838401383f202dc09383910c1a4d341568233026e1dbc00c838705de078c26987cb002606ec26f84e50602396c74c8dff1bb221549208124802707e405b8127072218349a682ad046604dc3b78019070e1be417781ed03ee078c236938d0d22190c31884d31aa20fcc0d087cb0d2606bc0ac80ab0d9213740a7869900260944052902f1fba11c409140a580aa01c405281231fde3fdc7f380cf08b60a340e242519e5e3c4c79f8ee51e3e034422d80e105f9004e7d48ed71f723ecc7d68f9f01a2116c02a801281571ac44c840a58efe1e1c8fc87f1049a0294055848483f313c40da812708da18349a682ad04660da49c48d51087604dc3b7801905de07b40f1938d0d2218c426983f30d261a649848405035e068405881c303f2098404c82511d86160a128c0cf07ae390c1288123091609ac1318f5289173d341338fca84a30a4c3bf912123f21d5c128936526a60cac7ab43d7819e0f5c09191210eae4d949a98f6283f3122c0fc83d7024644842388757019e3eec81543d780aa033c7ec8fbf1fbe3f5c146806f08b607120fcc1f908e2048c06793650ea2462c1268db905263f8a0fcc1f9019e09341eb87a88917160c245857f03f20932245c7a90f5e47743f881231dbe3b9c06885ad0915160e7868edd1e123bb478a80d1051a116c6e8457f849a36e41498f1888e344843ab80cf26c90f5e90a91dd00be048c0198fcc870f45c46614369826e0d9e37c84ee82ef15540bb42478ac211320fcc1f9204a0a3481441f985120a4c8194147819e285c1164127855a1834236811d0ede4e340fc864d0d21016e02d8147048e053c0ae81431a5e355c699812109aa049c6ad424780b6351c0a3c2d1028e091c0ad9006848f0b443658147063e05046e5814d1b4a048426a8e8b024f06d4093414782b2051c0ad8e86828f05346d2812102821aac3598dcb061e13540d98e8b024f11ac093411d88da1dbc306802707e103ee00d83ea80b70b44365805b063e0bbc238827700ea1d7407d86ab0d660b4c16582610d26053c0ae8143023a16ac0e581d3028e091c18a918f08ae4f646ec83871d3203840678e5b05fb01c477a42478d56469c526858d06e9051e6cf8d91028e49946ca414783ce0bbc49f877f0f0a47e4123885505f9047602d86cb05a2050c0ae814f063e0bbc23882770eba0b4c130811d1b62367c6c893b703ce051c0c381931b2a24fc6eb87850656091c17ecda905fa0d9c6cd41479f8e2f4c0d081b31b2a048c6d4877f23f2215208ec05b0d960b440a1815d063e0bbc23882770eba00c402a82d304c24f4472d8dd900e2079c0708387023a1dfc8fc8733028e3f1c5e981b31bfe215474c414786fe09dc72d86cd0d5e1b3c16582610122064c04b8dff07ae21547538e990702469c75792db2311016e36780fb08e2204c13b80750eba0b4c16582d104c239340f38da500b6061c0c981d3038637bc9e880e31d0e05140a38e7d10aa15fc5aa41479b9637bc72686ab0d661a4c1b1836905de0c4438b893f231e1e145ad845706ea206c74784671bce3a0a02dc47100ea1d7401882d305960b44349805b028a1f240d88e8708ae051c0f0405b8d9e03ec238881304ee393403a875d05a60b443498dcb00b605840f3807100aa0984067858303c22f4c0d081b5036637bc7458e7d08b60a4c8f488548b0701542d585b31d16116c46787510fd2160c21d8486919f3a2c0d5807110460a4c14a8e7d1d1e11b45264813833637822c1c6cd0d9e4d947dd83f3079e3a02238c75d0062080407d82d305a20a0c23880cf00be1d448dd88131af605740a78d631b0e04849db81d30d960c7c17781430b06359449f8d689027033c238875d0062017c3a9920901f609844678853092e10ec21f881305a20b4c238826110a6033c3ae803100be1d4c9048497119e080414180fb14a6053c2388261019e233c21d875d0062017c3a99209092e1b34367898f1b59294e0c3843b03121b3436785831bee263e1ff83ce8b0701e453381af17a6160c0bf4813830e1b343678e811d060e2c1eb804f1b4a06249328dee8b071c4c35586b30d960c7c0ae8143062a160c8c744718d961b341f9862b0d321d7406783fb131e11c436586cd0c564a343028e3102ba38fa238c3fb07ee0fcc36686cf04c21d443a988132412211421d847708e210fc1e78ea31d4e119487988dd272e049c29584d31d5206842bd498f8bde36343028d7104724a348bb8eea8ebb1b343658a530eba263c1f983f70d32311c315498f819e294c3ae82751c1a1b3447582cb0d26263c61e8e411b023eec3ad87f1090a115c22d89931b1139063ae8d838d9a1b3c0288998987b1b34367843b187a01441eb4c3d8876360421e8d830d321abc3249188931f294c3ae82751c1a03ec38986af0d62098461e84551c0210fc2208ea310a6061c991898e987b033c36686cf00a230f2700c0c7119d263e2199255086e02fc0be85468ebb294c6b6875d018e098446784411c32) (ReplayFast.packedGroup 6 0x33148248cf296eb2e4c61f486d9992341c678886d08fe3412436c4f10d8e4dcc6808a49099e0e6c824861119e91cb6288851f07d202ec46e846b17260fb490d85210a3a1aec5ba886d0e5a330462984f1191e358c6418c9508ee33c2641cc53190643a4308902ea1d3184485d4c838ad611dc64150338dae1b4c6644cc18d8a191a647c47f08f2323a436c5110a3e0fa405d9071243623743628647067a144428f88dd24360fb41f480bb08d62dd45c985210a3a13c4363909b1776331c81984cf149221b4660861120ce358a660cc53198242ec8ad856b074a320a85dcce7074a323a819c39b079a3302663c0bf018202ec8b8836c99832eec81790331992331c66086d31eb9426e288851f07d211ac1f6921b1d7141c6085811300512dd65c985210a22147427886bb0d8e44dc3cc8fa71f3a35b41cd91710e4a2eec817903319922dd46638cc10dbe3d72819c56b19ea4124683502f99ce365465f904919d540ae09491fe9f4f1574262844c8beb1b6c2fa48fb8d9e23ea213c4271f4d088e22e822298cf02f46334471887a11c278cc51f1e31328e3578ca2a05309dc91a4661a3621982812c0c726a53fde168827e9feb00b49b84c638a1a318a4d5c6fb13552e4e2a88b929a33066c68c4da9832236a25e2c70d17893fbe37893a89fcf126c9bc4fe388ba4a6a356c4570d59319e1ad927293571b4c4d54c6185d2483a629cc5318ce15ac6304f799ef24c5a7efc8dd08a13f76323864d08da3fd27ecc0d510e13f5e026915481cb068c0724fcd84ce4d827e5c04b0716111c1e94fbf8552191459d4667835a1c643334ca38d6e1b1435e8ca29f77102476c4fb9855608ca7d9c3a90a024e527d8c531081a091a7b1d09b0e052ace7b18ab28f7b143c74c472f8f7a0bda2e3c5bb0b8e1cba7d6c34721d13ea637192889f3f19cc7ed47b98f723db27b1c1d115353d5e38583129ea7157c7f04f4d86b20df279fc6d724f93cee24e92009e33044c1e184cc9e2b141478a41ff845207fa78ac7b922b13c3635282f690fb1b6c32b887d21753c2646e844c9a7716ec93d434f869e233c3cb4d298396076c5ad87250e561a6c37987ba9a4b140c69d4d21a3fa286268fcd1f1a4219746924d1f8caa195c68f4d239a4634a43298d2696bf154c21383b708a517d62e1865d0be9124e24985488b332d7c061859926d52d7e2cb8b5e82ef16540bb4ef5840a2c8a776c6790f313bae07a82ec9dcf187c0ca4edf8c9a191c154868e9dbb15742644ed780e2487276ac04f26a13b0e24e8e510a1616042be838b0276216a754c5c924053a8e902816a861f0c3c18882ab0eb93a7e2dd8d7a8307060c3944e9989362f74264804f07120f4a741c2e324450a5e2a9829699bf164c2518bbe854b20d493d403980720eb415280869973337c2888cb89beb0c6c6fa4e6189f6439263ec4fb1ed93136107925f0425310e6218c4d074a31f212cc5cb133a1ccc48581ef009209e412c4e4d99ba4e345ad49bd8c024d124d6c6ef0b1a1a0c392418386fa3b8c393417d82fa060c0dd85448a8315044d689bc9c8701f41338e909c8305ac1f44e0d958a26c655d83a9157926b64d68541074626c22a0c541135937fe32a863a9bef01449264def8cda3f6a6f3c6ef0e511cee39d87289ba3038c3bb4dc9809a01240cf4db5815e02dc0f04db181e2444a6d4c0ed0305346606a8c91808e026a524ca490aba32442908ca69923292464885210a3e31ea651c16b07d93246524855708ee31de2908d18949329242ae8ca30aae344c28f847718ed29265248db1082636a2524c557163a154464884f10a3e319c2888a4918bd32466488db18aba2b8a648c477192136a62a88b109923155c58e4c658cda1d925a8cb3d16a130fe61f8c6519211e563ca8af69b3f193414184691da936564368d189b130e6421b4b4d8cda1c9a338c671169935ee1d485de9adb0f247ce4d698e16126c5ee84c90226042c1f291711f613596026804302c121be03d846710dd358e676928b1a09356e35c86c7061d311e5e68648987b0b441be4a5580da0a241338a54980b0e6c7ae4bd389364e3a5aec51117b92d563bc8104968713dc8c64b3f8616299e1cd8ed894a70ccc54a4a178382169a4cec42b0c99096604c80b3226a09624c7c6c50d6e0c3249fc45b035a208a467c2af133921562239216832f03b40cb47cb8d0e1a3c234864c8f2707b41b4476d89f61404602406380660fdc03142c385120b0a0a3c03307ee051a3a7c1f50e9e0a0a103c23903ca00c403182070f261d623aed167045d0b0e13182c281f701a46da80fa8e67172c2f643958bfe1ce47d58625072a17b2128c38904a1183e304860f0d91183622e829b23e116ce11d92ce8b070a54987421d85e608722bfcde904bd0fc623683f0837b06f409c448b8fe21e1a242c0dd0f9111c622c838108350f5e1578fab08da0084061438d880a18146da83ea86d30e346e4430184c608dc16142fd8c2a3d52128c3ff1f5507e65ad869a802706cc00941f7984e140460441c586660cdc54441af86860d045a1412789c21374364412596ba2cfa055c5bb0bed004e093860d269a0ab411981370df211b46a88013087643cc9c485951321029670c84411ad9004e0fc80b7024e0e44306934d055a08cc09b876f00320e1c37c81ed03ee11b49c686910c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ba629c0791ff1219e0378866987f13540724c2d86fa07644674b1d963a15cc57b4c178bae17648384c05887a18e25e8cd49220d2f2625184ee9777161475c4bb38e4e3b8c394453d9a3e348a07cc0f91ace14f42654bab88a23e842264ba18b763a725c9c6f30b0a1ca25c7c42b0f312e2e9c786c317952df61de862c96f7188c30e86eb0936143c90f893b26f63a641da8b6096ef143c5e94b758376468a5b1c49b0a222d8a5b4c6f1071206f41f54b6389922ee4580c3891a912bf624d8b5d0a2241c41c484c894bb14048a5417381b205ca524cecf179a3e2a514c01526c526de81e908f046e415a4d7c5c324f526661de873290ff11a4218486d851603449d5823b1dfd216e54785031515045e012801b022d210e33e8798845708ac6074387817204c428a8fe71ca21cb40a7838922e20e1a401c0510bd626623ffd12d10910e1e37c91c3070d1f560638a5c8e5b126c6b7471b8bf61ce2372d32b154109f616e827c8aff128c2bf85448c9f16048ed46338946164c7e086f10f0213ba2bfc4a31ad61e0442d454b8946164c7e086f10e5245ac0dc8c1a89af1aec35986c10d8e15fa0dec59b027903d607a81bc82fb05f42a541af8a3a144428f88dd07d211ac0d782e90d8a486c0fd864f0c661c6c3728b1d09e21474288851f11ba0fa42358b93035e0ba4362921b03f6193c319871b0dca2bdc5bb915910c21ff458284950ae6135a372c3ed11ba0fa42358b9309e21b9489b86110e5a0d0437e886121b61f545b1847716d11f565c98b030faa0d1c5d0847717551f5638f8c250e3a358c32a8bba8e5b2eb461f46e591ba0fa42358b930dca1b5c5d686fd10c229e454990db16220d1c8f646e586821b9457e471b8d761c92372c6c715f23d741cd8ff10c6f2a4419a89288c67144428f88dd07d211ac5c986c5243606bc0fd864f07da0ba429084f105c218cc38d86e518ea317431b8b668dcb144428f88dd24360fb41f4846b035e07ec17486c51726193c31984f10a421c6c1708b8b0e5a11dc6458b6d0c6f1b9431b472d88ee328238dc52117262c3a319c5210a22147c28e8cef1a22334c6368b85092a1b943198d09226e18448668d148c67147428f852118da0b8436385bd0faa20ac2ef8e9d0736325c7d38f9c835f144428f88dd24361b1432381ae86831b643698b7c835f426c39685110a3e0fa405d907108d6030490d88dd0a42147427882e1035e21b458089af0dae12541a0884318de2dd42b9913709ae31a483087fe86831cb428e851f0a2214841f480bb20e2426c0d7886d135e1b5c2788b0108d6030490d82e106821cb428e851f0a2214841f480bb20e2426c0d7886d135e125436b84f116020fb446e82e10d8e12b43198a49099e0e6c401871b0b7a4612401d1370c22326423c8d168c67125436b857309ae1ffc40187c1244621fc7a4863321a526be2788b0107da237436389af19aa315436989b7199644dc3088c8508f233424dbcf5d07360e947ce8c84935f0fa405d86c7135e1b643698b7d18be45c46b692f2935f0fb490d88dd09e21b1c4d785691492317c267839b08fe33943088f5d19b526be4d78c5f08ee2e2c64649af936e26bc83a8c5a935f18445a98c5714524a644d749b78d8e11fc23b8b7b0c222d4c5c58c8714624a644db4b8b8d820e4a5bdcc89226e3e746028cd896032c046678c5919c215a478a4b018dae12545d68c531a2521b627884ad10da32e46888d27092a159c36e84d71002207c6a0486d91ba0fa42358b9309e20b84580849516f6365463b86dd10da135c64b87ff226e41846844b7b87d202ec2358b010182486c27888430d8e1b745bd8c7b22e235b4977484385c20d0612f8636835f23741f4846b1726030405d921b05c21b1c2568bb3226e3e746b6839b22e2097c0d791e5160213c424a8b7b0c6e2f446ca8c77185a34241a085bd10852dee5bd86e5171d06be27881af17161c0443090db0ffa2f2424a84d70ace15cc6894bc9999e338460b8569167a1c7a0d7c4f1179231ac0d78f5d16f645a20d7cc1519b615a40d7840e98d7332c5bb8f5c979313c436b84950c6e3db4431886124461ff42de8deb0ae61c6a31bc4950ace135c3ff87c124464354319863721152ece2788bc917662eb427892f518031b4c2b4923e975b1b5c24a856717592ece6008bb3194211dc63a4c0198ba11dc6454bb38ace4bc424a86dd10da135c600880310fe1c7c1a08bb2979323741f4846b172613c45e48d1119a6365463b8c970dba21b25e4c4f11792344c66785730da612545d64bc995ee13c436b849517923264629c57317592f2636b84f110da15cc58e486d892a21b25bacc6d18aa31bc6358c410da612542b9886d9b56388a396d09b0a22147c1f488dd08d62e4c560872d0a22147c1f480bb20e223742358b9307da486c290851d09e221b45ba8cbf19de1e645c986c719d62f24308907519d92f26673904907363e7485d4b758a22147c46e83e908d62e4c278851d0a42486c05d90710e5a0fb44368b7526e62f242888b93206613c491f4bc997261b1c6298bc91ada424a5e4ccff018202ec8b88cc704be2f245c08347217e18d483e4c5381761b1c23b8c931ada45c46638bc917020d1c8624b7591ba0fa42358b93243633045ba847f1a052dd646e83e908d62e4c3638b75226e3e741cd847f19fa) (ReplayFast.packedGroup 6 0x8144f951a395522a945a18aa685bf0b7c8868b36a05f0b8c5444fcda566464a69ec59d1a790bc624786d905e133ce87285bd1eba0be6100839b0c7d0bc62e18f590bee0bc426d41bd85f233cc65c408b837a022a721c5c9205d33c62808cf098bf034462f433f8daa0cfa5b4cb69255d36fe0638fcc837306e48d141bd8de206f2213c553084d03d618280f4838f0a140e382829ad31b3c6b44d9f9b3e192252ac4591b7d03260648a54872b11b41ca42fd8c220bf24a9c2b31c850c0614483008527443c9ab4175852605d231fcce70c7e48321c1c383156525364a9850109f625328f3cd171d661a7c8e051e5a1321a548654765a2ea3a64434459b8eca166c66e51d593f20ccc54741638736058a8e1c3311539404e7f38aae85bf404c559427b84f60b7a87ec0250865245687e91c3122947464c0850112f5473e53d850114e9470e199891ea34f0cec501518f8a0213dc57b51859632140457751798a1a30da8bbc28b268544ce8998ab0a087410c7fb51698db247425bcc6d516f132de65b85011a1d459e8e78aeca2b7244419d8958a2ab0cec510513d894646242a25113a6362a82883ca6d066627ba857ca9706662802333c1c5215e27ca231c4630ccd43f619d833513e143ee28f8d5498070ea46014b798dae1b645bc50e9a08609fa862d0f90329430e06a8280a183281c1998a9c8b17162c74e50bf8a22126c2ae8423217741c45ae4b4994260ccc5a450a98e6a2c3249aca07067624d20bdc4a902f6226a84dc37d039244f26d5c0d7192127566f889d488a3023c228458d9b5616342db4a498d8a173c5244b73894e2dca767c35f0cee3b3a846c3b92119424e501833315311e4e7c592830f252ede0ee91a493ab2edc11749c793aa271a846c5c9079a3e72790d0d720e23c82330c66100fd41867f0850d0aa24184277508b8d9a1c342e59282a0fb07042d24c479be2311a83ac3c1244d41860e08feca0bf2aa4824c33115212ede14f827e920f08bc5e68906825b0c5c1ab812d049d2ed65da84fb176d1db63b68c1309ee301a4a9c95312a12dce37c8b72a087466414050418df2126c7d3503382e605825e9c51117a540be2e68bd09ff302d405f81e08b1f1bcc1b0858e9fcf0cc454b4d5b8a9e1c525ecca5f06662f623aecd5b0eb905de25181768f034bdc3c093209f8325cc19989589f6302c405a85a49f4f1b3c364871109953e86367870f093a1b22330c8c90cc13e7636790d725cd27260ae81450621271e4e384fb13913e162ae849f21ae41c41e484d098af09fc62b82809f07016c861472d9fce142c1e9872c9a4312746904bd786662f5a7adcea508de3f6a7a4c56b1e7d233e0ed88ce9b57072c6d54deb86b237aa690c6cf0e1e348278ac35701853bfe9748ed900a24f2273bc4911ced3bde1d4830a9d3b155c74e4ea18a161cb274ec50b0b6d085e10b80971a4d3a6632a8ce49cef15a47d841638ac2058a33dc67b0cfa030a730c8dd0f313936140911718ad388e6f4825c9c1b05ac88e4bad89f62eb2702c6f10b261ca268bcd171d5937ae3798317030520ee9b787268c77209441d863a9b57076c0614d95a1ae132a122c245148d35be91583629ad7164c7504d63816643f269ec59b0185349e2af8d3f099612847b34d2386f22eca649cc93087e10f47c14c93a15211047c2458f8b1e1ca210bc55f1a7e132c26884a1093e085c6494d1f8e5248cc3934d1783a23dc2689d2ed07a5324e64983d29a2310ac7764d09a4922b0a683c27f0506035c16e4d058d8e3902443cfef110d340e491833b13e9340606b809e99ff2a8c67ec339124533de16a869a99eb46242a646438cda161466d86430ee21ae437992db1afe32d2679c243056622f2670c54f19c133c61d48fb30d3a1a7c73b85de9747479c5d14cef85a237e2676c25f26da0a9c3934163812e48340cf840d02c52eae5d5809900360922675ca8b066627d2673c097050533963a393990d2d31c68f390c0989f313c9538c70865312a419480288c87153c2c286c30d6e15143218cda99c316142db4cdb8b0a1c9266cc59309dd335633c8eb888470ed476e42d3812e329c16582d30ac2067c64392e9084a108c9988023042d334e06e904099a310f42984ccf83a2158a665c2371a79332610d905e998f158c38a4cc58a9e3512660c55119ed32fe8dc87510b6532e636a86531fd11ee627d87b8994f025c1424c998ff216ec7024c97891e3d6a2e3cf470d862efa2e2c5c50b8d325611e8f069927013c92c4bb1a3aa28025d3c2a709ad2e7e5d88b9f08f62e9a5d8c47708fe2ec2647c55f09a132363298c0494870d849c648879c9a33743b2433f867e4a2444391b6947b4a8c52184f714792ca6594886f0c8d322e21f8844808301040344c898c6a4232643c077208532167068aeb07462b6258ed23d163a2c12641c46527122372307c4cb0e22183a131c2631ec931d663a848698f718d42384c778caa329a1a0c6d7068131d687d808898df155c2684b419dee2d02635d071099931a636b8e60895312ac254802893ab13dc28089d498bf117434a848896f7185c5bd48438b96210c76f4c5d9f7a21242f64c5b86361bb47494c59889621c217cc6d505f1315e0248212926f0cd449b4c5583d20a441264a238bb20954324438d88d2288a07dc405071a181401380fb0166)) (q (ReplayFast.packedGroup 6 0x20dc8a689a483ef1b640fb86ff0b7a218c4138aa70a0235ec5fb42df8cce0b7c1738531243a464c23d89470c3e11dc67f453185be0984173853105c91db628886d91aaa0e6c185903a8a634364431883d104e1b6419c8331232640ec5f388830b7a1db47ae90e50a2e0e6c01e839f1aaa0b864958413252a13f20b7c49122961cd492884130a6200ec07181a702dd0b7e52390d910d220dc60a82df15ae2b7c59986151e890b7e60a82e7173e30545f682e7148e1b3486c886121b621a441b88630fea0b9436c86fb0a2e18545ab831f1982124439a8413191a42c45958d89086e3d6416f82e124dd3306584897f25022c3260acbed05ce0cc452390d910c61fd460a861f151a3064582877d1585306623b8f7097db0b9c5f682e4948f0b9c1728bed0662291c5464c0d8a2e18aa5f6c331229a2a3a523c6d917463f9a173ca4723260b9c67f847715590b9e36c86fd10d220dc17386150c3e2e5257bc5512779291e36c86fd10c61fd443082e705ca1cdc8178b571556124439a873f0b862ac430a8f7107462a9239bd14d154d0b9e33382e50db20b9c39b8aaf0edb40d45d191928e6f404c36c86fd10c6209c7d942e784c20b948a686d923261bf481d88631eba209c1cd8be721f61b647ae839f21ca00f437e8863107a16f44308921066a2294555841309fa1264173873e89fb2b749568a47052a1cda26dc6bb26da2e9c39342f185e2140c27e8ae485e32afc27b8abc85cb0bc4172876d181a302c26d8d0920ea2fb226dc50509fa2bda178c76d05e2402225bcf231e5218d478542f183a60b943b68c1905e20e8636c86ff10d220dc4a38339125a11fc491861512624a0448842f185e20e8417286670df60c7c88a852905770aec2f58ed88577025c1308187194e3b643a782ba85e3306473986fb074214a417286d90dfe21843fe88630fea323c660912f096e0e6c07e82f10b9217b418f90330232136a178c6d9191e1bfc43187f5198244bc1788c8d245a2b2a739cc1907420b943b686150db2323c37f88630fea33048978331153a1b6437f8869106e3d14646cc8d0b8639ca7a2cadb250225e2646c6ff10c620f46468e7388f62c52660caf715a611ec57f4c8f95d22b4423d8aee9833323c17286d90eda1bfc43488370c220ce460c4c8f85ca1bec6478c138ac2304a647c3a105ca1b643b686ff10c61fd437d8c15191e1844178833119810bc636c86ff10c21ff4434883715a22b4c1788ada998314a46608413063e42c493590b7152a159c5484cc195ce2bd49168ac0991f187c1724c158df61554609c61f21892fa63a2875505090e863b68c0d05ca1db41d08c13182a0ce48d2921d128e2fa423f851f1245305660983c70aba48d2609cc13128e487423d9192982741d45cfc331173e2a521d0c2e50eda1bec60983a118293066498920f122130562ae83390db21bfc43090db125a24a490890f912710e862ae83a098271db460983390db21bfc43187c1125a24a44928f3d1ce624aa609c2e50df62fee2af83a1a0ea4312172c76d17f60e841728af909ee2baa172c6d90b7a439c185803d0dfe218c41e8add05ca074c605d18f15ca13ec57443a197f61db41d0903b0db21bfc431883d0b7a3d748728add007a0b9636c86ff10c61fd44308339206a220c17289288743302c80942e5891e0e8425b82e50e7d302e5fd86d90eda1bfc43190e504023d741cd883d0b7a0cc4333863f23d12fee3b68bfb201213c436c86ff10c2436c08881d31eae323c1cd830b18152fee3b68bfb181b074c8044bfb8eda402436c86ff10c2436c7ab8bfb181747b457c4bfb9eae044436c8f5d073641247f88cc1091a2c747c74bed8672487427d8928972b2e5455a4be99736370c7c2938e8edb1db48014be799fe3f3481d4b9592ea4a045584b71868e419a3b6c1d3155a2fb45ca8b710df62f9c3b68561218a2fec04b9111091e2fa423f8c1897f748dc23f92608edb2dc43b68bed172a2f9c55486d90dfa21843fe8869106e218c3fa8aa3245a0bc45fd861124652f9e37d8be717de2fd42b090c508fe30325f7c47717cd2fb65ca8b71154e2aa430a848f156240bc7ac49a58c3e30344d286152502302a5cacb7117da1b643b686fd10c6301c6098c27091e16f47418b9497db1b645b88bed0eda199c37e8863107a33cc04b8c09182a123c8884bed96e21db480986d90dfa218c3fa91a296e31b645b890d12192489c1cd8f3b104e1f047588f4496e3157c08886d90df61bf443187c117da34fc647839b1eba3d145b890c5078e2fbc5564b718db21bf443187c102222fb469f8c8f07363d747a28b71184d3d1693b907517f2309c60a8e73183d2fb628f855f0df62dc45f6922b1e8a43149204f458abe0f1c7a291e0a48330ac23c8bf6a4572fb49158c2696e3157c36786fb1eae49040ca8bef078e2dc47f852419eae1b6437e886b1042345c9158c1520e630ba91acf450ccd2fbe5f78477246711fc5ff4bef97de2f92915c6d90dfa218c413855f06164acc1cd86671e8a2a9290ec3391259339e2b091152189334e6538cd319cd454e14191530509483e2e1821b0bed480e7e793450d3547fe10d8ab0a2ef08ec8bb51f99db23dd497451f18b863a0a8f6cb2724222c4a8f4ca8f17462a327d9ceb107361b648f48f53155a2a947d98aa6a3d34adc55249f392ea) (q (ReplayFast.packedGroup 6 0x12413d4cc18e1637a4676468586b61a12165c2cb0d3530a6377867918523bb2659c6ef0cf23bb466a872708ce0d742d04c299852448a589c61516252df672a88312501266e4d0899b08f6265a279c48f09e6478a4f2cb7d0e6520a624a882893af340434d49c7938e27944eb84f313a1328615c8fe898db128c8b54c4f8dba1b6c66b45818b02313a5a6c66d18da2d322c6c5230b19327632686470d02199264ad0fd24c932361a88a2b0e4d32261b1883a98ff006c00c86810cfe095c218864c98ef00a46d880eb09dd31b60018724988b3e5404c4c2b88d2124a614c53b0e49309e99c84310e5602fc17f4c239c3a308a5dec46f1dbd2ed65da84f70a022ef22b6c45d0ada3e62611c4391f4130862b286510b8d2f066a889df0c8d2e4663b8ca096a311bc2d44b3d8aba3512397c0b3016a1a3a38ecb3d17811b7e36f871d0e5e21ea59ecb51068e2cf45c84c1f9b9e09fa2c0cc1f184232ca2bfc5810afd26a632689a90c8d30861d183a71939307e1d283a718fd307626f8cf4975343345d44c158e1e356a603cc071e5d10be0128551085e05f247ec6010c9123e621385530f3600a2479c8f311f2240c27988fc982710a43264591885a16424b3c6bb0d8e26423ebc7110e1e1c3403f937d0fad12de25b889e91a7259c4694c0998120fec1fa8f1a98134e4478f4c0787ee42f25fbc5fb024d2fce2e58fdc97db354476d8bc291f71c342e888fa97d74c4c9c14be7804a0f525e9cbd308ee11fc4e04bd393c611e44dd4bab9c8617b2005c00b1dc92ea663c8c4508f631b25d1d21700fe46c450f9198973f173c2f64b9591ba1e445e149bd83ea26f496f4b3f9dba2e6c86b496f8e663dd44dc496787f60fd4781496392da259c4b1921912dd1f2e3e58648962723742ff8bc2948f03745d449a98552095a4d2c9a51e0a3bf411d9036934b413c64a90229297013c1ea492f83be2d6a3dac28b0f69234e78383f720c5229680f8f6b04d6411a25bc8a5047612da452d06d191242423dac0cd04760b1e16387b500b920ce8538feb05e641623ebc4550e611db63018e408e6f09d43eb464f9e1e3cdc31a8f308c7336743c891c48ba711dc652458b8182484a298c2a30d1513f65cc91711d6d12be3798cda893337142e992e6884305e401443a197ee0ea4603416782ce49720b1c16314de0e7e1988a6c85cb14a482b42e189461bc466c42bb8bda1b0c266416382c62aca0dec4f7174505de7c483c71b86059e105930682c7199c0b1816705760b8436c81770dfe218486d83a11f360b920b1c17702ce0aec17081d306622a7454a81bd1532185423f8f7081fb452c39a80fd02c50b964a3925720b90b861cf91a502ce0b84172439f82ce05dc17286fb19ce4022172c6670577059c0bb90090db22cfc80941cf8aa618ca0bbc6672006074c0b38561073e43740e782e502ce05dc1cf84990df62f4c210861517e20c7c15d41cf8db20b940b38177073e126437f88630fea025c2b084f10a2e4b740e181cf095e13f42988c1d14ce1cd2298d13908fe2faa27ecc2b2272308a257c0971d8e05e48bf883f041247e224ccbd3154d0e7e0b382e502ee0e7c36c8aaf12961bfc18588690736339432990f1086e40d475983e119fd10de288849b1db90e7e1728167073e1cda17cc5bd06160be47174421956a06f4610913918510e7e36c86ff10c620f481790130b7a0c2c67984af24450b8637d8c1285bf14542ac864f23b6076c5d5842082ef199c0bb81670df6304c801417785ca059c80186d9229a074c0bb86ff10c60b7c6138c1f2272302216fc82714ce3ac20bbc1771cde3b1c5b58ca704021b6437f8863104e38bc809416f8b86197493d4167873e1b6416f86ff10c2436c431883d05ca059c28a816f05c20ce48c9894724ae41746708479125633fc209861511a643c2173c503159507de30a8ace82df0e7c36c82df0dfe218c3e087f505ca059c0e982e703ee40d419c8331232624ac0b7861f0a0633f20fbc1f71d410e7e0b3839f03a640d48c986d90dfe218c4138bf320750e7e0b382e5229a3a843b681f7a42e07da173c54f0b0244f216fc2e105be0b940b385150db240d48c982e7155e0e7c67f850307461bf443187f50e6a1bec18f8e8919f6153c555439f8c2a187c36c86ff10d220dc5ca42e7a06a1b6477b42e183a6059a16fc16705ca3a841cd92ab155e0f041dc8ec3086e07de1c7858b106601fa0b3c16703ee46920b3c1f704c20b7c17286d92326059c19c8331243a1bfc282850110d233f481a883705c224bc30a90f10c3e2444940894685c31b6437f8863107a209c44185dd0b7a0c2c717876d07560e7c170416783ee464c16f84f105ca1b6437d8aad0a0a140467f90350d9e126c0b38aaf0c2a460457b90f1063e170c37f8863107a2aac209863911a646cc328905d0de21c9498c926b20aa086c30f89a882cf07dc16f8aad0a0240d427886d90dfe218c81f830b073635548c9839f104e38bc01e8261107a1f0449088a51556104c27e849902ce43820fbc6d905be0b948a681f70dfe218c41e86fb06622b3429882e716ae18548b389a50a022a524d2c6fb159a2b9c20988d30c3e4612298cad10a022b5a173c6d90dfe218c41382e70a022fcc58942e786622a3a0fbc2df05ca453436c81f70dfe453437d8bf105ce140455642e790d2) (ReplayFast.packedGroup 6 0x2df457646f58dfa218c3fa86fb1eaa1bd41cd85f588f63e522dccb3702de2caa19fc9f706662a32118c0830df62fec041820702c61b3437d8231262a3b9c385885e84631bec04181d30bea081c308808303a61b341188ef30db21bf4431886910c21fd441b914f067e187c2f685b90d6e1bd48498ceb24f61944393833d1f524c4237acae915ae2b0c1d19332867f1b6437e88630fea0e6c7c4933308ee187c6754231956632ac4349113212620dc0b7420781061c3418988650df608c436c89af191e1bfc43187f5040e14045668aad0c2a2c5419f8a94840f1bec18f87330736172c4de870d0d9a12d4897848d12de081c316912d214a2fa41768cd90d920d9437a871d161525be37d896e935f074c041496f863e26f416c89b702b63bc2432c6fb04620c7c386808306261bec2e580831dce19b4399864707164cec30f861123360bc40228d4b1063074c29442318e1a020c36686fb1aea08c40c58313191d19de1a38c2483171c34189818a84631c3404186cd1aea1ccc37d84ad04620ffc566424394a627fa118c6fb010612b40c5870d0d9a35d4399839b0db21bf443187f50e6a3bcc5868f8908f62c120c5c6cd1dce187c779866d16a625ba041c0830316090c80686fb0c3e077456640838316090c0418b65201a25ec11891d88107020c0c586770a06187c53846778106062c4b8824316ca40347ae8231a62a1e0c118408390624034121818b16ca020c33b8915262a1e0c7ac823185a218441188f849063187c0c546778df617d630f8acc8107090c0c58b65201a1b3404189250bea1ccc30f839b10ca24bc49c8f710cee45d22fac9110c2224c410d86d9201a2acc41886fd10c621a43fa88370c3e26bc2fa89230ca224e41d191310f2e24a2041c2430db2062c80686cd01061ccc30f839b125e3dc437e867790c61fd439a8cc51db9020e12186d903162d9480686cd10621bf443187f50c3e020c4bc897707463a22041d00d0316090c5b288310db21bf443187f510d220dc30f8ab30c22020c9078adb158e48b433b8afa810740340c5824316ca20c430f86110462020c16893150f063e12041c6d90dfa21a441b88630fea2acc6e2808302de469a041cae314162b3c597922d0106086c58185151edd20c655986110a0613dc30f8977158e2afc10d8677159e45d441885f4925f3f6498a48659e8a37e416891a08cef1e5c33b886504be3fda432c797112e24ba173c5030969062e81082e7031629ec5398ab30d9a305453c841319fa219453f4cfd8c2a11e45384a7b831612e667e8a7a8317062c25c892508f624b225cc2e71566062c4c08b7d066a12e47974fe78c2a2b6a797cf2f16662b5a4c0c981157b11ec4bc418b85ce2acc0c58f8f16fa3f9c19a84b90df63d520c5cabd05ce2acc36c8f8f16fa062c7f3c925126211e430a892283170e6c19a818b0973185454c418b8dfe0b9c12188630fea1b340c58abb0a0630547c4418b8dfe218c55987c10fea1b3460a847915821244928818b09712af612182e7156625ec5688b7d15da185423c8abc85cf1ccc1ff82e71f9b247419a8a6c85cf0b9c96482e71d5a3ece23f90169f1f244442dc33512e50b9e12186cd182a3e3c173885b066a249423c89229f1f1ccc12186d90dfe218c3fa839b1f123e3c7cad0a915dd3e3e23c8eac9f132b4439a8ad49ee3340c28191d89dbb27f419d892a9d1330547444cfd88f629ca121c24307823b742f686c30b9a173c67e4ef796322df458a4cfd9e3233f477b4edd9dba3d768eb89ee9dbb090c30a83c10e66187c76e915a9def147c6354edd956624d45be90929d8f3f6468c82ba84873c8c1218a7314f611dc53842439e46403448a86d90dfe218c41e8f5d1dee3dc430893151fee3cf476e82431d8e3e2455984131ff53e267ec87329ee33bdc7978efc9ebb3d7480689151ee24c547fb82d10e8a07d47c2c9a502ba3bc27bcc47b12493dc67b88f7916662b7a7bccf231ee211dc7978aca9ee33c8c80b42fd87360bf27aecf231eb326044bb847712f13d1633692de9e63141453d4f2f88f22ccc5614f298ed233ea497c1cd125d3c8e0ee900c9e171bec3164f05959e11e457142e785ce2bba77ecb190a0a2b2a77bcad70a0a2aea776cd030a0a24b4772c33b13fd3b76563850516293b1e5828505158131d60e481d919e52b260658c74892710ac7a385531dbe11bc05f84928fab2b243ea4ec38532052a103c2610e6617741f9840708120c7c4de903d20ae081c7924c278cda309c1c58bc2984f19b46138bc29d131cd44bf4d5b8396076c3384c7f880e14a24b7c7330b9642948968d5b0d0231fc12b896e9a0f37c41138d069ce717fc8798bc29cab307c64880b304bd390615082dc942b2df450a4dcf8eaa272c9ac4dc5813e4be44eb4d4b9e4a40f411c823d20ae423c34c8d4a9293140c39a491b923645544a4491b86660cd448d4db1a3424c92585cb0b207136260d58f789ab74b7c5e1825701823b42099c6f30265342612a8d9e89b31b5c26c4d0180ea26947b4888c99ff154c891427d80f201d405780b904f933f603c8c1e99eb25a48844cf39c6a3352099c36102660c52670c9a522b531568fd8c548c97354476d864a92db144461b49139226270c041896c99b31c2c88d463b8c7638ba66bc3b71ea90e7688b839c99ab1a0433f80c284f7)))) (q (q (ReplayFast.packedGroup 6 0xcc455243d98ca24a9215dc0471ca9097624d851118d508c6029900c825b03048b7405383a2014c1bc8053025a245415d827e80a7014c11883c10c2a020c18b837d04ba17b2118c0530c2a077404183d90462062c18b8c0f22da3e921ecc053025a020c1ec86151eb63f6c30f83170a620df21ecc0530c2a077404180530c3e04b411882b307b226ac37e88690e8e2a6c80b902108f61a5c9548c9e87b30c5c607813122da494c1ec822f05d617b405c8890846346440414227862e30f2029c1d10812014c09680830df610b416882cf1eaa21c49ac81dd0462089a25dc3cd077213f2204c1d10812014c278842d1d8e0a12216c05303ba3bb2204c1d10812014c04186fb050a1e0c27881dd09f2089c0988baa881307447b8805383a2014a118cf55059e4d64118862c85eb157c00b81151ecd014e029812d01060bd42e48915059e17b44389359081208c614180790b9217b437b86cd1be60ee48b88c311f424c7446482311bd1102648a82f50b9217b402982cf10e20a0c164812d214a097a17ac0530df62454168862c84bb4d2c4c7425b87120f42029c1d100a6172448a82851fb217b20ffc2e903fd081e37b8a2b121e097412d8e2303f603049d084e71a09014e10386fb00a62fec3164207825a020c37d82f5040d0d460da896885eb0c5c316827f187a0aee17a8b9f2625081e10381dd0859081e10380831e9a014c09684090106081c15d43098b4e11bc34d42bb86fa0d440ec8309097612fc6e7814d057512fe46f8cfb097e17b45cf86c30b9a4c046808c6a897f1b3425f85e5098e2ce40b044bb8d9a05140ad88df19f612ec260830f0d8a17b2184c6b50d6e0c2467d85ed098e182c26081608887126c28886f902623fb21a8c3510d351026842919c81434c7403f405383a204b404186fb00a609fc18b862d16ca4c4c61e40538df618b437d8083025a081c5b2825d03ba10242948f4d1b8a028436685ed0d861af436286b70b9a0c3c094837d12ca050409d8d0100a600a2050c12d0df6020c1038b6504ba0774204852901423da42f287ff07361b344d58dcf0dfa058443187f506fa232c4b28b39134a123425a89608813077409680830df618b418b8408885b408480b841388fe33aa204cb650d9a072498286c70d8a0bac60d85ed18ba10242b185f12609102609881331b9e30740b041338b263a92096c733025a0ee471a8083079a172c38686cd02664b9c118c4bf0e2904ce399812d0782172c5e0412d83a2077438686cd198e04cc39986fb010607740968755044e185430f8230844f13c427c87ff062e4dda099c13303ba089a099c08303ba04b409984f10e6608c430a87ff062e104a118c5cb1c6a1b3437d862d078a0ecc75a818b929a0cd45da41339c6a0724118412d8b961ccc71a8083025a18541e283b322e2062c2048be316ae34244488c47085a3f6c0998cd4885b062c39985cb025a187c30a840916ae1c341e28e3501060ecc8b886cd1a122d040ee839b135617d437e44098e6604b41e280830316307c30a8df103ba1024203861f12de0c5c8f5418b83a204b430f85cb148e1ccc09684090c2a101c2e5818b0046311c670418b81061ccc0968e3508121854203861f112237ac0c542278ac64c9a0c5c5cb0106456c4d288ff044e1f2a096c1d101061bec096818b0e662fa410381dd0b9638d438686cd08860b3c4388283198e0b3c3ff86fb0c5a10b42dc8c7f10bf181460745b98df616e4316442d86ae10b454045b9a65205840e48485085b19ec216864688870bd439944138b961ccc71a81c903b2182c33d81610c8e2f3c098842d07d104b60968611040e172c5238733214a0df4480825125bd04b639990a50b9638d404186fb0c5a311c6d8812d04630764209418b831608c2209c6710d350bd67ec8284846324bc399418386b21bcc0c14207862e020e04186fb040e08c45fd81d305e908c6103844304620bd625c8a828463110c04182f502c61b3437d8b651de6104c1188ff68887020c17e82f5840e020c37d87330b960e6c42f85b90826367c129898108860ffc17a44438bea1c0a209d107040f020c36686fb040e26bc4db84130abe2fec89189951311104e2dc8083136e058c43289af040e1b6436686fb132e1a4c4ca8987082617b47aa86150d861adc4c28cc1232a32e2209c6ff10c61f9c1cd844300fa104c4bc444398620a1485282b30c2a3fa44c286530885265634989950c2a266a4cbc6cd132e448c4c4819d2629110e4f0847b137d104e23d844313c2104c4ec49978df63b9c4e789e713da27044ed901913c526564ca8ab3131a427c5b84995932e11e44ca499b930a266c933898c936f1ccc04188650b9626bc10386fb0b72367c129896f13031ccc0c58c271dcd17d643187f5266617d47c4496f93022622432c2071f81217e95c80828e3b1c3418946f583a2058a2dccb5701050bf60eb816284633b9c633825e840f020c1038163156608c40eb871d0462020c17e855f0d9a081c0b1912303ae2acc37a86d90dfe21a441b8b190b72185495e471d95ae2b7c5be8fe716651bd637a861508f63bda37ac47b25750bf61038ab30462020c0b186d903ae2d5c38e86fd10c61fd417e86f50c2a3bdc23d8aef161a2a74595849123e10bf637d8adf15a22b545be873505fa2b6a38ec6fb159a185477b850115de) (q (ReplayFast.packedGroup 6 0x329c4418c4c9123016c87648838ac2024c83244d98236074c26c48478d8610e40bc8d0a90532ef4323471f885200a226cc11b0df61774414871f0236196c37d845f063e177404b8261087618bc26c83f31f763e1c7008f24905349dc317471f88be19ee33d840f8a024494207467ba0f6103a32dc45f0ccd08c62aa9081046118ce2518382884b2f541998a588847108c8b14247884a091a2e3d15d22f91706235846d0e5516fe1028fc08b3312fc7eb44d9880e3b621cbcf6704f219343248469072d12fe013909488bf074408d4451841e080a207ca950a022a3a196ca4b1842103a08dc11b20190b8e2b285c682f717442a9845f0856109c3cc899d04aa00a40bd84510cf5046e08d82e30aba1b3c19691230a910b8e0ee8915097e0cb47e686d905c6405c80a83350dfe2a84434890f20423394328865315323ae42b2927c85c712fc0ee8fcd0db216f4196811b123e24b449c892709b20b8c28086ff23ce218c91184911256154c28b863289b3491c48f891d124e24a4171865a897f2acc26c84be8adb154c215906f0d621abc2a2889b1e8e06ec2288670897f245455985bf0ada077408d90171f9a405428086d90e063d8c431886b07360e9c41085991a2e17046598637097e1ec433bc335152517061f092428b33154c215906f1216384435586af011e193412985988b7f0cb42a4456d865a33bc2a444d9931e046a25fc91f123a24ac498892905c620a2196c91522ea21a41968e99121e4082196c32d1535117e04a83bf12150d263288798865b046c8ba886121b6218c3e081dd08be136425f832d066a2a4c80b937f2042195c54c85d107b212542488a91169e4052196c4bf09b2117c0ee811b22ea218486d88630f821b4c2b6892b26fe15a438f90211f9a195c1a3832d0ba20f6424a849112862d3c1a4456d83ba405a25fc4bf09b324547318b530392076433843d9a6fe0f6446a445f88be046a25fc5dd26a911f65868aef163214046a0445fa0de1ac43578382875712741c1cf47177e194465e411b8bba046a1a4c951129e19dc4a0432d92ae24f44aa86771289046e2fa9009201a0e0c08d89af04021bec19a8349065a1b3c25f8d1709b22a8423e845f156616f41d590e688bf30a422f44d9935e080430c847c897f0e942f1882b10d21bfc38186d91e6111f68e98a98865b26bc100847d239e1b6419683a9202911f66389014869326bc10083ab21ce1bfc2de88631566209c2f183a906910eae36c8a6c870726bc10083ab0da60e0a1d5c11b135e08048ba833523a6218c41385e307520e941a483ab11222a721d5ca990c323ab21a4c5772029046e08d89391242247436c89af04020e0c48e86d9135e08041a486cf23a61bfc4988863104e178c1cd83a5139e345c4238c2919650d264d78201097e249a08dc6d3135e08041c189af040245d443188270bc60e941d483ab07361b4c87385c10b7e1a8c8e9891d110a220c49889271246273c4968847125213ec875856b09b215b41a5834908fa046c8d5484791f645e40f88846939f0ea42bb89269383086c58f49bf8cda1e5a15dc2bb22a526de36b81bc935f080c80649a58392110a217c49d085d266e1e38b3e932f38d45f944db83f6136a0bdc01702f517560128b7283ff17540ff49958d9e48c24c7c6cf1679127e2eb8c128847127c21149878e1e1c3489581849303126c83049659cfe34a2307c6cf0c1d25868e4935a88c70a6c231494d8a2235a2497c38114a90ca6168904282f702dc0bd423184620ca2421c0c11085080e0e8820288bf4e7c6594203840607744804351866a2472101c91504064c5422f8ea51eb63b3c1a84841866a244222fc053040624541689011115a194433686731566210443486ff236e117a456cb531229196e27b8c968bfb355c73a823d1c3d16e67178bae8407074410185488aef1b3c2bb454992720cd455042bf87c2189a101c1990a9207448ba886121b6218c41e88270da609840ee85b9156638bc49785fd12f222b44928ad715be080c19a91731bfe488432d82be8bfb209c5598eb10b7a17f2497d17510d2243e16891b5108116e60ee85b9120317d4810889188f6405a432ca990fff0cd449845b9a62a1e0c3ff88650b722442432c3350b7225ca3ffc7ff1e7a07748ba886121b6405c4328335123a19dc495486585a22a4c2b7d1b526fd0afe2b782bf1bc51ffe0ee85f5202a33c480b45fd907a408432a8c048beb24942f8c335151916e618b93151fee0b4461e8ef101aa35346f885fd148115de3868d728a93074402990108a632b6c1d48aec89fb0ccc55044e788ee345a25fc3a9065910b61d485e2855708cc155837c84b74814765423180ee01ec2a4419983a22452087c5031e95014e02984bf0b9217b430a810f0462157c0888be906261afc9718768825319e4730410f80a6172425f85ed0c2a043c85291530096096a087c0531ce62d5c1184083a29a4692033c5ff0f2d014e11884bf021e014c041842d00ce0ffc08740678bda09f426086bd19f617b42e786b70d8a1b0c3998067173204a42bb831503324c4c141442d8c3e043e785810f085a08c425f870b06262d949c29330861f04d4187410f810610b437d87330c5a172c379870b0cda191c392844519f5019e048810f00cd130668389d4897f014c333442d84621bec773862c8813) (ReplayFast.packedGroup 6 0x171c7b541b9851a0a3c144905120b60ebc7b584f508322c5c295852f030e06e47fe43af81a63c0482d80c904a2414c019843d00c60e0423883af047a18ea38dc0c9018a120c21f843d1ed6414c06b904b051e1c6a3b9c057084503ce06480c5090610ec87980c9018a38c42448c5f0d26416c2ff8ec1269a31b43974057a0b2116c06480c5016a01b40798fd100ae06ac41187730fd22074241843b088210fc829905521e614ac2bd848589a6135443b905681e701b482c845b018a02d405980af01b21214780904b00aa1f1c433893f1ffa03cc828471b84a2416a079c0f31e0200b482580c9018a40943a9875b24121fc438d8f968f8f032406287e909061c6e62f844120b613d612890528193032482b83fb10a9032605a80c90bfe036427a40c9816a38c471987c71112414c39c838910ee1c6c2f78bf70c06138c26e8fd101b2032445ec0dd20950326064842381aa3daa064d05b0d2a0a3c15990590356015c22e80c5016a38c4719806d1d9a118c40d90510cc618c45d39047113e03246cb84231de122261fb885581b23c023e3cff320a60fdc3d6c15b1e0105260a48fd08d1f3edc82345df9c023dfc1308267203e3efc82345c7a04a3c0227acf0107ee1ce482940038dce471400187268957025c48241d583aa321a254c42b25d105e60bc84ab1a15108653385de879709642e5899d04aa30cc1e584a8876f13d478842d3806e2bf20b6c68f19e61a2a01bc71105a600dc2f5827908a900de38682d3205a04248008d7d0e1e1af421d82610bda0ef41db8be90f5a1f1c42b805902da0a143e288c9006e428400488cd034e3b0a0b6c70d205a215c02c870f04c209dc444823702da3eac466416d8ca21a547f1869b13b605b44d042d38d7a1c3c38682d3050617b413f885503090b4e387870d0e2217ac0e1d12b089904262b086cd1a8a074404b8561038620fc76c8e5f1c7a0edc084819f05a6082446f81790842450c06088bd0b8e4b4a169c2d319a5042608485c78c3a339a084ced9076e158471e810903a2237c66944218b8e2d7c2104ba5a65243a25c0c8870cda33da36ecd791849136e8168ecf09b63d6c7528ced191a0c540df81ef12d24c5229bc6dd0caa14da1a7c1db23b616dc2ad8b8116e226bc5d28af11f56009c00d85ff08da0d3c0c0c699041a28ac6ad8180974b00847d54b818b6e156c5c081dd219d2e065b88af11f5637f437584a5028613ba5b9c69905092dc60e585b70ab6476c5b881db08da2edc9d78b6b01860aa45154b718d3216dc2ad91db0c3e23ac1078619145611b46ad81cb03b62d6c0c04b658a864ce2439c07110e52c96295859e9413262c5928a088faf006c3eb87690e164a448c3807e8faf1c2c3a28069016a21443eb4b458df6335c0294b3f8d9a278a59cc40d0ca22f0c55943198632060a58dc201040527ce4f98c3c962b0d1c7d44b0b8a42349c8064b059cb236d24f9c1d9063d272633388df84160824014477181c23e42267c1f11dd5108e364911701ee4cd21ccc3991e8a108c3508df888470e642e587710d9a17b42228d448733108c1c58399099e49ac29d90f8899f17b426782090e5611a49b686990e622d5c5154423884610ca267ca3f233a108e92a84690e550bd606a919884530a2c11b8f72842f27cc55741ff8e3a081c37b8f3d0e3a081c0ff81110846177410b84f10e06218c4138e6f05ea08a4108c39b042108a62af84cf260e1b1c11489c8842f186410b44238bba083c101866684233ac4559420788be058a0ffcf3d040e2e7438e855f0bba38f426c81ff08460e4c89592e902b6084446488de83ff1b3c630912b00fe4ba488781fe840f1c742ee84d922564544905855f1c7a435c35f86cf25d2081c0ffc20f03fd277667c8b81043627724abc4e52239210e215920d12ad19964dc88430cc9091e1de87330b96187c30a8edf137202d4123844f00923e3257ec6cd21c513a627484e5222d0f6643188610f82436c1ec4af18bfe1e4256bc459087a197a563d14d1e9e21c2556c0711d090b760d981b5203502f605e80b105b92a7e12982829503454c13f80d71c8129fe06092b494f71eec8a34a79802e2f9a538cfb9268a451a52ccd9d0f221c9252ac6450d211e8e5d287a30501059e2af811102cd0c3e37c9171061e00a2523c5cf041217b2515d0c321d127fe3a2844e93db445c48e49e787b641c22d0c6f90b41278e38590ec93c3155c28e8f2121ae0ee426449cf8aae2bf24abc5cb0e6610ac64e47cb8b961f2a0bec553085605f24aac4651fb923fe0f68c4691fb174447f88fc929f0edc1e59170910707b444142b7857a0adc503475d8936318457e46ed940e08144c443578dda1b2c3ae824e826f0d5c09b824e8b430bac5a243bf9eb616847524093877e024c4854945874e2b424a1c48f09ea470249bc937153d25065048333153d24f64b48280925b175c5e8491f9636402c57845d3975234542e98c78923b37a460f48d5977e10ac414444388861dbe7ed835922da1dbc607489ba1562aca448c74500d2011422a44a18e8a11521e1cb4f0aba2d8a1cbc55f0222489c79d920107861b0c25090d7072e342217ac09105e9220e5e68ded0d350ca60ec8328893f0e9c1d28bf4885302f405f8690876b157424f83b5085209e422944d988be196c26c811b02c61c342ee8891012e))) (q (ReplayFast.packedGroup 6 0x32442ac80f10a36142c2628f0881e301040168165192215640aa8f0101e2414c226819b08b64164291939681e30594023838907fa21241ea80ed01e23ff2138c5230081066e0b280410b56066c9d5919f0cbd09be3058f0084bf10ec22382710905095e8238dbf2095078678083fb09c6415a0b2c1d30081054681280c702c9045e605891e81a70ffc829404181a6414c1ff804081a7034c82c845b02a2415c2d6813b1fa2135408b81ab1ffa36a4295857b029a205c780818da42a4eaa08bc0d320b2054482b813b1fa230fc8908757275607c2069c14d01a503ce3d580e481a700b4069815102763f4482b8f0101e64eac235875123761f4c2118ffd01ca134c12b90ff11e6045c0c683de833700b421d844119223daa079c187033603ca020c151008103ce1a68f6a8083415c0698acd01e6414c01690ff03c237f402082578b3e14ac78093ab0ea21f4c20c905508ce4b820f0d0591bfa0782125c0411e01078682b80f320a6053409d8f011fa20fe426a8abe81eb40944098f6a81e7013c0698e311c66256c1c483d1087603d47fe80f31092008c07780eb1fa207842e4902725ca1ba427c82e483c30e246a883ed07d635244ef8bed20aa134c060845720b20394297877f170e107412f889e81e303ac7e881a301e203bc1c48e311c66179488e911b10b24b9422b846b07da415482c84d309c214bc07290570f0e16b440e857a81eb034c027895b00ee03b45cc8c5d01e7034c027838907a238c471990ec81a703cc82b80d3049603d4561419189a613541f4846b20b103d607a8389098e095c78080cf01e6415c069813b1fa2092c7188e330b5a416423583e909a606447fe80e522421d5c81293651ed6407c03a84e9217503d612b8f0101e6415c069813b1fa2092c25690531aaa4eac3a891bb01ea06e426981e081eb4eac3ad87f10eae201c2838ad709a603d212bc0d3005a0102125c02d07ea0fec8298f01009e01a20f8c14d1e0107860728da91ff906460c88d6681a703cc82b80d307fe414c6aa84051e024eac3ad87f103722b5c82a934d21e617fc21d905b08ba197a0dcc5ad20b211ac88240d381e62d3c1f984ad005a10141ff8f0120a635547a98033275643cc648875320aa324c3ec80d2831b06d497080c30d0a0782079c51f0a2203ca07ac8dd20a903ce2629053095a055446e8f0120aa0fdc01980d9a75610f41c08efb0ea5035613787d481a70e041d640c9854611a43e440a991d61662047cf0100aa412c03682511006416c80f8ef10fb9022606593cf010d02160a28fd080af117422d905b1dc6416201cc441007100b604780b5016202cc4b480dd1ed6412c0f880850ec202c405980b512d23dac06c8f01005a015c062849719160224829905508763b42042c0b1016602d44b48f6b01b2034c780405781e6023c363852b00ae02147fe85470aa603547b581891f46036406e904b015201340278ef1203e0a14829826f0882257a054c08f0a56015c0428ffd01aa3dac0c48fa301de03cc7da87a4810b015c0c3808f0162306a02bc0f320b2116c06480c501aa3dac06c80dd1e02412c02b85ad20ae02a40a28fd1010a4d7407a8ffc810b00b402a806d0f1a46f490a876304963fd415a808481eb037482580d91e0203240dc8852815303cc82c85ad20ae023c0d381ab035a3ff47e89051060a36ca02bc0d51ed603cc07a80a900ad03d606280c901e6416422d80d51ed6036478080dd20960ae412b9053011e15ec269837f1fa203d4828828d03190ae60168817102a206490a92090fde3fd404282b909110dfe0799059016a121212bc441253e2c5a079c37f20a602bc05a80b31326412c05889691ed60364780808f0d761b1c0648e311c6640943a8918b01e610ec21f905507162d9492a8ffd0c62095c42981891f4603bc02780291fae07ec80f8db9208d095e04780b303e309841378267203e411c0f8825686ff02bc05a80b31326412c05889691ed60364780808f0d761b1c06480c51c6238cc22084711ffa0d34700818904c209bc7d1901f01de01347eb8a1906fe17747964471816202cc05a89691ed6110405789932096036478080c91c0206e604786bb0d8e02cc718826104ce06e2211cda90a56150c20c905483732584823418d9e0200b4036808f019203147048ef103e23732047c42309ba414c0c680af016a023c05989932096036478081b920ae03248128e010ea21d6c130826f04ce1f4c3f8901f208e1dac59d905b0c621914238905489bb063405780b5011e02cc4c9904b01b23c04079c0c901e63802138c45920a9063605780b5011e02cc4c9904b01b23c04064843b087e110482a905307162d947fe8271031a214a1d7ce311c661c520dcc08f016a38c471984df08061db46ce408f816a38c47199059011e16b482b840303721db41f741b98806138426e8e0c81e709841378267203e37dc82340d782763f42069c0c9242a4092047d05908b61dcc0dc905507220ebc7b580d301ae3c04825828f051203cc82d90470fda0e3490a808f088e3efc8298ef100c50ebe82c87730372415422d80c9075e1d843b392150fe203cc82580db0b8d0ebe82c877310aa06e482a845b117a0e44064828f051203cc82d90470fda0e3490a843b1fea0ad442241b988b6032438d87ed0fd648543ed8b87241206e482580d701b6) (q (ReplayFast.packedGroup 6 0x12cc2db89508073001c7b58187081a003c3c1803588920eba007cf01019e003a003c0051f46063c003400fa0ae415403d80051f463c040178055005a0fec2d6845b00be1d443ab875b23761f7c40387f12606120c7e8843b006a003c82984b30a0e134c8c490f3269a18c469f85ef0bfe06c482d80c3050e4d1c2bc804111ea208a01ac46520a9003e82b85ad1e020fec22d80051f4600bc02f875b0fe2120c21d8757100e4f5c3498ed11a7e0ffc0444007800e412c0438f01001e03bc02880051f4600e40718ffd01c23f442f5803510a60984133868e806b3c0402880771c6238cc1f983fb03c20e24401905707da06dc25e902a800f021c0028fa3007203847e8800f008a03b4130800707e607841c4922f07d1001e04380ed04c23c0400780ef00a200147d1803901c63ff403b80e11fa2001c06f8045019600d40168151204a10ec21f921520aa0e2c7ba8b6503de4164823845b0192289482d9051035a21ca077c087008a03bc076cf01000a3e8c01c80e11fa2214c1fd814520ad00e60078045000a3e8c01a803901da021c7808151204a214c21d875304c20c9408284ad01de17ac10a40ef84c201f401680f510ba2292044c43b159601741e788dd08f6014426980530a11021e040800e80bb0e2c7c990f2807300e400780051f4600d482b9055087e01747808081805a182a02ec3fb02a100e606580051f4600d40ad8f01007241548c18080807303c4007c0051f4600d4829834d162e3c043b08779001e0fd482b80390205003e829834d1e0200147d1800f01dd00e60028fa301c20522007cb170ec21de406584b30f66003c01c4045819600147d18035029a415c022905307ea12cc58b80390ec2003c5aa4045829a415c34980cb000a3e8c01a802d0712017482a843f08b2021c044876707e60fec3f88f01090e01143e785ad1a92416202ec389029a415c34980051f4600d4076805d20b216b422d808927ae10ec78090f3008a10047c9405d81da0e24016826f00f600147d18035204a054421d90f316ca01720b2c1411fa105360ad80051f4600d4780834d20a605340a8843f20aa03c6078816480bb3ff4295805c82cb0ff446e414d9e020d348298693019638c471983f301da0e247f990550d5a4164040843f0ec21d9c8ee87f1090e16ac08392af0c0617ec30b811f871214a425e81af0d91041e0028fa309a6138c3a48fd081eb3c0480f904b1de24ac2079c02d088e21c40ce83ae81e3101c26980051f4603b49cb84e320b23f440d5931722421d5c81287ac81df056c82b40ed87e600b407780ed04e103be1f9802d20b203c49ac80ee81e30fcc1c5846511ba03cc879852b0a7e134c0028fa3005a116c07a8fd11b1212040788f6b032621c207ac3f3000a138c0f08bdd008a0f42079c3f311ba134c232802d088e3dac065845b01e23f449ac81e081e301b40028fa3005a03840d58ddf050e321a077cf0101da0fcc46e84d3000a3e8c0178ffd01de10ec22381e11ed6032c7e8818901e6021a077cd510716237487990871f6a0f441e780510c26014c30885d281db0fcc9cb83fb20ad01760028fa30312038c3a8875301ce48240b880051f46062401681a7034a416482884671a9a293412b4041805a0104305804107120ffc46e905501d60fa4235905900e6486c82d8457255e17bc78080cf000a3e8c01780550b5638c4719880301de118c88190510fda485402e8ef101e203b47b540f1959209841a940ef8082200c1c483ff11ba4154075921b20b64abc1f489ad017e00b47188e3301da03bc1e7899700a6184c5c840ef8ab23f7a076c3890096438c1e840eb887610fc1e8804b1ed5035e1c483ff07d2115c46e90551e02033c0028fa3005e16ac016905707f6017c3ad87f1090610ec21f81d310e23daa020c04120a616ac3d6805720aa031e20188dc80af4eac8cf8ad6808300147d180411fa20384829905700ae3c049d58753064a041a02bc40500823f44829905707ea00147d184b311ba312482a84d5087a416461d85b1089901060a0905320ae0fd42d5802d1e024eac3ad87f115ae415403d839108ca4d343e485ff20b6117462f865f209610ec14e939d0865001606b814d1e0201040768ffd000a414c7188e3303364eac22e875120b646ec20f84d301c90106002905301de415c016804107e60fe41254041808238c4719805720b216c438a40578ae23ff40779057008216ac26a8c3f0f0e448440487570a0e12b407a81f0800b0014263816501d62122002c1f1000a3dac1c480ef02ca010402b843b087e415423290f307fe15fc1f4405781de415c1fd90250eb61fc43a99209018e01042d5848308ba116482d905500f6177c02b904a800b03bc82b8165005a46bc64884470876415422c80f11e02033c1fd825f0fda1fac90a8b8726ca017c032901f000a2cc413c841b04a212da078c04f005a43da075c38901de415c01680df01d603b47e88ffd034603c47b583ff0322047c3c387f104be09c69ac8f0084bf05940168c9101de415c02085ab019e0fec12f40f187120ffc0758fd101da3ff40d180df01de415c0c8811f22421d5c0a68f0107f64092077c165008238c471980f104e20a34829804f098a0e24424895b1ec203bc2ac8fdf25f61724813428d84e20554780819b08b6116482c939720a903c6020802d02ca) (ReplayFast.packedGroup 6 0x2045778cf115be46dc431883d104e16ec36a8ab3011e38bc1cd8201018d01160228b2301022bbc6788adf09b22cac8db886b1042218c3fa8a9d0666281c064805d166d03260408aef0a02034c1cd8f950946342c19684a902fa03dc19e9252808b2c8c59591b710d6208443187f501022bbc6788adf0a0203240228b3701a60e6c7ca84a311aa1abc83740d3810216ac89a847c808b2ad40408aef19e22b7c59591b710c61f043fa850119be3e541cd8337140e251c022809712162c32064c08115de1404591870310c620f44138cf115be2acc2de8e2f1d6208041cd89470c7e48da063d0c10c7e4082051c49107b1026e0408aef0a023d8c59140938e1a1b3c378899525ca37ac1764081a042024c591809b166e1c74040409b8abe43e2040c0931646026c044808115be2c6490c84771136027630a8aca8127157c040808916321b3c049914d15fe080c6a2820118d22aca049c0930137453457f409381022b7c049839b074a489c565409381122c6436b808115be023c95e88bf072e48da047c30b156502260ee92c4810f08244f04081a0423d5c0439021117e2cdc0478b19010245d4044886b161a20846a0408fa042021c38686cf1ae9022624e817907562e7421c4087a04202240438b368113408436789e2810f45d4431883d104e1b4c5598085164638bc17c86ec810b042486040818b5613ec77e8b4f15fd01de10d800480bb39bc6f540578126211c3194045892203f2020c1d903922d6c5a9403f85a20d647ad8ea50de63b3c6f781b509b624f201dc04b12b500e64be820513f500be2ac855b135d00b66968c7c800f166c32c4005805a034c01c9057005a0fcc0028fa300763c04017800720aa12cc06c4039880600b6016905300763c0401ac3f71a2d00b60028fa300763c040178389005a134c1f4921b0182115c235905b20b200d482b83fb0b5a00e49eb86930d2a0744969904a806b0e2401684d307d2486c9578035028a11ac82c803b1e02033c82d84570bde0154003905500e63f440d58041007e412c34a828f08c6393c39090510e2e0bbc2c54041835600ec78080cf20b60154003905500e600147d19047113e21cc14a92151d9a492c78b881b170e4d1c331857308f2107201fc46b20b23f440d5803b1e02033c82d80bf01820154003905500e600147d1803f0ea248548dd860d0ee241441778574807f11ac82c8fd1035600ec78080cf0bde00147d1802f00aa001c82a80731e2e00fc828829b08c61a4c23c922f205209840a58f6a807f02fc060837906a64b4c13b8ebb0f4500b60028fa300763c0402a800720aa01cc016825120b611840678041007e3fcc27190591fa2041c07081ab0efe47741c2860d10e64824143828f20a2411c825837905ae098413b8c8b1ed500fe0228041007e001c82a825120b611841c4803b1e02415c1fd805720b216b46208039229a03aa02bc03b0082001402b4045808200fc01d8f01019e001c82a825120b611840028fa3005e10ec022905707f6017c3ad87f1090616b482c805789d60582022c03b1e02033c003905508c200147d1805500e600b47f984e320b23f4408380e1035647741c2860d10e60a1c1479051208e412c1bc8d4d05ae4ba47fc4041807e094482d838900763c0400390551c6238cc95783e9157e180c2fd846b07f6416482b811f006a185c309852112b605140258fd11ed606ac1c2808f053629fc1bc9050807f00ec020803f000e44240028e51007e1564025895b1c6633ea01fc5ab00763c04067800720aa094482d8461000a3e8c017803f08d6416402b869327ae415c02e80452206122c083405d80763c04003905504a2416c23080051f4600bc2d580570d264f5c82b83890a3a03aa02bc03f04a2416c002804504a20e2472885130f2e0f9c40183cf17da014c29e404580760106020851d01ad00fe128905b0712001c82a800507d21ce42be8e510a261e5c0758803079e014c73986111722329201dc081080a00147d19053000e415421e815b20ae12cc1fa803b13fe30ea01dd053000e41540ad905707ea00147d1803b09661f8c295843d186e4da463781b9188100e60039055000a3e8c01780cf00ae017c829875b0fe2120c21d843f1fb23daa007c46f0e464b1a003c007001e031a01ac0051f460384042400f801e414c00380350ea24eac3d64035800e46ec26f810720b1003e00380f301e23daa003c005000e3dac007803f006a414c223840100b900d603b8187001e00e47fe803520b200147d180e320ae1ecc022877480ef001c7b5800f007e00d482c9057000a3e8c016809b088e414c1fa85ad096601dc28384d502c901de0028fa3100a01168dd930302c9003e01a9059081a003a01ac045000e00d47b5404588ce00147d180391ffa038c0038f6b20ae00b4022905300ee027c04e8ae1030e006c78087b31ba210c43ba80a30a562c8203bc04520a6001c7b5802d04c201dc00d803f00924954780901f0c6221bc1438253208e079c126818d0f5101de022905308ce00147d180391ffa038c0038f6b20ae00b404d81870f661dd4073819d00ee1cc429581710146068c3bb8fd102823c0203bce311a89011671884451a8a4d2201cc0071ed600e482c854303262dd201cc0071ed6064c01c80071ed6103400790570b5a15940028fa30f06111c224905326d2))))) (q (q (q (ReplayFast.packedGroup 6 0x9400b802314f217549d3908b046a37020aac1550349083606f9304834b168401280170046007437c8c7708d64c220aac2eb0046007401284a7002e145c76a81550d9a1da406f830e82db1b344a785e9168102be057861100863fbc1f5802700362da42e685ed041a00fc5218b6b034a1a6c6fc936d0502023480640af815e05b41ac8fdb1cc60c1c8c8416d82da06be38592fd201905b602181af0c3a398c70b8053120623bc23b88ec808705b402181af9152228a0b6c043017602e405b80af1fb6185430f816c80871bcc0d780430e66187c30a825906b23f6c41d82ad062e303a12cc1af0086187c30a82590cce17b436284c11f1509661ee81af0086185430f873306be0d8434582ff0e661bcc36684e51982199c5238a808087010c1ac835f07ba442c80641eda22e279a021c0430b922922021c1ed0086013412c831718710966105866684af042480641ed87b61c2c366928322e200a40f68f8a835f1bcc38586cd07660f148b88257035e17a43c941af8c420ef40d783c5076645c492982578e161b342f2928307660d6431089c9077a06be02992ea800f06bc378936b000e1a0469e424b9b4a369c38a41f583ea3f3c13f41e1863a078211ac177130e2fac9864229a5822a62042c0851655085624d8c37160213ba04cc27f013108167d58b5283e30fd41fd8f3483cf1f2c3508a4506f90786425870883bf29345d941cd837207740e641db8fae4c320e6c1b90397074c80641b98372074480b84fb0c6d06e682f84fb027906de5ad80c30e4e0a8434d40ad8bfe02b48e240038d32451c15080028367172c32487cb0e5e2e920d8ce2f156501d603a8de1217e32420d7c0b5017619fc00341a782120f2a0d2cfef14863b3c06141a39716014a0cec347195d066e2ae8b7a8327156c67d41918226042c21791711845063e12891c4831b10d45c0418980b22ab20c2c5d112590606731856c82fb1b5c75941079736041a0bcc045166905de1c88465259a21620b8c70f1745059615782ca82c33a844c04151806232fc114414d9a1a2e120a5c5eb18b24c520a4cfc5046a3fda09ec13d224d05061988a94827b2a5419a8d8e823f1c0c675909d23a9041e2ae817681d7157407541059f9e0aaa07ec58501fa379c4d68bbb1c56233a07ec0fd172612bc2c2858f1c56153c0e98c2b119d03f607e8105020e041407e8e2b0cea233a083c1b303ba190c2c2854f19b61ae42a28cb506c603044b281d3192904162c2854f0e521aac89140fd8206161407e901b0c4d03f60818e2b0b0a153c08282af0b6e163407e41058a9e16148e281030b6e148c31241038a9e437207ec5250c4903d65e5805281e72c6c71740f188d604f2077d101174103b610789ae81cf34ec6c28f1c81c7187477340cb803e0054762404981c61b34073861d0c3e032c2ac87151f36431401b8048819703b4065855b201903b606585b50b620d3c2ad88ac8197039c30f817301c6032c0eb81df233233ec38791f50cc1032e07386110c3a038c065869b01da08249b690f913963b9c87440ed8d9a448c30e8ee72349032e073861f02e617ac30880e30d2616ac39b8699269609ec67d870f030a46a493f88990f1622043e2885724d6110420887e100e2032c02c874281d700dc67d40e78c3a07740e980e701d616dc01790ce81d7056c2da815d1e51039e07581dd0396076c0e9861101c603b40738c531dc6433c07186cd00a609fc16f8c1516a103b607581dd0d3603b402980ef05a64072077c0e303a6072c07786cd182a16a2077c5871cfe2dac16f40ed83ba074c86740eb8c2203ac2c4861f1b3903ae0ee896500a603ac394872506ea230c46740eb8c221adc37885ed0c3e4aba073c0b901761a42071c6cd01c615646a240e381c616d499340e381c64c9c2d8834f0d35038e30f80e311ba41aa071c5cb01c617b4073931f25bd039e30f89bf0c3a065430880e30b9617b471a8bed004e006c33789bf0301038e2e586110c3e2f0206fc6cd1d5101262f5861108aa012462240d9a6ce25c206bd207164d034e2b084aa8193077c0e68685135a030a063cb6f08f62e32042ca8304362622022c0452589020637d89e500a5011606380450e161b3406480c7008a020459f90208103020402280c70e1633ec0428cce818f430406b8b37018e45d443090db010a2c349bf8b192256034a06bcb37018e45d443187f5008a020457780851136185456585031f2a0e8c56f81092041034e0228b370d9a437c19e807f019335d481040c7966e011436680c714764082063c0450b960214586808115de2c648c280a322b102764cc8052810b01143668085182a2c62042c08115de031c02280850d9a40842aa9123166e3d2457f809d0aca4b5a04ec08115de1404063870310c2436c559808515be011499f8477013a2caa063c045010a014c366808115de22fc2e580c7166e4304104820b153a305458c9185204208c47a4856515fe3e646ac865115062f3c75a40c7818e155481040c7a1f2011204dc565046102264218258810b40840428045a58a2c8c0228aff01022bbc27b8f6d10c61fd40ee8b19231a2b7c26c886b10420c5c0449073166d02260408b23008a2bfc57784f71eda218c3fa918d15be136445f8182808b01140448b18808b01140408aef1646026c1d383e11595011659580451646) (q (ReplayFast.packedGroup 6 0x1e626c805713ee117c1f0807909b2046c02b8a33149e3af41cd83a91ea62ba203cd1f30236117c75e8cf107363d4c654405780f2071402b820304c21774107405780ae098448a4057a2ea218486d805704c2090c053833315264dfc4c78ab304ca197454e81ff2125029e79e805780ae098403c8243066647547a48a9080af098448a805704c2090c8ea8cf1067d015e13086fb00f245d412188630666475444b8501104e1f0469b811f0736029c0bc82651566015c73b8a92814f25cc7e98619153101e627e81c514a60cec22f807918fa074418b876f125101e637d845f00f205e47ed865110c621a4413883d0e8e49a434b80a7272602a48e989848153117c7ed86510df601e40bc88690e8e09b434b40a795664a740d8407988be3f6c3288def156616f403c87031ef6218c41e826880f306e400fc3170edd00761aa8f14802b01e403d80b901761a32003cea307d5000e003871d0005001e8068003002a07640034015802a007a001c70b00ea002424d86cf003a143c0f083930152167407d855f0de23304001810b0c26322405990e9014e29ea085c6f10e1618a408587bb0bfe1c9a001c70b00061874085ce4d04fd03ee1c9807519f61ef2054c50f21fe1bc424d818f09de04fc61b401d815200248a6801d02c502a68a68936803b1bc438580750012126c3678393198204341418281222e0074089810b01520bb407d80df111d007636786f10e16126c88b896d00a2344c2f4899505da0074691410d8a221c2c1c9810d059e36ac563896c821b1c2c1c98a2a81f71b3c01482ed173249ba05bcfcb0505024e22c848880eb2d3c24d914d1e3203ec8bc80751cd60f6c12e8a4701260bd462640939a320a1203ac3e107b6126c78c8b4f229a371c28680fb22f243ec04990f3021600243a7807503c20b4408680b7026a324c4584135935e081c46f9010816f002459680b7112601dc46b410d80ea0b4428681e107c20f6c07d8e5d016f189c523825c80eb126c78c8b4f229a371c07d80090e9e0f848bc90fb012643cc08580750d9e058c08686eb0c4202a405b410d863e2cb464989c300ee2db2049c0fb21f62d3c01380930c3e39bc1ed825c804f009c0aa409381f645e424d8f19026a007c60b914d169e002408686150e66024c0d98253029e079a086c50d026a078415f401f803e38d408640fba29a03ec80641558bb205aa07dc0750d9e1c540ec81c9229a2d3c7ec80fb07620f0424d8f190aa205c49d7815482e3084c0f9816b84aa06920aaca9f07ba030a07dd14d0a1a2d3c07d89af026a078449b4135a29a403207dc0750782126c78c86cf12d61bac8a68009078224dc103901080eb14345a7800909361c3435a86bd0d821c3c3888fa71fc2485c03f8a1f229a03ec6488075050903ee386870f242e05c403ac4011191011e8fb8212801300240218075177211ac02380fb07ca04d4385870f261a41f496681c10e5a0e1c67a413587ca1be424d86cf222e23ac7e4836904b903ee5dc846b0d9e2d8c1f587111ddd011e5dc846b0a2200240218075008e1be424d86cf169e0f841ed839d0d7a261c98681831f4d002600483ff01f500260048511229a01d437c849b0d9e30dc26481130e224ebc60f816b1bd241c207dc009177211ac288804300ea126c3c7934f14520e2483880291a92183c0258f8b149a0a12004c511026201d437c849b169e10dc3af83c90012054c07d831080134ebc0218075093613141b383890aca11ac6a483d3026a1c2c3878987261a002413f82a720fa070467a413589361b3c0aa8498816f04d415d404380ea064475b8043026214447214043841a01d40c88eb70b9e126c37c8c6307821434733804315ee04fc7f680b713cd083603a81911d6e173c24d820c8323144438886bd006e1c3c03a804709364104264921700fe261c0c1cd19236104d600c891c822b038c806407585d201d44e7811500ea1b041c980470626358c7fc8bb909ae264c515411580ea0c5c0c18f3d134901d636080b71c3a01d458283131cd63f1c221410d84264eba03ac6c1071d011e023810d05d60ba403a807b072200a203ac1350d9e01d42638d4480eb011c08682e905d61b1432680790052191c09a870d0df2126c3678ea107ca04c48a68bb903223f0c03a8115120e093c0b0c3172019045637c80a880eb0434362864d00f2011c17482eb00520f6c6fa86f9026a45340c88bb907ca3a84323811510523ec403a8b72822b19b41ca404f80f61c7a023c135009e011c08a855d08a9045609a811502c2143c11ac1e12019058609a804d022a058209acf3d021a04d4362849b1ada43cc3238251021a04d400d801505d209720d2c64910fe193209ac10d05d20bac09a93af00520e244b64161935e24da09ac10d0d8a23dc4b6810d05d20bac38684bb04250436086870d1d6e04c44b6851107fe0612086c6f90e1a3adc08685d70b961764386849b0d9e02a49d79070821b1c3475b85cb0bb223ec37c813502aa08d40c2810d034a1be41ac8160821b043480642358d9e130c6a241a5862a4e044ea416d8dda295a0aac025002e007401186f920e205541ff912d14f205b411a815302ae069463b4235894e0bac0118e15041905b600b801d004605b401b895c82ab008c00e802520e2005c37c820102aa054c0ab8c7707fe069623584a705d6) (ReplayFast.packedGroup 6 0x124022897d13f60ccc80285a315f9064e965913b0ae64122065c61505e21564064806710c61f043fa80cb16062bcc588912f24c6434a065c55900920114033886121b648a49938ab281933e6c024804500ce21a43a381a324e2194434b82b30e16014c0c9900d019603220d1c70b06b204360c9900c80cf019c08640838dfe45d436b8b0300cf019c0418e7b001245d48a6891a8107019c00482430346020c03380090e0645d428281ed07c207d20f6c1a300ce002430a8cea8347020c033800909361b3c38184f10dfe1b5436891751212297c68780570a0a346c63981a3230207b46314083803e019c004808280cf1c0c033822f0cf50836280907e80cf097c033820c84bf08bc37f86d5226509662828ae884ab082c8268052841b0834117c1dd0e061bfc36a91750df6007c62883e1196d08368ba907683eb2b1402b8a2c83e71b3c88b92a1228a1332035c06b0b89079e0358720838301ac6ef41b980d61eda0d9c46f0e46285a0d3c875045d01fe096807e83232ccc95f418f9f8a07d20c5ca470e664c4a0c1c62700da18a20b8cc2f18063042050c70d006e02820aac9b1026b0e944a2409f8a420782003cfef0e16001a03bc077161a2c4403b809f1a2e188c587409f95822c3488f861f03a22c1c22f803f1db901de04f8ac101ba2aac09a8ad508f604f40e98076826b037458790b3125604d40aa870318fa140457a8b4f15cd0556587927715ce477c4318827012e04245cb8b070d46108209ac0dd216624ac08fc1d3224d041623d813c81bb074433b892a813f2b0489d806d155501de19c892a80e33a444a9826b206101be07e80dd0aa215540c580fd0d5633fc06e85550da201c4037809f0aa21bbc0168c7500ed00b63808863202e20f455990150c6e00b408283351ef10416546939b153101be038806e81bb01c437386ef21f2189a04fc6e702f101de385872b178614ec38a40718de601c4377888f06f607640e481f880e31bbc379888f0d561ae41be80dd00e201dc04f82cd2246154c1cc811f0e56153433a8c86813f01dc03886ef0de6041400290f901fa1bcc2a98555013e12e4810409f813e086c37785550de61ffc114409f8aa603f44b7407780e21bbc3798105000a0df406e86e70d561c2c03b81d10e2a154c04f8c3d00dd027e04f820f04062cb4504821b12263d9208fc597132501de37986e7150a117c53e407183ba01c41be86ef0de6223c0e485c11f0101c637986ef00e20df42b2872b0546037444782db0cea426a038c6e7026a262c37786f30dce0414002813506fa01c403b811f04362a1209ac6f30dde01dc3dc813c823f1b9c3778b2d04862eb45844077820a2bec08f800480e301c403b86ef0da204d466681cd247d04d600286f3023f29dc10d897c80ef1bcc03886ef023e1ee45bf89d900ee33a208fc071175a04f2039d06900a501c60e88c3d0dce1bbc03782c901ba1bcc447807104ea170464387c9220a20cc8539079201e0cac5a540718dce1bbc35b90f90bda18b41e090690ac501be373908280db149c0f0406b82e2047c03586ff023e01b4453806f00e601c434f86d90da61b5445d889d116e231c7ed8ea5272619442b28ab3102214e2036c11f026a01b436c889c826b047c0359175118e047c03588a7026604360e6870280db01ac37f811e80d7229c431806b021a060c09a8f3d117222cc08f845f107a2b745598def0fce45ec77986b10d5e01b408f88c7070622ba036c07300da34d209ac863026a218c0aa88b9107a2b7455941558d9e218c3e0806f00e61c340c78def071e055446d88e30a6a2a520c7c11f08be22e209ac7c10269060e022811e821b2284431810d0d9a20f408f86fb00e601c40bc804902aa3f6c6f78f9f0ca22acc45d85c30c810556431813d0f8201bc03988c70a6a055445b410d8f821f0c0c1810d113a063c463410d8d9a01bc03988e111c6012454a8535021a236a0c1d17b0f823d5c5ab813580de01cc09a406b90c61f04453811f00de01cc035845f030622e48bd8f5716ae04d20c7c06f00e20cba0c1c8630f8601bc038889d118e0cbc45041359166268c45b406b80d60ccc450406b914e22548bd8863107a01ac56e8ab3026a0774039806f0f8222cc4d188b70aaa047c09e847b0a0222bc69b809708560e6c229413590c61f0403780731eae45342bb88c7116a04f4698847b116e12a4457406b917222840358333112901ae03581351bd6231a09ac86303062acc43090db0f82047c035806f00e604d409e847b0a6a22bc0d388b6826b22843668a3b0269060e41e8183170619447ed88c68307047c03980710c79047e08f88a702e30cc4450411f823e23040b5c52503c1047e08f813d118222dc0f085210a4e3ffc0b5880f10021fdc45a88ab116612542b391ef076e3f520b5c06f00e6268c86a88f082ab3bcc09ac3351109047e46086cb021b3bcc8bd410b9cc6005205cc11b0172157c3678d45040d02e605c810b09b2117c37d8bf1021a047c5f78bf4823f136422f8cf117ca127c7b1410d8216117c37d8bf109b20e847b18ae88217042c08f810d09b2117c552845f136e2a9a08fc2070e3a046a086c45f00f22aa4085c11b01721364103865b1cb20e5a05cc33109b204f40858a8c80f304f403c80750172042e22f8cf120fd02e622f84d901532a94053c3311519))) (q (ReplayFast.packedGroup 6 0x41c0788109003e03f489380772589041e07880fd003e041a091c50304b1041e83f840f020d043e09e901320fe33c40544107a0fe404c6388f6307363b6405440fd83a6030a078c01f0ccd030e00f900c8167007c0b140af827a01de23d80a880e32f4c4bb402d9d2201c41318f76803f07740168379005a007c0cc90f900ee014c13f82850896062a04ec47f1d5901de03b802d0332007c104835d06b6027403b802d033239ac00f85cb06b6076463a8b290e490276989828101e225a2016c077033200b439481d11a3e000c2b2809d202e140480a409d9e86405a03bc01f0332002c37786fb0c5a00b438b83f300ee1bc40e89017175a18da045d24d0349022609e804508f62b6200fc1d100de007c03781dd005a07241df405d8e4e33dc66e402d805a066402e802d08be0744808406f88be4042016c0af01fa1bec016806f0a52187c07e8b5701862402037c02d0d9a04cc28b8db71c0a0d74044806f0aa62cfc6b585c90a95022699788e91836022c636406f8de21b34385825b08d210cc1c686790c9500b6366802d026636dc17085930f0201bc0298ec1099e31b2037cb3f039d00b6044809d0c2a187c87c86cd039a3bcc07e80af0aa601bc1ac8b79005a4082037c5530d9a3bcc0378727107602cc15482a321d2245204ec6cd1de602bc3668cff02460cd408740898df6041c0448053013a34443164089820e1bec04481290c590526043862c821f2a3c5488a8b021e2a32091c9251246249c494810f8746043a044c0fd0d9a3bcc2f580890c3e048c09e8f790089048e30f80fd0bd6022409e804508f617c2061c6cd19fd02be2a890f8809306ac0e040418092002c091805902c6019c89388610ffa030c05780410c3e18448068b570292306456d414982923d5c806414998322aec568923b076e2b4a091c61d00164baa08acaf10d35016602c80c31e8a09d46fc40c380160452050c18d12e9016602c80418212010202cc61f0c3a184406180a100b2055c0ca40a18186012405780a081871874005831f0c22480c029861f0c3a18440248005029a26cc0028b2d04362d9c23b8b6c8143038c02cc9af0c3a002c8674041a01a002e02082d10d36002c731831718590106168846d0d35002e5a986110016030c02086cd0552059402c85eb0246351467d842911160282091c0590082038c30e814b10a227ca02cc61f02ca0b44020800b0c2203ac15480e30186398c02486cd148e01640af81530e8a4c5420b844f04161c54774856280b3187c30e814905a201040058611055237c4024813d06de1a4c36682610f223eac09187d706da3a8c0d084e111a6302402c80d1051611cc0dc41658082002c1548a451879052630f804101c63ab2091ce6313e6072420a40eb8552421452a400b80820b440718a2b1fee187c2f5804101c61874308814905a20a043a28049027a030c731836f0d261b34130803701d636f438a869b089226e4214912902ca05fc46f879108da0f5c2698691050e3a8c276880d187a057475688d3181207c4603800b05e6048c3c2874109020b120f8c50518a207c42b489dc82cb187c01282048187187c5ab86cd0e1e45241948b53045e1b343878f3d018605948a482d11cc607dc3378c2c845f0ddc061cc3d062e1c3c366914916ae0ca461e82d11cc60c744f9822f0392172c5208253018508be38786cd16ae1c544f9814b16a6291c38786cd22922d5c9b6832883ef4c4c8d690a5173d01067318040838b07140f6c10910c9071659581a388f62b6a0c9cc550449020e38b85bb010621a441b8e46831b47fc5374167809202bc30f861102af1bcc52c410d9eae2452083c1070c224d3485a41079e8a01243788c65015e0a9c0c68b4c820b019c43192750207209c0aa85e31d1a25dc06b897b1a4a25e2065ca0113f227ec4db89f681930c5c33340878c2a032408380870aae0f1c78440878c2201140818087066e068c55140878c2201140828f05019604340438ab2819718440658044810f38d406481070b9203d46f98086821b03240838611008a040c2e480f500ce218486d9229019637cc10481931c3a2782083c611020e0112081c10303ba041e09e8b33027a04142e480c901ea019c43090db173615741e384a1021a37cc6e18109020e00dc4cd8f9d02ae0ed42138ab3247a167c91490ad1e4e0fdc567410d882604f2082c0c9020a3e7c022810d027a2ccc23f80eb167e340a086c70b0192155c67d4105820607b438585c9019203d40e28105027a059c086900c82cf11ec4fb410d841239648468166820b1c2c08640cb93ee11e44fa40c9820a03240658615027a1bec27c806710d620842d785651d4a07b612b8666820b032430a86fb09f2019c43588210c22011409e879508fe41cc56740cb8c220114064813d019604145698ad1151a0cc479f93ad1549032e064813d1816019c43187f503da032c081c6110089032e435882120e611ec56940c98196012402280c900ce218486d88630f821fd408181ed03ee2b4c0fa8ad483ef019c43187f50192032c08181ed0092011443090db0f8207dc5728af50c2a0bc43be8abe83ef07d4573922d0c2a2b020fac573244a14dc59c90d283db2c0c5798ae3245a07da0d1c4791549032e065870f15f9032e02480450192032c1699113034615cc4fe897f066640145e28afc8347) (q (ReplayFast.packedGroup 6 0xc434d86cd00ca12fc034c46d134d0196028803100221a6c034806500fa1b2c4c5407d80221a6c328811900fa0294367807713561bf44348837019627342dd85f28197004436686cf00ee046403e89ab0d361b2c31580a5037a03644d780cb00221b3c03b89ab0dfa218c3fa869b0ca21c4c365805712c644bc13f839b01d6113206cc6cf00ee004434d86510d96036402b8963194e26ec90c89c481b3004434d80cb8a462dc2052c6cd130501f6008869b0ca21b3433586730c32180468b89830d961b3c03e89d1128627a203ec6ab0d661b3c1038315067a292c4e9817d13d501a64be80110062019434d4063802217f2028c03100221a6c38986ab0d961b3c35884f10b6e014408c84ef138e018c032c11d0189018e27886ab0d62014408c84ef0d9e1c4c2db86cb0062004427c86190d9a1a6c25f83f080a3004402880cf01a2350a028c06307f6019402887ed242a3c5c034814f02863642034c7131b9604ec12540659bba050c74540639a66050c6a340518b5a116c01886930d9a1b3c244848707e60fec1fa843b274500c603e80110d9a1b2c9e085ef00a2018c0188d431c9238b406780651ebd00c60318051278201f401880a5019501968dc875100d20192052c0cf01ee345c00886cd041e315c0f185ef00ca1d448dc93b1014a38a2065c0631312032c9e0406380a24f0403e86cd0d96031403180d90c5e17fc1f084031abe355c34a81cd1669036600886cd041e315c0f186cb047638a431780a587e60a2413086cd0d961b3c6c18e3927561d443ad918b0fe209342ff83e10806391471f86950446317c0e68cbb1a3a13cc671406380a20044366807d018a083c62b81e300324f043658d431c9238b473280cf0c5e320401983f305221b3410782610bde004436585ff1cf2117402f8751231646e40c48219044a0d1417793bb1cd1014600886cd01b2083c0f7924f04c21e9c02880631a8635dc06d8e6c80c7018c06c81ef0f4e0144366820f04c2493c03e80a5047635c471c80db88820fdc70040a581b2493c0f787a700a21b34107826127821b2c6958d4f092e11043b3862f0fe20fcc11180a480c7036492781ef0f4e0144366820f04c24f044c480db01961a5403185ff1d55018e03187532412125c2ff8d8c81b700446a18d771cda088403140d9802200c4707807d1c5a07946a180cf0d9603149e085ef0d9a18bc1f984750ea246e410f85ff276900c603e80c513124f0401880cb8d2a02962ff8d5e80634f0403e80c5131200c434a85ff1c8900c69e0807d018a262405280310bde4ecc8dc875101ee16ca052c6950149031606280cb1a7208ec70340cb847a332a062c0111a86383c11c8e2c814b17fc712407d8d9a1b2c302862680d30fcc317405b847a4b3a01ec0110f12383a00dc1031a9e00f469c40118022031436686cb0d3218ba008c0c50d9a1b2c31580cb00fa031400886cd0d961b3c317805b041e398400d8d391412289c06c401b8d9a083c06280110d96036c9df874500d2041c00d810507d2029480e8451141103666ab815d1a8d032e00880c511ba01f438986cd0d961b3c317862b00b64dcc10780d91fbe0f3c08280a501962822082c07d018a345c00886cd0d961b3c5178a39146a28dc0be8a3080fb1b34130820f00f9040e01980311c3101f603e80c51a2e040c3aa87451b020fd40ad8d868207098403e81051a5634e436682610d962824367807701ae45d443180c500221c4c46e93cd089a354c6a78103087a2b62082c0c51a2e004438986cd0d9e03641fb81051b01036606286cd0d9618bc34c80c51a2e0fdc1fd80c500221c4c36586cf11ba4f342268ea71062275a03ec26100fa03641398e1281b30a746ed407d8e260314008807d0d9a1b3c06c81059fbe0f3a06cc07d018a004438981171fbe031436686cb0d9e1604130807708a2041406c41179c3209ac72940c586e21aac08b812901820a8414f81df0d96052c06c831f00b639f496980c50249052e35586b311c9045e0ee837b0022045c2018e86822f1b2c36781168253450402d92d28023004409886b302520044099c37b06f2330a083c71311210046083812906f6004430c8d170d3204a41b886cd00b6083c36586cf1c263a3c504845f15d6140c74381290d9a016c1078e1305aa221c06b84df1d161c641bc8e7c825304a406c805b020d036609986cb063e1b34367820f1c26282410b80d900ee0dac06b83431cf904ce7c180bc82531acc09482a1053e3e2a094c10700b64502083c01107c22ada008c6cd0d96004431340c58d5e1aac35982a10189004600886cd0d96101431540c5a6520c340b140118d9a1b2c31586cd00b60314107801106e20b3408386cb0a2e07740948a091c0e387c0a685ad1c420f744c9412980b6117c36690ae818b0044083805b0d9a1b2c107831f27a60014709823924710046083805b0d261c4c36686b30d961b3c6568f8b041e0c5c1508011248a4074062862b0d320fcc39c83db08aa422403b933b141207f470d8e191c4a24bc7054107853e016c11980c90d660d4c5e340f787e62ada06fc25326520a0200bc70d0c22014c2f3807b0d9a345c87988dd0722320c301860501be445c00b92e70052133c97280f7210e40cc26f8231202e11fc8104017802e303c17640fd82ce02ca03bc0c300ee041c02080f080ef) (ReplayFast.packedGroup 6 0x6d47f68e1d020a34841e189ae8273014437c80790e16007c03b85110012126c73d81f31b6a26bc2ae894d0785014603c813900a201d403e80ec8273014403c811b14fa0f8458f8077164e260c097d38b152d04a62b080dc824b0b8c01e407983a2049402881d300f2404a092c1d1229a049c1068124824f074c09e4125a29a074483f901303a2453403b806710c63d0c2b281310df2243468b8517179200f42b4907682430e8c68b41058e1e1544082411da396469208cc52503a608d2007c07d1a2d001e0078006822f003c4f64115801e3a8a086c00f02ed041e0078956820b003c3ae4103801e28ea07bc00f182903d60078c2881d7003c88d40e5801e3bca06ec00f1a89036e007812681b3003c9af40d5801e0a4a066c00f21d9032e0078eb4818b003c6ba40a5801e37a2049c00f05f50236007912280fb003c59e83bb21f615740e1407b82e60192010c05100420f1c21b88dd226d01be0078714804301bc032805100f6008448a407b8df6017c797817880df1c7437a406996262e52032c06900a2014c032810900be345c17e824308fe4302034c069007a014402987330736172c07a80650212345c8ea85030e962522034c0510b9603d403b87330736014c032810900be345c215899d135207ec034848d09460d0437f886323aa1fd41734069801e3d1c386840b11a901960288d1700ca014c48a82d31f65019602f902080c7017c31640618aa600f202fc0510082014437d805f00ee018202fc05100be1bec0868061832a245202fc04100a3014402d800f0172046c51d816280b7404c028c45f1a2e4d5402881d700dd0146007801f164e45d443090db027a0144168856f007a1c3c38a855308ee2b62028c01f164e45d443090db176204f400f8b27215e013e00782d10ade3bcc01e404d827a13fc25a403da2760374555403383ae04f2018c00f21c500ae1d38d16804b288c0274021841608241c78e2713c1006e2fc85f70e323c32008c6151a2d003e010800f00221a6c55b400f803605640074021880a003a00dc00f02b63a1c0078251080a3a04009c3f51a2d003e05280510aca00c400886cd0d961b3c00986190d361944007877b1be234e413f8a0900ee017a007c0310022029434d861900a21abc0da801b0e46003c47b867103b24bfa00dc14b00a206d400980a50806355c018846b00221aac9e9837d136a07740a781d91a5e06dc09084d30611004e05283f300a200c434980110d36033c30c840307fe00841ed80131d4e39d4019801b1c3e018c02d81470eb23abc3a080650586003c1248e5b1c0a03aa00dc0111cea00c4052861907e61a4c366820f110609848bb8e3e8027008426980a5002200c41ff869b00a21b343678121002600940158033003631346d6820f1f9201ec7de4025802600842698121014a004401883ff0c32033c34d80510d9a1b3c01e8751237600941078fc91106098403480611f7a01ec0268c4c80f701ec04b808d21e646242ca867080c300c434980111b4621b46cd40258026029401083db0062004434d86510c3201442b286cd0d960094032800f04923814075806080cb00c4008869b0ca201442b286cd0d9619b4322806184fe282402fd04501ad0096009802109a6048405283ff004a01443898d991b7603946f28ec90376150c0cb8454807b02941f9805e80270084269803100221a6c05283ff0c32033c012805108d60fcc36686af0d961b3c030877b1be20ab4009801b0c9a09fc3f68691242a01dc504803c80c3029406783f300c21fb490a805f00fa006a009c0a5002200c41ff86190d36014423583f30d261b3435786cb0d9e1dec6f882ad0c9a004c13f8ebf25f201dc50485db1c3101860528031019e0fcc34986cd00c2083c130807d00d2019405283f300621a4c008822d1ce101a605283f300621a4c008806880fb1c4c226812100221b340158033189a34646d640699cda45dc71c4065a2ee08b471d4061819e006c062806500fa035405283f3018a01843ac87410ea246e48dd80310d26375470d8e3b01ca0544180821d0f6a37ec1778e571d2a0dbc6bf4065814a0fcc008801b018a00c43498e6d1c720a2c8bb833700c90086052801100620ffc2018619019e1a6c012805108d60fcc36686cb0d9e01a408e934d004212fc00d80c500c21d6c3f880cb138e004406780a507e6006c06280610eb61fc4018869b0d2616ac04980cc81ab02941f980cf018a01843ad87f100621a4c11640cd9baa38ec7a888cf1d29032e05283f300621a4c753822d1d5d0096028846b006200440df84eb0d3601a408e8021004a04e406581b30295032e467814a814b029468b83fb014a345c01880110d360fd41288d4e814b02940658d56814b014400886cd0d9e11ac01a80cb1cea3a9c1e793cd0712267c21d8d8714d6029406a8e1e81970144018801109be0452052c6050189019606682c680a3029400880310d36019406580d902620c9c097805101b6345c28b90070286076425840db802200c434d80650196036402883f704a2138c75340d98d561ac44c88d1704a20fdc6e940cb80ca014406580d90806376206cc14500a2050c74340a580ca014405240cb8062004408a40a59a6605146ab407d80621a4c0088d43028e39c2032c1190062004434d86cd0d561b2c3588065132217fc31540658022)))) (q (q (ReplayFast.packedGroup 6 0x42409e80450d0e024404bc47b15c5024644d847f2172100c68b408f83d62b6a041c041003a002c00180e312290106041801d0082199a041c047003a199c962900d021202ba03cc0030a91015e3298ca0809f179c37d862d1c2e28fc0658086808f07740e5403380fa0082017c5510e1e33ec00ec01d003f0034808401d83a200ba001c0c30006007c08f4003816601dc00f80f1000600cc027801d008e0cc46d092c4809f03f4019404780ee03c4001801f016600cc00e92c5003e36ba019c01f005f003480940278a023002007c00f0df6009c0178f8f17f62624019807d005900ce01780270df63e3c5fd8989157a003a017c00d1305009e0068983001e009c4bc802f08f62622017c077131a003c2d591d122b2218486d885b122245840278fc0804f216c48881091f81007603e86fb0291005630f805e801f458409e897303ae2102006c027201a007c00e806710c6009c3e08015001a127401e849b0d8612340078577202e0f6401c400f803a019c4318827001e009c4d7820100ad009e00686bf06260052006c01d001e00344d780150222009c00a800f001a26bc0338863104e08449ba4027801a003c4d7871d00290036006806710c6209c00a82010bc60e6c7f8900c801b019c4318827001e080c10081b1001a003c00a8203005e019c43188270402178c1cd83a51a2e007c73380270bc21a8c3e080090bba011c2a8803d163a3342013d0fb004d00be01981d1005d011e0238202805f003c2fa4015802a007608d8207020602e200ac5dd00ce218c3fa8097002a00bc5a1801d152100be0178033801e02a2017c09700ce218c413802f00660ea46bd869d011d00ce0078203001e019c4318827005e005410085b8805f025c007801500ce218c546870d104e33c42168a95040200bc0374015812e019c4318827001e036c00a8cf1085a080401989ae802b003406b80db00f201dc00a809700ce003c2ee86fb01da0cd4492817903ae020c09e8adb1e92174456980a3007a080c25f8555019616440488dc901be0752076c077001e2b8a06dc0970bba036c4db8331003a2aa206dc00f0811035e04b807900ce218486d8863107a003c06b80db0da603b4079833117fe35841908dfe81e70cc45fe40ed8752023a06dc0d700ee30d406b800f00ee019c43188270bba3ac4198817081af2acc0338863104e003c0794097812e003c5684097a02a01e404ad07f15de075c23d8ae880f301e483f809500ce218c4138097040238bc03c800f085a035c8c9879f0189035e0078aa4812f003c4d781d3012b003c03c85dd021d01e6007820300f2074480a40798402003c033886300f2345c7be83a9104e18646c98ada80f3019c431800f0406080409a8f7c80af38bc54d40518ac2025c0cf806f232e071a00cc8eb04f9003e00c800f201900660948050801f074426c80510e1a0034018813d003e042c0338019008a152404188650ba2003c0bd802d88fe345a007c03d014611fc007901480331364028870d001a00c409e8181007a0064016833d044d006609e801f00ce218c3e085dd003200e2028c4d900ce21a40068ab300a2243c02884d9156600340228765003e019c559800d10c6209c758839b0362080441e85bd0c7e1522028c4d900ce218c41381b1040220f4559800d0b7a3ac41cd863f201900e649c8aa102d22c0a016c06710c2436c86f915f212e1944092400d801a17740168057041e2acc01780dc805b003450286670bba11440948914801b199c22f806710c6209c00f85dd1c5e035c333845f00ce218c4138e2f04023ac41cd883d040600e402b8e37005a003201cc051007a199c22f806710c6209c717803910c2436c3e0801f0bba27c419a868900f204f49bf909712b2471c19181ff11ce4ee203cc1d70ccd014607289148073199c22f806710c2436c431883d104e0bbc00f836f00a2011401c85bd1c5e080410192070da619548b98dff1ac24ab42b281ad02ea103439f848d0a5a4e1c01e40398cce117c18b866708be0114028801f00f2481c559808314060254002895900a2199c22f8045003e481c0418a030bba114403388690e8e218c3e086fb046e1a5c328939f171e1e6401c803d081a459204ac8fd156501e633385dd0df6189c317805108a201f410786fb273e100c81e81dd14790146333805708be019c43188270bba083c01785bf01ba06c2016c40d048a25ca00ec0791e4600660768019020a01440988095005a007406d91cd266e0f842b2813b1a2d036e3028018805b0d54115401d82b602540e481d901da0064028813102661da400e91cd0c12036a00ec37906060f9c00e89691a9a23ac0168ef1111904ce00c885f00a103b6028807902c1006600c809580f2403200cc0ed00a204c403c831703b2025400c82e9195a04cc6f8873d01330264142409580a20c5c076813100f21bec09c8095181a359204ac317135e02544ea828506f2303a09cc051062e04e40a3c2eb260904e60e48051028e04e409886f900f21bec01484a5042626bc47c8c0d1fd9051e73780ed8272014403c80ed028e159414b803d1762015c0a585691415052e02b8ee51231051e082805100ce21ac41080791762015c0a58ee5028e47620a5c9171232051e28085ae8277048c7a1813c81db01e407641058272014409886f900f214440048bb90936) (q (ReplayFast.packedGroup 6 0x3d5c38580cd0c46345c013849f01ca00f483f8491002e002c5588aa501de0132013c61d20250096003866711b20c6200dc00700360094311800e804b1bcc00b8a59002e059c6fa862a8037001c01f900c800f000c37380170c46001c00d4023822a3522010c14f0286085200dc0210036000c373800b1a3e0b746b7873a8043000c46c8021016a02fc93c860703f1008600186e711b20784383805d0d3230b200dc0030c46005c00186e7003618e200fc5210005006e385801b1b6d007631180028037045476d40118b2600f2001c0110005005e00b86170021005e30b8002801704643858011018a002a008c1d10019000e00192ea801f000c4a0400d800624da005d0cf0007000c00d801d00b2006c00e800b001e0034084809515a1003e001871d0019002e00d801d0016019c0068109004604f4007886121b6005c008801f0042025c00d801d0016019c006810900a6008c09e800f0412000c2e58255014643bc04d803c803f11ec00f4023801a040c001400f803a003400b86fb1dce05e2005c01d0036003c005804500360074007800d00064ae400b8109004204f4280847b14e62b8c7d68a8c8043006c00e800b001a000c95c8011038a04f2007c0110df6018c00b801d001a0fcc00780e32589003e010800f002e0044001801b003a003408480530df60c7c65588690f424c2c13c8275040209840c382bd0482214c7bb40218006006c00e85cb00220034084805311fe1bec18f8005031a003a00dd32d0019005e00680770e3a000a006c00d2022005c001891500221bec71a900d00160204010908b0036237a010c0c30a9200848068915002e030c005802301ee04f400886fb02f2019c43090db0c6e496c0d140238df605e4033886121b6218c3e0803d0a9207d431b40218df62454806800b02f2005c00185cb0186019c43187c100221c340218493006200f458e813d0072028c8778aec803f2b6c5718a8d14a22a9200dc3db0c59005e00b80c30a91005e0088017135e3f148b48915001e1bec00f802104522a645368005236e0c7c4348861001620dc8a78179003643ba010c011001e1ffc9c58350803f0044007800d163e04bc53e40178022003c006803300ee005c00f8b1f14fa04bc593401f800610ac01980770022172c123805f0925005e48a80030e1a00f400b82d300061c3401e80170b9600cc03b8011027a007c4988939124e028c8db401f827a0044001870d122a00f400b89bd006601dc21d9169001e1bec00f8a87165e2314579821b236e1244280800510c60c7c3fa800b14ba12d431680ff02022a841f9806b1d05007e01e80270022003c53a8a8f27162bb200bc00d00b601f403b8aeb00622c9c013813c802b174412993290cfa0ac2008c00d0022005c001801500221c34066801e802b004400690af002200340018015002200340444017a026075c80840158cd62d4c80940118c22000c00880870c2a1bdc0108053002a082c01191fd094601dc33285ff25be03540648016804700847398002802b008402980030022185430885d100460054027808a8047014c71a808721160f9446f402180060044043908b0ba2008412a85ff004a2f0a010c0030022021c37b802111fa32b460786c701aa17fc96f40218192004200aca3f1689004630886fb0c2a345c008813d08fe05e2008c1dd0c2a00440108d170a0641fa008c6fb063e185468b80570bd6004403d879c8023000c30a851500d1000e00e80a9002200bc00e801100461bec5fd803d002a0074011804700ce04f443090db00060194084804080cb444c44d937e808701f4316404180e604f2011c0231e7a0042011c079007a0054033886b10420044023801d122a010c0e68d41027900560088041008e0074001800f004201f400a802300160242011c01d0022008483a8003002a007400880210c3e020a00ac01d002218540104011808e0074011813d0df6010400581790022005202bc61500c9008e55980032226015c00a8047003a008c54a801188fe0042011c655001e40140118e4b13dd015e00e80150c22430200ac023003a000c0078057011e00546558861084a2f6486d809d17ae296a04ed0050caa286c0ce8a0e811f015c05981ed0039015e05980030046010400e800f00ae002c0849021011e2a6a02bcb89002a32ac4348861106e453c04e80b900ae02bc5098b1514d102e65308a651422499c50e409d813a0ccc5ed926d17bd02766558869106e2e2402b8b4906660272059c0030046011c00e800f002a0242057ca2102de283204ec16f17c1024637d813d02f22acc23d8adb03d62df4063408f83d62df4543405780ae07ac50a4083a226424c49981eb1269008e001801d008e020c01186fb027a05e4559854903d6219430a809c8047010418b802280e71bec0bc8ab308f6023c57140238006011c00e80910246073468b8615004601cc2aa879b0166042402983db11bd01ce00e8047012201cc41f8053041602ca039c01d008e02440918d1700e607341ed80ae80e7048c68b85cf00e60824059c13d0a024752057c091039a007402381231a2e185401180030082069c88c81370b4a04c437c89670621008e01181468153185468b80470152020c02240918006011c041801d001e024430a8d17008a02a623f813c812302448609113212607ac9368a048123) (ReplayFast.packedGroup 6 0x418c14c8f33019e015422e85ef0566018487a80a9013a29343548261002a42f40f49189218e160c31a87af03263b5c3e6834b0cd10036013805f0052056401980030c0a005c2ff800d002600d478f8f071e82018487a80a9013a293414e8261002a3c4c8c481e91e7231ec3f28582802700a4009403b9196004c44c4003804e00a40ac803300be000c03886bf0d82232c009810d113200ec3304071819a006a001c003072500362a0800d057a310c64d81211961012e025809e80bb0f3c4c4854123c9015e0278026806300c403c40518d0611ac041402780ba015c013403188f601aa013c071008e009c00392d0804f01c4052805d00620144013887700b90146013805d1fe601c400392970105009e028807100f60d841af805d0062026401383e312d201c402e803111ba011c003844f25a101ee02e803100e22bc403f407180ba01f40408071011e181403d40718102014402e814500e218140444071816a020402e8057016600cc018801700e2181403d82a1058212fc778408180ba00c402e814500ba015c059876907de014406080ad013501ee028805d028a0232028c051016204f2028c03f017202dc03d801b0162017400f8017005a02f401980bb00a2018404082b7206102f600b92d080a301449748ed90716252a05dceff041d02e6014807a816f01ec00b806b00ba015c016407b80ba015c059805d00f61da408a803107d902d60598769019902ce0ad805c816301f402e40819dea05b202ec08100b90236046824e814300dc372806480ef06a407082f303cd003600c802b024201da001c00d0005001600280a0815f187400140ad800a04b2054c0051c05009e0138002814b00140d740a3800a44ca04fc003000a2c2a04ec00514fd026e1ab8002813318e40014095800a404a049c005258902460028666811f00146b1408d800a4b52045c00520ed02269e18002810f00145a34083a38a000a040c84b000501fe8a3800280fb1494001407b8e0a000a03cc005154901de0028bf880eb00144904073800a0d92036c005156101ae0028ab480d300144ba4067800a2aba032c0051571018e0028a6e80c3001416c405f8e0e000a02ec7090005016e0028a8880b3270453e40578a4e000a029c6210005013e18d8002807f00148b0403d808e04f201bc00516b24b0a018c5190005006e002900c803341fc002c00300da000c0b5813d000a006430e81908033000c0b5813d000a00c40c88003007a00140b5813d0032139c56840198006185c003801902d604f401f81e109e2006c001816b027a001401f8c4b0006001c0b5813d063a00140f084f1225e1fe44158e8d09ce2b8c02989f68063000c00c803d000a00fc0f084f112f225f44bd8983225e1fe441580310c2e3a7c4c24031800605ac09e802d13110066002803d02aa3212002c1d1000601b4002801900664042002c003000a00b402c40058006001448a8019007e00c457c8b23164e05ac001813d063a014a018c003000a245401f81e109e2187401b82d315fe2cac59b8a63027a1b842b58061278a200440f87b0800b000c003831d004a22fc18c8004804b000c08c802d02790016001800714e20214002401b95f22c9c627804e8033000c00d80570056078427880191aba298c559928500610066001816b027a0c7400d805700560064003803f00c22c9402d80252159016e001801b003200fc30b92ae80af000c00c805700b305ac09e4057800600f40038af3007e2b9418e91d900a7000c0f084f1187a0cf46c5401b80da000a00cc00300da000c0b5813d005a000c0b5813d007a00fc0f084f115fe2bbc247802b096a46fc3f98ab321b6014c6ae801b00c22cdc7f280190691014e2ee8182809f15ac89f403f9ffe000a01ec09f000500ce30980028053186c00140238abe008a012c5670ad22c0a011c2350005008602086dc80331034851803c801f010439a400d813e1ba474987110e161afc004861b0e0e132446e807f250d00268a6800d0936143c0f080191f5e002403a91a4801324ec00486eb0a1e0082004c0190a1e3d3c0078c37269e1e3c94987110936002417680ea8033013c28781e10012014c01180190aae3a7407d858706ca076a00cc0230226126c8e5800f0dd6002400c8b7b033639bc38884c7022e045412e40198a1e126c8e586eb005213bc07c849b0dd6143c01484ef03c2003c011805700320f9483883e70226014c8e5804f00120d9498680d9014a016401f8025006602dc90f4059816202f404c4025807e00cc01240298a1e00a202bc04f001e18a2029c14f25b1013e28781e1093601d408e400f8c26126c31086eb0a1e003c90f8b5d07722d84014c13f1bf9008e28781e109360472007c49b23962ddc31086eb0a1e0784388800f079a0ee42f584c7042a04ac8d293af022e00a2007c6210a1e1bac49d8711093600244b6813f004613ba004cc5b0012003a026c03901b9011605f80b501762552021c3fb1a2d010627f8d16807f14ac2d2403d885600f201cc555007900ce2a8803c80631c3c01e402f8126041a013c61b015900962d388d10b49006e07a8cb28017158404640078016001c1b7801b1eae41fa005c0030c46345c30e800706de006c00b933d007a1244005901322660e9c64c91ee8017002c0a08007800618740128e6f004e0c6400340278036))) (q (ReplayFast.packedGroup 5 0x40240268103019a04f40aa8569005221f4298400b800600040068ab320120134081813d0ad221f4005400d8caa3ac474b915680170004001800b104e21348ab847b0caa00b43cf8029019a2b6a005c00106623ac43cf80cd1b41000e000800300520cc454c800100160af4007800d1e3a20bc41387d1109a455c328807f067a0dca005c01300020ce419880030012003c023813d00ae00340148aef010a2a0c8108b2b0dc6039c0058f1d0ca22b7c412882d00fe020c405914f0ff60cf42b2928f01d20bdc57f8dd70d4e14cc008400f801a0024001802900022cdc5978f1d104e21348ab865315661c342a480cd018a0052006c08b00360004005800d0752029a006c0130031000e0048003008e003400592d0801b00240129020800700242a4801300ae2bcc0018041024d000e001800d019a02840398e9a801b3c1459b4009800e022c02b8013001a000400e80170012443443c887b104e1fd441a8d3b15da00ac7588ab3001e04f40819008801f004c5768001001e0ce4026893080030004023813d000e00c40058075066a016a000c065003e0084000806c8043019c034800500ae018c69d88390e9a2c5402d401f815e01ac0298024802b025c09e4013803e004a006c017000a028a004c39f00c5001602b80050cae005432885ef0cba001402b8009047e021a004cd5100060024323800d0309005600e8a8280130fbc6518044800b002432b806b015e019c17786db0bde01a4002803700b63ea43df88370155002632e865706620d0c17785ef0e2e2acc3cf90090122040c09e91c300de002401c818f12e62c942b48073199100260048103027a02bc066806f003a00e404a815500422a3a009c03b0046132c35f806e801b050c013400380be009a000c027029e009c0148033000600343c78a2900be0004011804b1b290036013805f0002008c0a784d08003009c001802902b200cc00b85ef079e17fc302800d002600bc000803500c243d4054809d149a0a7413080152312010c7958f0f0c9e064c17981431dc100d60218f1a805f010c7814001804e003401481590066000c1e780170bfe0a2c01a8f3701a21a544c482371df200ec769802f1e56000402880ac805f009c01481590066000c1e7800d0bfe3cdc22e814300ee3b82000c017000200ba01dc14f004d00be013804f15050006013802902b200cc00183cf001a17fc79b845d00be00ec25f814307d2053c77084d300023b4c0708049005e3cd201ac0130052010a009c027001a017c01481590066000c1e78605002e17fc79990630026017411d90988027009c00b802902b2000c01983cf0bfe003402f90cb0c0a) (q (ReplayFast.packedGroup 2 0x601e8001015e024c006802c8003003400085ef000618a40038b27000a015c53e80590686002a006c0530011002e88686df10f61a941524009812a000e04880090126000c006800b01a6006a005c0130016000c00686550b7a00048ab884f106a05540148e47002614c2006c0130016000c0008ab30f3e) (ReplayFast.packedGroup 0 0x7e000400480330145)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39210 : (runProg 6 (evenMask 217) (s39210,get4 s39210 0) p39210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h64 h76 h80 h84 h90 h93 h99 h104 h116 h118 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39210 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7328,(R u1 Z5 1)⟩,⟨Z864,(R (R Z5202 u26 26) u90 90),Z864,Z864⟩,⟨(R u99 Z1848 99),Z5606,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2646 116),Z6280,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z263,Z3886,Z7663,Z263⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5323 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u40 Z2048 40),Z5716,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2866,(R Z6538 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z458,Z4648,Z458,Z458⟩,⟨Z1376,(R (R Z5388 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2254,Z5834,Z2254,Z2254⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,Z6070,Z2428,Z2428⟩,⟨Z3425,(R Z6992 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7495,(R u65 Z30 65)⟩,⟨Z941,(R Z5234 u93 93),Z941,Z941⟩,⟨Z1898,Z5627,Z1898,Z1898⟩,⟨(R u116 Z2706 116),Z6390,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z298,(R (R (R Z4259 u26 26) u90 90) u93 93),(R Z7733 u28 28),Z298⟩,⟨(R u71 Z1163 71),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4939 u26 26) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u30 Z1449 30),(R (R Z5404 u26 26) u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u76 Z2284 76),Z5866,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R (R Z5112 u84 84) u93 93),Z705,Z705⟩,⟨Z1720,(R Z5523 u93 93),Z1720,Z1720⟩,⟨Z2449,Z6124,Z2449,Z2449⟩,⟨Z3512,Z7089,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7540,(R u65 Z63 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5276,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 Z1937 40),Z5656,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2745 u61 61),Z6438,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4307 u26 26) u90 90),Z7786,(R u71 Z332 71)⟩,⟨Z1203,(R (R Z5355 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2173,Z5790,Z2173,Z2173⟩,⟨(R u121 Z2960 121),Z6715,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4969 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1557,(R Z5424 u93 93),Z1557,Z1557⟩,⟨Z2334,Z5984,Z2334,Z2334⟩,⟨Z3326,Z6880,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z5145 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z5558 u93 93),Z1752,Z1752⟩,⟨(R u57 Z2516 57),Z6184,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,Z7177,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z7606,Z164⟩,⟨Z1076,Z5307,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5680,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2842,Z6490,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R Z4411 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5371 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u99 Z2223 99),Z5813,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3032 57),Z6756,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5063 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1598,Z5444,Z1598,Z1598⟩,⟨(R u126 Z2394 126),Z6028,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z6931,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z808 80),(R Z5174 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u99 Z1799 99),(R Z5585 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6230,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7237,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3732,(R Z7353 u28 28),(R u1 Z10 1)⟩,⟨Z897,(R (R Z5206 u26 26) u90 90),Z897,Z897⟩,⟨(R u116 Z1860 116),Z5611,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u99 Z2655 99),Z6352,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z270,(R Z4121 u84 84),Z7682,Z270⟩,⟨(R u7 Z1132 7),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2055 40),Z5722,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2873,(R Z6556 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z467 76),Z4708,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1386,(R (R Z5392 u26 26) u90 90),Z1386,Z1386⟩,⟨(R Z2267 u12 12),Z5841,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3120 u128 128),Z6818,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z657,(R (R (R Z5085 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5502,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2433,Z6090,Z2433,Z2433⟩,⟨Z3441,Z7003,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3778,Z7503,(R (R u65 Z34 65) u67 67)⟩,⟨Z958,Z5249,Z958,Z958⟩,⟨Z1903,Z5633,Z1903,Z1903⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6402,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4264 u26 26) u90 90),(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z5343 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5754,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6618,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4943 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1458,(R (R Z5408 u26 26) u90 90),Z1458,Z1458⟩,⟨Z2289,Z5872,Z2289,Z2289⟩,⟨(R Z3260 u128 128),(R Z6847 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5124 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5530 u93 93),Z1729,Z1729⟩,⟨Z2453,Z6134,Z2453,Z2453⟩,⟨Z3521,Z7114,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7572,(R u65 Z67 65)⟩,⟨Z1041,Z5289,Z1041,Z1041⟩,⟨Z1959,Z5663,Z1959,Z1959⟩,⟨(R Z2767 u118 118),Z6450,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4313 u93 93),Z7812,(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5359 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2183,Z5795,Z2183,Z2183⟩,⟨(R u121 Z2964 121),Z6730,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4978 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1571,(R Z5428 u93 93),Z1571,Z1571⟩,⟨Z2345,(R Z5992 u28 28),Z2345,Z2345⟩,⟨Z3335,Z6895,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5150 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1756,(R Z5564 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6192,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7187,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3862,Z7622,(R (R Z190 u67 67) u84 84)⟩,⟨(R u30 Z1081 30),Z5311,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2019 71),Z5687,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2851,Z6498,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z405 1),Z4444,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),(R (R Z5375 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2232 99),Z5818,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z3046 121),Z6763,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R Z5068 u84 84),Z609,Z609⟩,⟨(R Z1603 u93 93),Z5455,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2404,Z6038,Z2404,Z2404⟩,⟨Z3382,Z6955,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R Z5188 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5589,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2596,Z6244,Z2596,Z2596⟩,⟨Z3689,(R Z7251 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,Z7364,(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z5218,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,Z5616,Z1876,Z1876⟩,⟨(R u116 Z2693 116),Z6360,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z290,(R Z4180 u84 84),(R Z7696 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R (R (R Z5331 u26 26) u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5729,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2877,(R Z6568 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1391,(R (R Z5396 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u76 Z2272 76),Z5848,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3198 126),Z6823,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z679 80),(R Z5091 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5512 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2438,Z6102,Z2438,Z2438⟩,⟨Z3447,Z7041,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R Z7512 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5259,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1919,Z5646,Z1919,Z1919⟩,⟨Z2719,(R Z6410 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4272 u26 26) u90 90),(R Z7755 u28 28),(R u71 Z320 71)⟩,⟨Z1177,(R (R Z5347 u26 26) u90 90),Z1177,Z1177⟩,⟨Z2140,Z5776,Z2140,Z2140⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4947 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5413 u26 26) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5960,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5132 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1740,(R Z5539 u93 93),Z1740,Z1740⟩,⟨(R u80 Z2484 80),Z6154,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3545,Z7139,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨Z1049,Z5295,Z1049,Z1049⟩,⟨(R (R Z1974 u104 104) u118 118),Z5671,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2825,Z6460,Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4344,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1223,(R (R Z5363 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2188,Z5799,Z2188,Z2188⟩,⟨Z3018,Z6737,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5014,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1578,Z5434,Z1578,Z1578⟩,⟨(R u126 Z2380 126),Z6000,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1760,(R Z5570 u93 93),Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6200,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R Z7217 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1090 30),(R (R Z5315 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u40 Z2031 40),Z5696,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2855,Z6510,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),Z4555,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R (R Z5380 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2242,Z5822,Z2242,Z2242⟩,⟨(R u121 Z3056 121),Z6773,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z621,(R (R (R Z5073 u26 26) u84 84) u90 90),Z621,Z621⟩,⟨(R u30 Z1608 30),Z5466,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2412,Z6050,Z2412,Z2412⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5596,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2626,(R Z6256 u28 28),Z2626,Z2626⟩,⟨Z3696,Z7262,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7385,(R u65 Z22 65)⟩,⟨Z917,(R Z5227 u93 93),Z917,Z917⟩,⟨Z1893,Z5622,Z1893,Z1893⟩,⟨(R u116 Z2698 116),Z6370,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z294,Z4240,Z7708,Z294⟩,⟨(R u7 Z1148 7),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z5737,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z2911 116),Z6586,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,Z4930,Z493,Z493⟩,⟨Z1427,(R (R Z5400 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u76 Z2278 76),Z5852,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3231,Z6830,Z3231,Z3231⟩⟩,⟨⟨Z687,(R (R Z5107 u84 84) u93 93),Z687,Z687⟩,⟨(R u65 Z1704 65),(R Z5518 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2443,Z6114,Z2443,Z2443⟩,⟨Z3501,Z7050,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R Z7522 u28 28),(R u1 Z42 1)⟩,⟨Z973,Z5266,Z973,Z973⟩,⟨Z1923,Z5652,Z1923,Z1923⟩,⟨(R (R Z2740 u54 54) u61 61),Z6418,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4291 u26 26) u90 90),(R Z7765 u28 28),(R u71 Z325 71)⟩,⟨Z1195,(R (R Z5351 u26 26) u90 90),Z1195,Z1195⟩,⟨(R (R Z2161 u46 46) u58 58),Z5784,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6692,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4951 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2321 u61 61),Z5974,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),(R Z5140 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R Z5547 u93 93),Z1746,Z1746⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3572,Z7167,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R Z7594 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5676,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2831,Z6472,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4367,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1230 u84 84),(R (R Z5367 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2212,Z5804,Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z6747,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1586,Z5439,Z1586,Z1586⟩,⟨(R u126 Z2388 126),Z6016,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5165 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1764,(R Z5580 u93 93),Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6218,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z7229,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R Z7649 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5319 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u40 Z2042 40),Z5705,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2862,Z6530,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R (R Z5384 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,Z5830,Z2247,Z2247⟩,⟨(R u121 Z3060 121),Z6798,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z632,(R (R (R Z5077 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨(R u80 Z1640 80),Z5476,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2420,Z6060,Z2420,Z2420⟩,⟨Z3415,Z6983,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5198 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5602,Z1833,Z1833⟩,⟨(R (R Z2638 u35 35) u52 52),Z6264,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,⟨Z3712,Z7289,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,Z7337,(R u1 Z6 1)⟩,⟨Z868,(R (R Z5203 u26 26) u90 90),Z868,Z868⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5607,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6284,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨Z267,(R (R Z4057 u26 26) u90 90),Z7674,Z267⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5324 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u40 Z2052 40),Z5717,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2868,(R Z6546 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4668,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1378,(R (R Z5389 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2256,Z5835,Z2256,Z2256⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6810,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1668 1),Z5487,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2429,Z6078,Z2429,Z2429⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7497,(R u65 Z31 65)⟩,⟨Z942,Z5243,Z942,Z942⟩,⟨Z1899,Z5629,Z1899,Z1899⟩,⟨(R u116 Z2709 116),Z6392,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4260 u26 26) u90 90) u93 93),(R Z7735 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5340 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z5749,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z6606,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4940 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1450 30),(R (R Z5405 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u76 Z2286 76),Z5868,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3257,(R Z6842 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5114 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5524 u93 93),Z1723,Z1723⟩,⟨Z2450,Z6126,Z2450,Z2450⟩,⟨Z3515,(R Z7097 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,Z7554,(R u65 Z64 65)⟩,⟨Z1023,Z5278,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5660,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4308 u26 26) u90 90),Z7791,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1205,(R (R Z5356 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2175,Z5792,Z2175,Z2175⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4970 u93 93),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1560,(R Z5425 u93 93),Z1560,Z1560⟩,⟨Z2336,Z5986,Z2336,Z2336⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5146 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1753,(R Z5561 u93 93),Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z6186,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7179,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3859,Z7608,(R Z165 u12 12)⟩,⟨Z1077,Z5308,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5683,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z6492,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),(R Z4419 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5372 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2224 99),Z5814,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u57 Z3033 57),Z6758,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R Z5064 u84 84),Z599,Z599⟩,⟨(R Z1600 u93 93),Z5445,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2396,Z6030,Z2396,Z2396⟩,⟨Z3376,Z6947,Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z5175 u84 84),Z811,Z811⟩,⟨(R u99 Z1803 99),(R Z5586 u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6232,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z7239,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R Z7356 u28 28),(R u1 Z11 1)⟩,⟨Z909,(R (R Z5207 u26 26) u90 90),Z909,Z909⟩,⟨(R u116 Z1864 116),Z5612,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u99 Z2656 99),Z6354,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z272,(R Z4123 u84 84),Z7686,Z272⟩,⟨(R u7 Z1135 7),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2056 40),Z5723,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2874,(R Z6558 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z470 76),Z4712,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1388,(R (R Z5393 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2269,Z5842,Z2269,Z2269⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u30 Z658 30),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1692 65),Z5505,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,Z6092,Z2434,Z2434⟩,⟨Z3443,Z7010,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3780,Z7504,Z35⟩,⟨Z961,Z5256,Z961,Z961⟩,⟨Z1905,Z5635,Z1905,Z1905⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6404,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4267 u26 26) u90 90),(R Z7744 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5344 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z6626,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4944 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,(R (R Z5409 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨(R Z3261 u128 128),Z6848,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5127 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1731,(R Z5533 u93 93),Z1731,Z1731⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3522,Z7122,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨Z1044,Z5290,Z1044,Z1044⟩,⟨Z1968,Z5665,Z1968,Z1968⟩,⟨(R Z2769 u118 118),Z6452,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4316 u93 93),Z7814,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1212,(R (R Z5360 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2185,Z5796,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6731,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4988,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1572,(R Z5429 u93 93),Z1572,Z1572⟩,⟨Z2346,Z5994,Z2346,Z2346⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5151 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1757,(R Z5565 u93 93),Z1757,Z1757⟩,⟨(R u121 Z2538 121),(R Z6194 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,Z7204,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z7627,Z194⟩,⟨Z1082,Z5312,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5689,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2852,Z6500,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),Z4464,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5376 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2233 99),Z5819,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z3047 121),Z6766,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z611,(R Z5069 u84 84),Z611,Z611⟩,⟨Z1604,Z5456,Z1604,Z1604⟩,⟨Z2407,Z6040,Z2407,Z2407⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z828 1),(R Z5189 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5590,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 Z2602 116),Z6248,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3690,(R Z7254 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,Z7367,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5219,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,Z5618,Z1879,Z1879⟩,⟨(R u116 Z2694 116),(R Z6362 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z291,(R Z4184 u84 84),Z7697,Z291⟩,⟨(R u7 Z1143 7),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z5730,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z6572,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),(R Z4919 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1392,(R (R Z5397 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2274,Z5849,Z2274,Z2274⟩,⟨(R u126 Z3205 126),Z6825,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z680 80),(R Z5101 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5513 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2439,Z6104,Z2439,Z2439⟩,⟨Z3495,Z7045,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,Z7513,(R u1 Z39 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5261,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1920,Z5648,Z1920,Z1920⟩,⟨Z2731,(R Z6412 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4275 u26 26) u90 90),(R Z7756 u28 28),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5348 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z6662,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z531,(R (R Z4948 u26 26) u90 90),Z531,Z531⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5414 u26 26) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5962,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5136 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1741,(R Z5540 u93 93),Z1741,Z1741⟩,⟨(R u80 Z2487 80),Z6160,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3546,Z7141,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R Z7589 u28 28),Z87⟩,⟨Z1053,Z5296,Z1053,Z1053⟩,⟨(R Z1975 u118 118),Z5672,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2826,Z6462,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),Z4352,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R (R Z5364 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R u57 Z3019 57),Z6740,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z586 76),Z5022,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1579,Z5435,Z1579,Z1579⟩,⟨(R u126 Z2382 126),Z6006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5156 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1761,(R Z5571 u93 93),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7221,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R Z7643 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1093 30),(R (R Z5316 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u40 Z2035 40),Z5701,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2856,Z6512,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z424 65),Z4556,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5381 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2243,Z5825,Z2243,Z2243⟩,⟨(R u121 Z3057 121),Z6778,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z623,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z623,Z623⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5471,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2413,Z6052,Z2413,Z2413⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5195 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5597,Z1818,Z1818⟩,⟨(R (R Z2634 u35 35) u52 52),Z6258,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3707,Z7268,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7387,(R u65 Z23 65)⟩,⟨Z926,(R Z5230 u93 93),Z926,Z926⟩,⟨Z1894,Z5624,Z1894,Z1894⟩,⟨(R u116 Z2700 116),Z6378,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z295,Z4252,Z7719,Z295⟩,⟨(R u7 Z1149 7),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6588,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z509,Z4936,Z509,Z509⟩,⟨(R u76 Z1430 76),(R (R Z5401 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2279,Z5856,Z2279,Z2279⟩,⟨(R (R Z3232 u61 61) u64 64),Z6831,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5108 u84 84) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,(R Z5519 u93 93),Z1712,Z1712⟩,⟨Z2444,Z6118,Z2444,Z2444⟩,⟨Z3503,Z7052,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R Z7525 u28 28),(R u1 Z44 1)⟩,⟨Z976,Z5268,Z976,Z976⟩,⟨Z1924,Z5653,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6426,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4295 u26 26) u90 90),Z7770,(R u71 Z326 71)⟩,⟨Z1199,(R (R Z5352 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2163,Z5786,Z2163,Z2163⟩,⟨(R u121 Z2957 121),Z6700,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4953,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2323,Z5976,Z2323,Z2323⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R Z5141 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,(R Z5551 u93 93),Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6178,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7169,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3839,(R Z7596 u28 28),Z141⟩,⟨(R Z1073 u93 93),Z5304,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5677,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2833,Z6478,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),(R Z4391 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R (R Z5368 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2213 u35 35),Z5806,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u57 Z3029 57),Z6748,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5059 u84 84) u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1588,Z5440,Z1588,Z1588⟩,⟨(R u126 Z2390 126),Z6018,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5169 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u99 Z1793 99),(R Z5581 u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2556,Z6220,Z2556,Z2556⟩,⟨Z3635,Z7232,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7654,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5320 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u40 Z2044 40),Z5707,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2863,Z6532,Z2863,Z2863⟩⟩,⟨⟨Z436,Z4596,Z436,Z436⟩,⟨(R Z1366 u28 28),(R (R Z5385 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2248,Z5831,Z2248,Z2248⟩,⟨Z3071,Z6800,Z3071,Z3071⟩⟩,⟨⟨Z638,(R (R (R Z5078 u26 26) u84 84) u90 90),Z638,Z638⟩,⟨(R u80 Z1649 80),Z5479,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2423,(R Z6062 u28 28),Z2423,Z2423⟩,⟨Z3417,Z6986,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5199 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1836 40),Z5603,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6270,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3713,Z7314,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7347,(R u1 Z7 1)⟩,⟨Z877,(R (R Z5204 u26 26) u90 90),Z877,Z877⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5608,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6292,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z268,(R (R Z4059 u26 26) u90 90),Z7675,Z268⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5325 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u40 Z2053 40),Z5718,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2869,(R Z6548 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z462 u12 12),Z4700,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1379,(R (R Z5390 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2259,Z5836,Z2259,Z2259⟩,⟨(R u116 Z3105 116),Z6812,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1677 1),Z5492,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2430,Z6080,Z2430,Z2430⟩,⟨Z3428,(R Z6995 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,Z7501,(R u65 Z32 65)⟩,⟨Z943,Z5245,Z943,Z943⟩,⟨Z1900,Z5631,Z1900,Z1900⟩,⟨(R u116 Z2713 116),Z6398,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4261 u26 26) u90 90),(R Z7737 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z5341 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6608,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R (R Z4941 u26 26) u90 90),Z519,Z519⟩,⟨(R u30 Z1452 30),(R (R Z5406 u26 26) u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u76 Z2287 76),Z5869,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3258 u128 128),(R Z6844 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5117 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5528 u93 93),Z1724,Z1724⟩,⟨Z2451,(R Z6130 u28 28),Z2451,Z2451⟩,⟨Z3517,Z7101,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7556,(R u65 Z65 65)⟩,⟨Z1032,Z5284,Z1032,Z1032⟩,⟨Z1955,Z5661,Z1955,Z1955⟩,⟨Z2761,Z6446,Z2761,Z2761⟩⟩,⟨⟨Z334,(R (R Z4309 u26 26) u90 90),Z7795,Z334⟩,⟨Z1206,(R (R Z5357 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2177,Z5793,Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4974 u93 93),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1565,(R Z5426 u93 93),Z1565,Z1565⟩,⟨Z2342,Z5988,Z2342,Z2342⟩,⟨Z3331,Z6885,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z787 80),(R Z5147 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1754,(R Z5562 u93 93),Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z6188,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,Z7182,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3860,Z7619,(R Z166 u12 12)⟩,⟨(R u30 Z1078 30),Z5309,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5684,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2849,(R Z6494 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),(R Z4420 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5373 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u99 Z2226 99),Z5815,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3034 57),Z6760,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z602,(R Z5065 u84 84),Z602,Z602⟩,⟨(R Z1601 u93 93),Z5447,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨Z3378,(R Z6949 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R Z5176 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1805 99),Z5587,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 Z2589 116),Z6238,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3668,Z7242,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7358 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5208 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5614,Z1871,Z1871⟩,⟨(R u99 Z2658 99),Z6356,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z287,(R Z4124 u84 84),(R Z7691 u28 28),Z287⟩,⟨(R u7 Z1137 7),(R (R (R Z5329 u26 26) u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5724,Z2083,Z2083⟩,⟨Z2875,(R Z6560 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z473,Z4716,Z473,Z473⟩,⟨Z1389,(R (R Z5394 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2270,Z5845,Z2270,Z2270⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6820,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u30 Z660 30),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1694 65),Z5507,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z6098,Z2435,Z2435⟩,⟨Z3445,Z7026,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,Z7506,(R u1 Z36 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5257,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1911,Z5636,Z1911,Z1911⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6406,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4269 u26 26) u90 90),(R Z7745 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨(R u121 Z2950 121),Z6628,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4945 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1464,(R (R Z5410 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2306,Z5956,Z2306,Z2306⟩,⟨Z3263,Z6850,Z3263,Z3263⟩⟩,⟨⟨(R u7 Z725 7),(R Z5128 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R Z5534 u93 93),Z1734,Z1734⟩,⟨(R u40 Z2459 40),Z6138,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,Z7582,(R u65 Z69 65)⟩,⟨Z1046,Z5291,Z1046,Z1046⟩,⟨(R (R Z1971 u104 104) u118 118),Z5669,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2770 u118 118),(R Z6454 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4319,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,(R (R Z5361 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2186,Z5797,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6732,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5012,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1574,(R Z5430 u93 93),Z1574,Z1574⟩,⟨Z2347,Z5996,Z2347,Z2347⟩,⟨Z3339,Z6903,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z794 80),(R Z5152 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1758,(R Z5567 u93 93),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z6196 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7207,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7633 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5691,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2853,Z6502,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5377 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u99 Z2235 99),Z5820,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z3048 121),Z6767,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,(R Z5071 u84 84),Z615,Z615⟩,⟨(R Z1605 u93 93),Z5462,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2409,Z6046,Z2409,Z2409⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R Z5191 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5591,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2611 u118 118),Z6252,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3691,Z7259,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,Z7371,(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z5221,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,Z5619,Z1885,Z1885⟩,⟨(R u116 Z2695 116),(R Z6364 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z292,(R (R Z4191 u26 26) u90 90),Z7699,Z292⟩,⟨(R u7 Z1145 7),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u40 Z2888 40),Z6578,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z484,(R (R Z4921 u26 26) u90 90),Z484,Z484⟩,⟨Z1393,(R (R Z5398 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u76 Z2275 76),Z5850,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6826,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5103 u84 84) u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5514 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2440,Z6106,Z2440,Z2440⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,Z7516,(R u1 Z40 1)⟩,⟨(R Z969 u67 67),Z5262,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1921,Z5649,Z1921,Z1921⟩,⟨Z2735,Z6414,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4279 u26 26) u90 90),(R Z7758 u28 28),(R u71 Z322 71)⟩,⟨Z1183,(R (R Z5349 u26 26) u90 90),Z1183,Z1183⟩,⟨(R (R Z2157 u46 46) u58 58),Z5778,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z535,(R (R Z4949 u26 26) u90 90),Z535,Z535⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5415 u26 26) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5964,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5138 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1743,(R Z5542 u93 93),Z1743,Z1743⟩,⟨(R u80 Z2493 80),Z6168,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3547,Z7159,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z5297,Z1056,Z1056⟩,⟨(R (R Z1976 u104 104) u118 118),Z5673,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2827,Z6464,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4360,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1228,(R (R Z5365 u26 26) u90 90),Z1228,Z1228⟩,⟨Z2196,Z5801,Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z6742,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z587 76),Z5031,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1584,Z5436,Z1584,Z1584⟩,⟨(R u126 Z2384 126),Z6008,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,Z6911,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z798 80),(R Z5158 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1762,(R Z5577 u93 93),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6210,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3627,Z7223,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R Z7646 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5317 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u40 Z2036 40),Z5703,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2859,Z6518,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4563,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R (R Z5382 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2244,Z5827,Z2244,Z2244⟩,⟨(R u121 Z3058 121),Z6795,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,(R (R (R Z5075 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨Z1637,Z5473,Z1637,Z1637⟩,⟨Z2415,Z6056,Z2415,Z2415⟩,⟨Z3412,Z6978,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5196 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1829 40),Z5598,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2635 u52 52),Z6260,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,Z7279,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3757,Z7392,(R u65 Z28 65)⟩,⟨Z938,(R Z5231 u93 93),Z938,Z938⟩,⟨Z1895,Z5625,Z1895,Z1895⟩,⟨(R u116 Z2703 116),Z6380,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z296,(R (R Z4255 u26 26) u90 90),Z7720,Z296⟩,⟨(R u71 Z1158 71),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z6592,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4937 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5402 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2281 76),Z5860,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6833,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5110 u84 84) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1717,(R Z5520 u93 93),Z1717,Z1717⟩,⟨Z2446,Z6120,Z2446,Z2446⟩,⟨Z3505,Z7062,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R Z7527 u28 28),(R u1 Z45 1)⟩,⟨Z982,Z5270,Z982,Z982⟩,⟨(R u40 Z1925 40),Z5654,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6428,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4296 u26 26) u90 90),Z7772,(R u71 Z330 71)⟩,⟨Z1200,(R (R Z5353 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2164,Z5788,Z2164,Z2164⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4961,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5422 u93 93),Z1553,Z1553⟩,⟨Z2325,Z5978,Z2325,Z2325⟩,⟨Z3324,Z6873,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z748 71),(R Z5142 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R Z5552 u93 93),Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7175,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3841,Z7599,(R Z162 u12 12)⟩,⟨(R Z1074 u93 93),Z5305,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5678,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2836,Z6480,Z2836,Z2836⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4392 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1233 u84 84),(R (R Z5369 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2217 99),Z5810,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u57 Z3030 57),Z6752,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5060 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1589,Z5441,Z1589,Z1589⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5170 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u99 Z1796 99),(R Z5582 u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2560,Z6222,Z2560,Z2560⟩,⟨Z3641,Z7234,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z7657,Z247⟩,⟨(R Z1123 u94 94),(R (R Z5321 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u40 Z2045 40),Z5714,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2864,(R Z6534 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z440,Z4616,Z440,Z440⟩,⟨Z1372,(R (R Z5386 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2250,Z5832,Z2250,Z2250⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6802,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5079 u26 26) u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5480,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2425,(R Z6064 u28 28),Z2425,Z2425⟩,⟨Z3422,Z6988,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5200 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1846 99),Z5604,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2643 116),Z6272,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3716,(R Z7322 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z7349,(R u1 Z9 1)⟩,⟨Z887,(R (R Z5205 u26 26) u90 90),Z887,Z887⟩,⟨(R u116 Z1858 116),Z5610,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u99 Z2651 99),Z6350,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z269,(R (R Z4060 u26 26) u90 90),Z7677,Z269⟩,⟨Z1129,(R (R Z5326 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u40 Z2054 40),Z5719,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2872,(R Z6554 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4704,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1384,(R (R Z5391 u26 26) u90 90),Z1384,Z1384⟩,⟨(R Z2264 u12 12),Z5837,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u116 Z3117 116),Z6814,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z652,(R (R (R Z5084 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨(R Z1680 u35 35),Z5493,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2432,Z6086,Z2432,Z2432⟩,⟨Z3430,(R Z6997 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨Z954,Z5248,Z954,Z954⟩,⟨Z1902,Z5632,Z1902,Z1902⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6400,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4263 u26 26) u90 90),(R Z7738 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5342 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6614,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4942 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u30 Z1455 30),(R (R Z5407 u26 26) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u76 Z2288 76),Z5871,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3259 u128 128),(R Z6845 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5119 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5529 u93 93),Z1726,Z1726⟩,⟨Z2452,(R Z6132 u28 28),Z2452,Z2452⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨Z1038,Z5288,Z1038,Z1038⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R Z2766 u118 118),Z6448,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4311 u26 26) u90 90),Z7804,(R u7 Z335 7)⟩,⟨Z1207,(R (R Z5358 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2180,Z5794,Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4976 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1566,(R Z5427 u93 93),Z1566,Z1566⟩,⟨Z2344,(R Z5990 u28 28),Z2344,Z2344⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z788 80),(R Z5148 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1755,(R Z5563 u93 93),Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z6190,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,Z7185,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3861,Z7620,(R u76 Z182 76)⟩,⟨Z1079,Z5310,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5686,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2850,(R Z6496 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z404 1),Z4432,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1251 57),(R (R Z5374 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u99 Z2230 99),Z5817,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u121 Z3045 121),Z6761,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z606,(R Z5066 u84 84),Z606,Z606⟩,⟨(R Z1602 u93 93),Z5452,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2402,Z6036,Z2402,Z2402⟩,⟨Z3380,Z6950,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z817 1),(R Z5187 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1808 99),Z5588,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2590 116),Z6240,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3672,Z7244,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7359 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5217,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,Z5615,Z1873,Z1873⟩,⟨(R u99 Z2659 99),Z6358,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z289,(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7693 u28 28),Z289⟩,⟨(R u7 Z1139 7),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5725,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2876,(R Z6566 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z477 76),(R Z4904 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,(R (R Z5395 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2271,Z5846,Z2271,Z2271⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6821,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5088 u84 84) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),Z5508,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,Z6100,Z2437,Z2437⟩,⟨Z3446,Z7040,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,Z7508,(R u1 Z37 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5258,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1914,Z5642,Z1914,Z1914⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6408,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4271 u26 26) u90 90),(R Z7747 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2138,Z5773,Z2138,Z2138⟩,⟨(R u121 Z2951 121),Z6658,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4946 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1473 u61 61),(R (R Z5411 u26 26) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2310,Z5958,Z2310,Z2310⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5129 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1735,(R Z5538 u93 93),Z1735,Z1735⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6148,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3525,(R Z7131 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7584,(R u65 Z70 65)⟩,⟨Z1047,Z5293,Z1047,Z1047⟩,⟨(R (R Z1973 u104 104) u118 118),Z5670,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2771,(R Z6456 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4332,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1222,(R (R Z5362 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2187,Z5798,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6736,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5013,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1577,Z5432,Z1577,Z1577⟩,⟨(R u126 Z2377 126),Z5998,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z6904,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5154 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1759,(R Z5568 u93 93),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6198,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7209,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7637,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5314 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5692,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2854,Z6504,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5379 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2238,Z5821,Z2238,Z2238⟩,⟨(R u121 Z3055 121),Z6768,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z620,(R Z5072 u84 84),Z620,Z620⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨Z2411,Z6048,Z2411,Z2411⟩,⟨Z3386,Z6967,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5193 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5595,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2613,(R Z6254 u28 28),Z2613,Z2613⟩,⟨Z3692,Z7261,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,Z7384,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5224 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,Z5621,Z1888,Z1888⟩,⟨(R u116 Z2697 116),Z6368,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z293,(R (R Z4192 u26 26) u90 90),Z7706,Z293⟩,⟨(R u7 Z1146 7),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5736,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6580,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4927,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1426 76),(R (R Z5399 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2277 76),Z5851,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3211,(R Z6829 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z683,(R (R Z5104 u84 84) u93 93),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5517 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2441,Z6108,Z2441,Z2441⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,Z7518,(R u1 Z41 1)⟩,⟨Z971,Z5264,Z971,Z971⟩,⟨Z1922,Z5651,Z1922,Z1922⟩,⟨Z2738,Z6416,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4283 u26 26) u90 90),(R Z7763 u28 28),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5350 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),Z5782,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z538,(R (R Z4950 u26 26) u90 90),Z538,Z538⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5416 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5968,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,Z6862,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R Z5139 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z5544 u93 93),Z1744,Z1744⟩,⟨(R (R Z2501 u104 104) u128 128),Z6170,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3550,Z7162,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R Z7593 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),Z5300,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,Z5674,Z1977,Z1977⟩,⟨Z2830,Z6470,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R Z5366 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2210 u35 35),Z5802,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z3021 57),Z6744,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z588 76),Z5037,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1585,Z5438,Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6014,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z800 80),(R Z5163 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1763,(R Z5578 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6212,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7227,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R Z7648 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5318 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u40 Z2041 40),Z5704,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2860,Z6524,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z430 65),Z4564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R (R Z5383 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,Z5829,Z2245,Z2245⟩,⟨(R u121 Z3059 121),(R Z6796 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,(R (R (R Z5076 u26 26) u84 84) u90 90),Z629,Z629⟩,⟨(R u80 Z1638 80),Z5474,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2417,Z6058,Z2417,Z2417⟩,⟨Z3413,(R Z6982 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5197 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1831 40),Z5601,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6262,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3710,Z7287,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨Z940,(R Z5233 u93 93),Z940,Z940⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u116 Z2704 116),Z6386,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z297,(R (R Z4256 u26 26) u90 90),Z7722,Z297⟩,⟨(R u71 Z1161 71),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5746,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z6598,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4938 u26 26) u90 90) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5403 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2283 76),Z5864,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6835,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5111 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1718,(R Z5521 u93 93),Z1718,Z1718⟩,⟨Z2448,Z6122,Z2448,Z2448⟩,⟨Z3510,Z7064,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7533,(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5275,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 Z1928 40),Z5655,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6434,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4304 u26 26) u90 90),Z7784,(R u71 Z331 71)⟩,⟨Z1201,(R (R Z5354 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2167,Z5789,Z2167,Z2167⟩,⟨(R u121 Z2959 121),Z6714,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4965,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,(R Z5423 u93 93),Z1554,Z1554⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨Z3325,Z6878,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),(R Z5144 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,(R Z5555 u93 93),Z1751,Z1751⟩,⟨(R u57 Z2515 57),Z6182,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3577,Z7176,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3854,Z7602,(R Z163 u12 12)⟩,⟨(R Z1075 u93 93),Z5306,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1992 7),Z5679,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,Z6484,Z2839,Z2839⟩⟩,⟨⟨Z387,(R Z4408 u93 93),Z387,Z387⟩,⟨(R Z1234 u84 84),(R (R Z5370 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2220 99),Z5812,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z3031 57),Z6753,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5062 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1597,Z5442,Z1597,Z1597⟩,⟨(R u126 Z2393 126),Z6026,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z6926,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z804 80),(R Z5171 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 Z1797 99),(R Z5583 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6224,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7235,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z259,Z3885,Z7661,Z259⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5322 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u40 Z2047 40),Z5715,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2865,(R Z6536 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z447,Z4636,Z447,Z447⟩,⟨Z1373,(R (R Z5387 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2253,Z5833,Z2253,Z2253⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6807,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R (R (R Z5080 u26 26) u84 84) u90 90),Z647,Z647⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨Z2427,Z6068,Z2427,Z2427⟩,⟨Z3424,Z6991,Z3424,Z3424⟩⟩,⟨⟨Z859,(R (R Z5201 u26 26) u90 90),Z859,Z859⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5605,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6278,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3718,Z7326,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39210 ok39210)
