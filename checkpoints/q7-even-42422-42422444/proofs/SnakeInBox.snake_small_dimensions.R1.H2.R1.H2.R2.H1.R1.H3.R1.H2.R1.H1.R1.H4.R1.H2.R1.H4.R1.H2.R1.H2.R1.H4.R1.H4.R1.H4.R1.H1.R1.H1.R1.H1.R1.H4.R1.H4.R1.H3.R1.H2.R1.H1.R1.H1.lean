import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543830572) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 15704342580) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 7305703369191469744150) (lf 47834058006599) (lf 47834058006599)) (lf 131407411962027)) (node (node (lf 80999653353768227677749252) (lf 1035945571099918422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 15301804132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432139) (lf 972886381901168672) (lf 14027432139) (lf 14027432139)) (lf 3449251)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1044946173351772168) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 1044946175365038118) (lf 118761551708308) (lf 118761551708308)) (lf 3522871)) (node (node (lf 101715631349909) (lf 126451891093544) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466155389082) (lf 122060287344652) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181459523) (lf 1044946177512521798) (lf 7181459523) (lf 7181459523)) (lf 3408249))) (node (node (node (lf 1597575) (lf 128649974415367) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 8412616119798322495546) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 1044946174291296278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407344877774)) (node (node (lf 647199) (lf 1138808) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 6124994647185017716744) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 1044928583044513828) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 86321931657363) (lf 102265050841116) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 828743704692031500) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 972886382572257322) (lf 122609976631495) (lf 122609976631495)) (lf 3195211)) (node (node (lf 50031738724379) (lf 100067101294636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1044923084412551188) (lf 12819325103) (lf 12819325103)) (node (lf 23891583012) (lf 127557846040656) (lf 23891583012) (lf 23891583012)) (lf 9060024331))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 891813891624452122) (lf 14564270217) (lf 14564270217)) (lf 1859763)) (node (node (lf 1695919) (lf 819738703118647320) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 972865489569316872) (lf 3288703019) (lf 3288703019)) (node (lf 941365585509941392) (lf 7674755351953225105444) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162395)) (node (node (lf 84022336846697872777953286) (lf 819749693805658152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 1044919785340747788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311374647496) (lf 972891880533131312) (lf 119311374647496) (lf 119311374647496)) (lf 3359067)) (node (node (lf 8043618171440365453450) (lf 8634058105779951190060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 891813891221798932) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 10201653272))) (node (node (node (lf 83572548509830) (lf 102263642062906) (lf 83572548509830) (lf 83572548509830)) (node (lf 125355869642914) (lf 125358553464916) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 828753601639006240) (lf 120410282221763) (lf 120410282221763)) (lf 16577650871)) (node (node (lf 14026940557) (lf 1035911485232824344) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 7305703361494888349704) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 891813892429758502) (lf 14295916739) (lf 14295916739)) (lf 3309863)) (node (node (lf 1253401) (lf 900822184887795752) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1044928581433901068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 127556906319946) (lf 120410617757850) (lf 120410617757850)) (lf 3391851)) (node (node (lf 87971467526284) (lf 1035930175722176564) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369576643) (lf 1044919786011836438) (lf 15369576643) (lf 15369576643)) (lf 9076870067985174806694) (lf 9060122664)))) (node (node (node (node (lf 548869) (lf 94567329103916) (lf 548869) (lf 548869)) (node (lf 2214846493) (lf 102266795671606) (lf 2214846493) (lf 2214846493)) (node (lf 98531217785703672605851654) (lf 936849887629803542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857656139946)) (node (node (lf 95118293082253) (lf 14630838362) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 5903588682303826657288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 972891879459389472) (lf 114362968260748) (lf 114362968260748)) (lf 3178761)) (node (node (lf 14161207443) (lf 954848888547082268) (lf 14161207443) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 122060287311880) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540295949585891398) (lf 122060287557670) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3309887)) (node (node (lf 119309428007061) (lf 819749693805723692) (lf 119309428007061) (lf 119309428007061)) (node (lf 483373) (lf 7305586274501646270484) (lf 483373) (lf 483373)) (node (lf 15369789635) (lf 1044949476047454278) (lf 15369789635) (lf 15369789635)) (lf 3506553))) (node (node (node (lf 1335443) (lf 1105972) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 918836586618650682) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 122060287426582) (lf 14027399367) (lf 14027399367)) (lf 131407076245678)) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 972859992011096072) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7674638258362913259556) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 85772108734610) (lf 7896161312436369653788) (lf 85772108734610) (lf 85772108734610)) (node (lf 837769598262853778) (lf 7674512144379207122956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122609976533143) (lf 891813893100847152) (lf 122609976533143) (lf 122609976533143)) (lf 3391821)) (node (node (lf 87421711769747) (lf 8486340038001930223660) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 7674584206371291693076) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638241445) (lf 130857454731374) (lf 15638241445) (lf 15638241445)) (lf 9060679691))) (node (node (node (lf 1368199) (lf 100064618807350) (lf 1368199) (lf 1368199)) (node (lf 24741763391493) (lf 126457259802696) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035209) (lf 7674737332057157451802) (lf 128107132035209) (lf 128107132035209)) (lf 991351)) (node (node (lf 2214731789) (lf 7822320290746845429784) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 7305649318299359805448) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912656949392) (lf 122060287541284) (lf 114912656949392) (lf 114912656949392)) (lf 3293467)) (node (node (lf 100615582834835) (lf 963864884028997672) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 7674566187574735667212) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311240331416) (lf 127558248431664) (lf 119311240331416) (lf 119311240331416)) (lf 3490139)) (node (node (lf 18143888236557) (lf 126455380754476) (lf 18143888236557) (lf 18143888236557)) (node (lf 11880144581317376917571) (lf 7305766418486741418004) (lf 11880144581317376917571) (lf 11880144581317376917571)) (lf 131407143526599) (lf 85771235524636))) (node (node (node (lf 900803498022609030) (lf 981894678989979720) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 56627600613411) (lf 119861129461846) (lf 56627600613411) (lf 56627600613411)) (node (lf 129207314800843) (lf 1044926383752790048) (lf 129207314800843) (lf 129207314800843)) (lf 25233924214)) (node (node (lf 11879587985) (lf 837755296490520604) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 1044931879700398088) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 122058140074022) (lf 14430134419) (lf 14430134419)) (lf 3195179)) (node (node (lf 18143619751945) (lf 102262634922024) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 1044931879968833548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1004422578034032798) (lf 1071971072872398928) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244399)) (node (node (lf 4228128799) (lf 13422362676) (lf 4228128799) (lf 4228128799)) (node (lf 14295867593) (lf 972865490508840982) (lf 14295867593) (lf 14295867593)) (lf 128108541542600) (lf 109960223064104)))) (node (node (node (node (lf 548875) (lf 109960223064116) (lf 548875) (lf 548875)) (node (lf 2214797329) (lf 116560447045686) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 7305766419586253045782) (lf 118211393167559) (lf 118211393167559)) (lf 1957999)) (node (node (lf 774704907479523466) (lf 15301640203) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26940786647049) (lf 6124985639985762959368) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 127558248300576) (lf 7449747535) (lf 7449747535)) (lf 3293449)) (node (node (lf 1220629) (lf 1053928081825628188) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 1071984263790706696) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 7305703380186586021930) (lf 119311441748167) (lf 119311441748167)) (lf 3162439)) (node (node (lf 119309428007049) (lf 963864884029063212) (lf 119309428007049) (lf 119309428007049)) (node (lf 368669) (lf 828747003763834900) (lf 368669) (lf 368669)) (node (lf 15504007331) (lf 1071984267951456326) (lf 15504007331) (lf 15504007331)) (lf 3416479))) (node (node (node (lf 872488965) (lf 9329115188) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 828750302701420570) (lf 119311039013063) (lf 119311039013063)) (lf 811091)) (node (node (lf 1302667) (lf 10200875032) (lf 1302667) (lf 1302667)) (node (lf 129205167022243) (lf 7674539163777948139528) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465225) (lf 936849888569327652) (lf 5436465225) (lf 5436465225)) (lf 3227925)) (node (node (lf 116558702772373) (lf 8634040082585348653084) (lf 116558702772373) (lf 116558702772373)) (node (lf 1499191) (lf 8781316788803793485836) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7305766433879904206896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3342673)) (node (node (lf 120407060603027) (lf 109962706092076) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819243169) (lf 828753600833699860) (lf 12819243169) (lf 12819243169)) (lf 56631493189671) (lf 819738704125280280))) (node (node (node (lf 40133852209157) (lf 963872583899070522) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528088969221) (lf 119860458373196) (lf 55528088969221) (lf 55528088969221)) (node (lf 58829174317131) (lf 122060287459354) (lf 58829174317131) (lf 58829174317131)) (lf 974951)) (node (node (lf 3288473609) (lf 900803496411463704) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 828753600028393480) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 828755801064947750) (lf 5704933443) (lf 5704933443)) (lf 3277089)) (node (node (lf 100615985488019) (lf 94566053412904) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 972867688861040652) (lf 135802102669463) (lf 135802102669463)) (node (lf 190221619118106) (lf 118760007991358) (lf 190221619118106) (lf 190221619118106)) (lf 3440993)) (node (node (lf 88521223397525) (lf 963870381587218484) (lf 88521223397525) (lf 88521223397525)) (node (lf 1859779) (lf 1044943975133790228) (lf 1859779) (lf 1859779)) (lf 135805726941351) (lf 900805696441352220))) (node (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 128657222615126) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456714) (lf 7674638256163890004000) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 25636552766)) (node (node (lf 1204243) (lf 10469310492) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 118759604944904) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 972881984257245222) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 119307280507029) (lf 1053958868151468072) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341803) (lf 7305766414088694906892) (lf 4228341803) (lf 4228341803)) (node (lf 1004422578034032798) (lf 130857454469230) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3482023)) (node (node (lf 10805829787) (lf 1053958868151468084) (lf 10805829787) (lf 10805829787)) (node (lf 116561924391106) (lf 1044925283570057238) (lf 116561924391106) (lf 116561924391106)) (lf 1925227) (lf 128652189450280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 1035927977907241014) (lf 10805829785) (lf 10805829785)) (node (lf 7896134315035445444742) (lf 972886381230080022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449927759)) (node (node (lf 253969) (lf 15704342539) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 7674512142180183867400) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 7674593222366639472676) (lf 14027448523) (lf 14027448523)) (lf 3244301)) (node (node (lf 46732801187861) (lf 7822257242551085383708) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 6051198665889813790732) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 936849888971980842) (lf 122610110881943) (lf 122610110881943)) (lf 3293511)) (node (node (lf 7969822186296669536392) (lf 1053936877918650412) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309039) (lf 828750302298767380) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 127557845991498) (lf 1876069) (lf 1876069)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 954863185621057590) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 828753601236353050) (lf 14564335817) (lf 14564335817)) (lf 2023651)) (node (node (lf 1433735) (lf 1026904284635496472) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 6493974564656153624584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396576851988690042896) (lf 7453376408669798318116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227927)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 828747003226963980) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441764553) (lf 999907980739133488) (lf 119311441764553) (lf 119311441764553)) (lf 3490133)) (node (node (lf 120409073868947) (lf 8043744281021662281772) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515697) (lf 1044926382947483668) (lf 1515697) (lf 1515697)) (lf 128108608643271) (lf 963853892201398296))) (node (node (node (lf 79791760533807327459983364) (lf 12482723847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 8412679184486756958292) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 7305649331493499338784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647)) (node (node (lf 5436219409) (lf 8486484142194890063896) (lf 5436219409) (lf 5436219409)) (node (lf 96768634421388) (lf 972868788104249352) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151123) (lf 7674638259462424887334) (lf 5839151123) (lf 5839151123)) (lf 3162407)) (node (node (lf 7895918115861830975622) (lf 119852807651368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 7674593209172499939340) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 118760544862278) (lf 120410684874907) (lf 120410684874907)) (lf 3424613)) (node (node (lf 720662262378037388) (lf 900822184887795764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 127557845549076) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 1035913685262712860))) (node (node (node (lf 1400971) (lf 1026937272333533268) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 128657491050586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 118759605141536) (lf 44535388921869) (lf 44535388921869)) (lf 3227907)) (node (node (lf 5570207763) (lf 7822194192156302082076) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 7674737322161552801800) (lf 11745452199) (lf 11745452199)) (node (lf 22817710100) (lf 972886382303821862) (lf 22817710100) (lf 22817710100)) (lf 3391797)) (node (node (lf 101715094462601) (lf 14630469672) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 1044943974596919308) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1044943977952362558) (lf 1859683) (lf 1859683)) (lf 3473779)) (node (node (lf 10671579287) (lf 1053962166686400564) (lf 10671579287) (lf 10671579287)) (node (lf 125358554317000) (lf 7674593214670058078230) (lf 125358554317000) (lf 125358554317000)) (lf 1630363545429098538) (lf 837764098019508268))))) (node (node (node (node (node (lf 90117) (lf 11543085067) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 983092) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 7674638250666331865110) (lf 56630687899719) (lf 56630687899719)) (lf 131407411765419)) (node (node (lf 81000833945388945089052676) (lf 1053959969877868630) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 15436021862) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 999907979665391648) (lf 114912724082829) (lf 114912724082829)) (lf 3514795)) (node (node (lf 14161191059) (lf 774704905868115996) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 972891877848776712) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 972891879862042662) (lf 1761367) (lf 1761367)) (lf 3211583)) (node (node (lf 119307817394325) (lf 15704342568) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816283967642) (lf 127557845483532) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181459491) (lf 8781560015069509140550) (lf 7181459491) (lf 7181459491)) (lf 3424633))) (node (node (node (lf 1204363) (lf 128649974415371) (lf 1204363) (lf 1204363)) (node (lf 725166411895472272) (lf 109963645616186) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1646665) (lf 972891878788300822) (lf 1646665) (lf 1646665)) (lf 131407344877742)) (node (node (lf 647215) (lf 6346382606463792283672) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 828744803935240200) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 828759099465662500) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 117108257235091) (lf 837755300651417628) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 7010429357724455305228) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1044943976610185258) (lf 122609976631447) (lf 122609976631447)) (lf 3244363)) (node (node (lf 85231410240267290920763402) (lf 7822257251347178405932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 6125057704176870785044) (lf 12819325087) (lf 12819325087)) (node (lf 15638241507) (lf 127558248693840) (lf 15638241507) (lf 15638241507)) (lf 100064618266635))) (node (node (node (lf 581639) (lf 1035927979182309430) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 117661166649416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012041) (lf 936849887898239002) (lf 15638012041) (lf 15638012041)) (lf 1728691)) (node (node (lf 7600842271574581133446) (lf 8486340027006813945880) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 999887087333539848) (lf 26941055131661) (lf 26941055131661)) (node (lf 941365585509941392) (lf 1044946175230820388) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195163)) (node (node (lf 84023517438318590189256710) (lf 837764092583575592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 828750301761896460) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374647448) (lf 1044949474571059248) (lf 119311374647448) (lf 119311374647448)) (lf 3391835)) (node (node (lf 8043618172539877081226) (lf 119858310889516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 936849887495585812) (lf 5033746499) (lf 5033746499)) (lf 135805324288199) (lf 83571944390680))) (node (node (node (lf 900803498022609030) (lf 102263910498362) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15302230181) (lf 126458065109076) (lf 15302230181) (lf 15302230181)) (node (lf 129206375243971) (lf 7305658338692754096160) (lf 129206375243971) (lf 129206375243971)) (lf 135805122822326)) (node (node (lf 10805715081) (lf 10201530392) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 7453277314084833198088) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 909828290939273254) (lf 14295916691) (lf 14295916691)) (lf 3326247)) (node (node (lf 18143619768341) (lf 954865381221548072) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 828759097855049740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245099727) (lf 118761215950928) (lf 122610245099727) (lf 122610245099727)) (lf 3441003)) (node (node (lf 1302559) (lf 1053944574500094004) (lf 1302559) (lf 1302559)) (node (lf 14295867587) (lf 828750302432985110) (lf 14295867587) (lf 14295867587)) (lf 128108608659657) (lf 100064618266664)))) (node (node (node (node (lf 286727) (lf 100064618266676) (lf 286727) (lf 286727)) (node (lf 2214846489) (lf 109963377180726) (lf 2214846489) (lf 2214846489)) (node (lf 98531217821735768226848774) (lf 118759605059606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130857655943338)) (node (node (lf 112710479126669) (lf 14630871130) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 7305541231908302716936) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1044949473497317408) (lf 1695823) (lf 1695823)) (lf 3211529)) (node (node (lf 12013756563) (lf 963856087936040988) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 127557845450760) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540295949585891350) (lf 127557845696550) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3350935)) (node (node (lf 101715631349897) (lf 837764092583641132) (lf 101715631349897) (lf 101715631349897)) (node (lf 483357) (lf 972859992816402452) (lf 483357) (lf 483357)) (node (lf 15369789603) (lf 122060287819846) (lf 15369789603) (lf 15369789603)) (lf 3539321))) (node (node (node (lf 1597587) (lf 425995) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 8634031091878768312378) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 127557845565462) (lf 14564270279) (lf 14564270279)) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 774702701744554008) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 1044917586049024008) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 972874287541518372) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 954848893111279762) (lf 8486457122796149047324) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3557187605) (lf 972858892767887372) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068439) (lf 936849889374634032) (lf 135804653068439) (lf 135804653068439)) (lf 3457357)) (node (node (lf 102815008792731) (lf 8633913990591875072044) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308721) (lf 972867689397911572) (lf 12819308721) (lf 12819308721)) (node (lf 127558718603428) (lf 130857454780526) (lf 127558718603428) (lf 127558718603428)) (lf 702645113813434392))) (node (node (node (lf 1630343) (lf 900822189115768890) (lf 1630343) (lf 1630343)) (node (lf 55528357437477) (lf 128656283091016) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906121) (lf 972886381498515482) (lf 128107668906121) (lf 128107668906121)) (lf 8121147495)) (node (node (lf 3288473613) (lf 7896107267041817853976) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 7453223270889304653832) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 127557845680164) (lf 1728595) (lf 1728595)) (lf 3178785)) (node (node (lf 118207768879251) (lf 981879282806915112) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 972865489837752332) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1071984266475061296) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 15944730714125) (lf 128654404042796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 1044939577087213588) (lf 1630403) (lf 1630403)) (lf 131407143526567) (lf 819740903148535836))) (node (node (node (lf 1138699) (lf 1026930675263766600) (lf 1138699) (lf 1138699)) (node (lf 30239724216359) (lf 981902374564741206) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768067) (lf 7305676353091263610912) (lf 129207314768067) (lf 129207314768067)) (lf 3080313)) (node (node (lf 14027071633) (lf 954848888546983964) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 855785093397463048) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 127555698212902) (lf 14698569923) (lf 14698569923)) (lf 3244331)) (node (node (lf 88520954929301) (lf 13422362664) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639129) (lf 891813890684928012) (lf 12416639129) (lf 12416639129)) (node (lf 122610177982622) (lf 14899937464) (lf 122610177982622) (lf 122610177982622)) (lf 3285391)) (node (node (lf 2080595991) (lf 109959216431156) (lf 2080595991) (lf 2080595991)) (node (lf 15369609417) (lf 1044923084546768918) (lf 15369609417) (lf 15369609417)) (lf 128108541542600) (lf 116557292929064)))) (node (node (node (node (lf 286739) (lf 112159514787892) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 119858981978166) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023060679) (lf 999903580947726358) (lf 127008023060679) (lf 127008023060679)) (lf 7449960551)) (node (node (lf 918820095555379338) (lf 1053968765970890854) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1333091880732508196) (lf 6493920521460625080328) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 1071984265401319456) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 29139004497941) (lf 10469408796) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 5534689831825006821388) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 972874287944171562) (lf 119311441748119) (lf 119311441748119)) (lf 3211591)) (node (node (lf 6789122479188201341064) (lf 981879282806980652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 7305604288900155785236) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 999913480042184778) (lf 15772442819) (lf 15772442819)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 837769595309211702) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 981886981401952314) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 7305631313796454940698) (lf 128107132035271) (lf 128107132035271)) (lf 811059)) (node (node (lf 1433739) (lf 774702702281457688) (lf 1433739) (lf 1433739)) (node (lf 6862972516324592599178) (lf 1044919785072312328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448841) (lf 118759605174308) (lf 5436448841) (lf 5436448841)) (lf 3293461)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 7305586270103599759372) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 1044939578966261808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375445)) (node (node (lf 120409073885339) (lf 112161729380396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 7305658332095684329492) (lf 1564849) (lf 1564849)) (lf 61029808136231) (lf 837753102634795032))) (node (node (node (lf 22541666230281) (lf 963872584167505978) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 127557845598234) (lf 58829979623499) (lf 58829979623499)) (lf 974935)) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470564) (lf 7305658325498614562824) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933395) (lf 828759099599880230) (lf 5704933395) (lf 5704933395)) (lf 3195173)) (node (node (lf 118209782145171) (lf 100059182432296) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 1044925282898968588) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 127556101013566) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490145)) (node (node (lf 88521223397517) (lf 1035927976698888244) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 972891878654083092) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 954848891969896476))) (node (node (node (lf 614411) (lf 109960223457352) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 14362280022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 1044931881311010848) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3162371)) (node (node (lf 1543675923) (lf 774704901304713244) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 127555697967112) (lf 11879702695) (lf 11879702695)) (node (lf 22817710162) (lf 1044939578295173158) (lf 22817710162) (lf 22817710162)) (lf 3211569)) (node (node (lf 88520954929289) (lf 14227767336) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 1044939576550342668) (lf 34638576050203) (lf 34638576050203)) (node (lf 2883664) (lf 7453376422963449479230) (lf 2883664) (lf 2883664)) (lf 3359091)) (node (node (lf 10805829783) (lf 14227767348) (lf 10805829783) (lf 10805829783)) (node (lf 125358017413314) (lf 828753600967917590) (lf 125358017413314) (lf 125358017413314)) (lf 61030076801099) (lf 1138728)))) (node (node (node (node (lf 1138823) (lf 119856096297012) (lf 1138823) (lf 1138823)) (node (lf 88521223381137) (lf 128655075131446) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486430125394151096454) (lf 999907978994302998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503516619794991923246)) (node (node (lf 385041) (lf 15704612970) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 972858892499451912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 972868789983297572) (lf 14027448519) (lf 14027448519)) (lf 3260685)) (node (node (lf 46732801122309) (lf 8412553052910864777244) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187619) (lf 6124985642184786214924) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415303) (lf 127555698245674) (lf 135804250415303) (lf 135804250415303)) (lf 3342663)) (node (node (lf 7969822190145161576584) (lf 11543150636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 7305631310497920057364) (lf 4228309023) (lf 4228309023)) (node (lf 23891583074) (lf 127558248644682) (lf 23891583074) (lf 23891583074)) (lf 3473791))) (node (node (node (lf 1105927) (lf 963870384875814966) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 1053944575440011322) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 7305658335394219212826) (lf 15638077641) (lf 15638077641)) (lf 2023635)) (node (node (lf 1695879) (lf 1035911484024455192) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 828750301493461000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858317001) (lf 7674737337554715590692) (lf 114912858317001) (lf 114912858317001)) (lf 3277079)) (node (node (lf 47830836371475) (lf 128653330300956) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 7305604284502109274124) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764505) (lf 1044943977012838448) (lf 119311441764505) (lf 119311441764505)) (lf 3359063)) (node (node (lf 6862900449933387776138) (lf 117659287601196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 7305676346494193844244) (lf 1515681) (lf 1515681)) (lf 128108608643239) (lf 981868290710913048))) (node (node (node (lf 79791760605864921497911300) (lf 12483354682) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11544076450) (lf 117661971955796) (lf 11544076450) (lf 11544076450)) (node (lf 99740291233317385788735498) (lf 7674584212968361459744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575)) (node (node (lf 9731940489) (lf 981868289704280088) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 999890385868472328) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 972874287675736102) (lf 6107586579) (lf 6107586579)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 426024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 1044926382410612748) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 122059079745606) (lf 122060489244874) (lf 122060489244874)) (lf 3359079)) (node (node (lf 87971467575444) (lf 954865381221548084) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235375299) (lf 1071975468502990868) (lf 15235375299) (lf 15235375299)) (lf 8781695141208057757862) (lf 10469212171))) (node (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 100617059360931) (lf 14630715482) (lf 100617059360931) (lf 100617059360931)) (node (lf 182524299550794) (lf 127555698163744) (lf 182524299550794) (lf 182524299550794)) (lf 3260675)) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 972886380290555912) (lf 12819226795) (lf 12819226795)) (node (lf 14564368595) (lf 999907980068044838) (lf 14564368595) (lf 14564368595)) (lf 3522869)) (node (node (lf 119307280507017) (lf 119854821228584) (lf 119307280507017) (lf 119307280507017)) (node (lf 102816351084699) (lf 972891878117212172) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 1044949475510583358) (lf 6913040483) (lf 6913040483)) (lf 3506547)) (node (node (lf 12819095707) (lf 14630469684) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 999890386807996438) (lf 1630279) (lf 1630279)) (lf 1630363545428901930) (lf 1026915282100977708))))) (node (node (node (node (node (lf 155653) (lf 11543863340) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 7379535399074901999670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687883331) (lf 1044931880639922198) (lf 56630687883331) (lf 56630687883331)) (lf 129207851638955)) (node (node (lf 81000834017446539126980612) (lf 14362402902) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 15704457322) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 1044943975939096608) (lf 13758980237) (lf 13758980237)) (lf 3547567)) (node (node (lf 10403111059) (lf 837755296490618908) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 999913475612999688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 999913477626265638) (lf 47834326425623) (lf 47834326425623)) (lf 3244351)) (node (node (lf 101715094446217) (lf 128650914381864) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 1071984264059142156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 972891882009526342) (lf 15504023779) (lf 15504023779)) (lf 3449251))) (node (node (node (lf 1335435) (lf 128652189450292) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 900822188109135930) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 999913476552523798) (lf 44535120453641) (lf 44535120453641)) (lf 1076488969238724782)) (node (node (lf 81605370723245044590002182) (lf 8412417942723020161048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 7305586267904576503816) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 7305703376888051138596) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 7305577262904345001996) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 127557845729322) (lf 118211661586583) (lf 118211661586583)) (lf 3342667)) (node (node (lf 85232590831888008332066826) (lf 8043618180232095678508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 6493992585651732906004) (lf 12819292335) (lf 12819292335)) (node (lf 128108474425509) (lf 1071984268622544976) (lf 128108474425509) (lf 128108474425509)) (lf 117656804573195))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 119860189937736) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 127555698114586) (lf 128107668971721) (lf 128107668971721)) (lf 135255098540210)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 1044923083607244808) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 972891879727824932) (lf 114912791199888) (lf 114912791199888)) (lf 3244315)) (node (node (lf 84023517546408279848181766) (lf 900814488306286632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 7305631306099873546252) (lf 101717107957927) (lf 101717107957927)) (node (lf 977398781112287384) (lf 122060287639600) (lf 977398781112287384) (lf 977398781112287384)) (lf 3440987)) (node (node (lf 1286173) (lf 981879284820557868) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 118759605043220) (lf 5570617411) (lf 5570617411)) (lf 135805324288167) (lf 774704906874748956))) (node (node (node (lf 109960827576454) (lf 954873081225707592) (lf 109960827576454) (lf 109960827576454)) (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 7674593220167616217120) (lf 129207314784459) (lf 129207314784459)) (lf 25233924214)) (node (node (lf 11879456905) (lf 774704900767809564) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 7674638242969750470664) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 936849888703545382) (lf 14698602707) (lf 14698602707)) (lf 3457321)) (node (node (lf 13745439023113) (lf 1053944574500093992) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7305703363693911605260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099679) (lf 122059750834256) (lf 122610245099679) (lf 122610245099679)) (lf 3457387)) (node (node (lf 2214846491) (lf 12482723892) (lf 2214846491) (lf 2214846491)) (node (lf 15369609411) (lf 7305631311597431685142) (lf 15369609411) (lf 15369609411)) (lf 128108541542600) (lf 100059182333963)))) (node (node (node (node (lf 155659) (lf 102263641554996) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 112162400469046) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 122058139942934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207784521898)) (node (node (lf 112711552868493) (lf 119855828107354) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 7674476113383164837896) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 122060287508512) (lf 5436465227) (lf 5436465227)) (lf 3227913)) (node (node (lf 14161240211) (lf 1026906483658752028) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 127558248103944) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1540295949585793046) (lf 127558248349734) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3547567)) (node (node (lf 119307817394313) (lf 900814488306352172) (lf 119307817394313) (lf 119307817394313)) (node (lf 434221) (lf 999881590580625428) (lf 434221) (lf 434221)) (node (lf 15772475619) (lf 127557845958726) (lf 15772475619) (lf 15772475619)) (lf 3187075))) (node (node (node (lf 1597603) (lf 1138740) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 116560715481146) (lf 3422871587) (lf 3422871587)) (node (lf 15638012103) (lf 127558248218646) (lf 15638012103) (lf 15638012103)) (lf 974947)) (node (node (lf 1433745) (lf 83566373699608) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 5903651732698609958920) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 1044931881579446308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178773)) (node (node (lf 116558434312338) (lf 116558702215196) (lf 116558434312338) (lf 116558434312338)) (node (lf 3557072917) (lf 999880490532110348) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 118759605272624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178833)) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308705) (lf 1044925283435839508) (lf 12819308705) (lf 12819308705)) (lf 1892455) (lf 83571943735320))) (node (node (node (lf 1122313) (lf 954865384644313146) (lf 1122313) (lf 1122313)) (node (lf 29139809902597) (lf 13422755912) (lf 29139809902597) (lf 29139809902597)) (node (lf 8560262142083443769480) (lf 999907979262738458) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8121147479)) (node (node (lf 5435957261) (lf 8043681219631762702360) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 972867688592605192) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 127558248333348) (lf 5839167571) (lf 5839167571)) (lf 3211553)) (node (node (lf 100615985504407) (lf 1053936877918584872) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 7305649320498383061004) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619183690) (lf 891817192172601406) (lf 190221619183690) (lf 190221619183690)) (lf 3375457)) (node (node (lf 18143888187405) (lf 11543707692) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 972886381095862292) (lf 1663171) (lf 1663171)) (lf 127008828350631) (lf 837755301658050588))) (node (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 56628540153895) (lf 125358687682646) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 828759099197227040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25636552814)) (node (node (lf 14027202705) (lf 1026906483658653724) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 891813890416492552) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1071957877524906022) (lf 14698569875) (lf 14698569875)) (lf 3260715)) (node (node (lf 84122774184073) (lf 13690830888) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416630936) (lf 118759604977676) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 15571026104) (lf 122610177917086) (lf 122610177917086)) (lf 3309935)) (node (node (lf 4228112411) (lf 13690830900) (lf 4228112411) (lf 4228112411)) (node (lf 15369674953) (lf 7305649325995941199894) (lf 15369674953) (lf 15369674953)) (lf 15638249672) (lf 117656804573224)))) (node (node (node (node (lf 548883) (lf 116557292929076) (lf 548883) (lf 548883)) (node (lf 88521357631641) (lf 981884782378696758) (lf 88521357631641) (lf 88521357631641)) (node (lf 127008023044291) (lf 1044939577221431318) (lf 127008023044291) (lf 127008023044291)) (lf 7449960527)) (node (node (lf 918828891648401546) (lf 15436177510) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1333088032240467976) (lf 828743704423596040) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 828753601907441700) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 46731190542357) (lf 85769960456220) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409680) (lf 5682263784414951669772) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610110881991) (lf 1044931881982099498) (lf 122610110881991) (lf 122610110881991)) (lf 3227975)) (node (node (lf 7969714099905612644488) (lf 1026915279751774252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576148527) (lf 7453178241490100633620) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772442787) (lf 1044949476315889738) (lf 15772442787) (lf 15772442787)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 837769595577647158) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 7453205266386399789082) (lf 128107668906183) (lf 128107668906183)) (lf 679987)) (node (node (lf 1695883) (lf 7822194189957278826520) (lf 1695883) (lf 1695883)) (node (lf 8633859947400709554314) (lf 6051252706886319079432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 127555698196516) (lf 5436448785) (lf 5436448785)) (lf 3162391)) (node (node (lf 47830433718291) (lf 119857237147676) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 7674521151578461880332) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 7453376415266868084784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391829)) (node (node (lf 120407194820755) (lf 8043735273822407524396) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 7674593213570546450452) (lf 1564833) (lf 1564833)) (lf 13208400242012121219110) (lf 900803493189845003))) (node (node (node (lf 40134926082057) (lf 1026922978682372154) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 126457528238156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829174300739) (lf 6125057710773940551712) (lf 58829174300739) (lf 58829174300739)) (lf 974903)) (node (node (lf 3288604689) (lf 8486457120597125791768) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470540) (lf 7453232278088559411208) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 7305703377987562766374) (lf 6107619411) (lf 6107619411)) (lf 3227941)) (node (node (lf 118209782210711) (lf 102258474123304) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 828753600296828940) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 909835988728627270) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 86322065875085) (lf 1053942375476805684) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1044949472692011028) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 963856091224653852))) (node (node (node (lf 1155211) (lf 13691314252) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 891813892027105312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3187075)) (node (node (lf 1812111379) (lf 6862963500321660567580) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 7305766411889671651336) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 7453376409769309945894) (lf 186922681647124) (lf 186922681647124)) (lf 3244337)) (node (node (lf 101715631349911) (lf 981902372551442472) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 7674737324360576057356) (lf 105015911276715) (lf 105015911276715)) (node (lf 2883616) (lf 7674737351848366751806) (lf 2883616) (lf 2883616)) (lf 3391859)) (node (node (lf 12819112095) (lf 1053959967663112244) (lf 12819112095) (lf 12819112095)) (node (lf 125358554284226) (lf 7305658333195195957270) (lf 125358554284226) (lf 125358554284226)) (lf 61030076604459) (lf 9060679720)))) (node (node (node (node (lf 1204359) (lf 125353386082356) (lf 1204359) (lf 1204359)) (node (lf 10805813401) (lf 1053942376416755766) (lf 10805813401) (lf 10805813401)) (node (lf 8486466154191170060422) (lf 1044943975268007958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407411994831)) (node (node (lf 647185) (lf 1106040) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 1044916486537379848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1044926384021225508) (lf 14966989007) (lf 14966989007)) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 8486340029205837201436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 6272559594774731063308) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 7453376411968333201450) (lf 119311441649815) (lf 119311441649815)) (lf 3457353)) (node (node (lf 7969822190145161560200) (lf 94566053478444) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11732412989545260630046) (lf 7453205263087864905748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848542244) (lf 1071984268219891786) (lf 195719848542244) (lf 195719848542244)) (lf 3506559))) (node (node (node (lf 73735) (lf 981884783385329718) (lf 73735) (lf 73735)) (node (lf 15235080355) (lf 12483231802) (lf 15235080355) (lf 15235080355)) (node (lf 14027399305) (lf 1044928582373425178) (lf 14027399305) (lf 14027399305)) (lf 2023603)) (node (node (lf 1433759) (lf 1053925882802372632) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 7305631303900850290696) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 972886382169604132) (lf 114912724066449) (lf 114912724066449)) (lf 3293463)) (node (node (lf 47832446984211) (lf 10469965852) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578662) (lf 7453178237092054122508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441666201) (lf 7674755358550294872112) (lf 119311441666201) (lf 119311441666201)) (lf 3408215)) (node (node (lf 8043492070650799079562) (lf 963864886311043116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1450145) (lf 972870987932844052) (lf 1450145) (lf 1450145)) (lf 135805726957799) (lf 1035911486239457304))) (node (node (node (lf 79791760605869320014209030) (lf 12482723851) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125355869642914) (lf 963886876543598676) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 1044925284241145888) (lf 120410416455883) (lf 120410416455883)) (lf 16577781975)) (node (node (lf 10805715085) (lf 125354526933016) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 1044926382142177288) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 1044931881713664038) (lf 14430150867) (lf 14430150867)) (lf 3227943)) (node (node (lf 7896026205551489900678) (lf 8053489704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 7305676342096147333132) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 127556637884486) (lf 122060489244826) (lf 122060489244826)) (lf 3457383)) (node (node (lf 87971467575436) (lf 981886979388424244) (lf 87971467575436) (lf 87971467575436)) (node (lf 13758963907) (lf 1071984264596013076) (lf 13758963907) (lf 13758963907)) (lf 9076843046387410583718) (lf 10470121500))) (node (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524098199564) (lf 7305766425083811184672) (lf 182524098199564) (lf 182524098199564)) (lf 3318163)) (node (node (lf 10134659219) (lf 8486276978811053899804) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 999907978054778888) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 1044943976341749798) (lf 14295916693) (lf 14295916693)) (lf 3359031)) (node (node (lf 119309428007063) (lf 15301640232) (lf 119309428007063) (lf 119309428007063)) (node (lf 104466155454634) (lf 999913475881435148) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 122060287754302) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 14966579355) (lf 15301640244) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 1044928582104989718) (lf 47833655337027) (lf 47833655337027)) (lf 1630361895557480490) (lf 1035922481355735084))))) (node (node (node (node (node (lf 286725) (lf 94567060668460) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8486340043499488362550) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 891813891356016662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130857656139978)) (node (node (lf 81000834017453136398098442) (lf 117656804851798) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1035927981531652230) (lf 5460866824533992112136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 7674755349754201849888) (lf 14027432077) (lf 14027432077)) (lf 3383707)) (node (node (lf 12013723795) (lf 900805692213329948) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1044949471886704648) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 1044949473899970598) (lf 65426780905495) (lf 65426780905495)) (lf 3277119)) (node (node (lf 119307280490633) (lf 983080) (lf 119307280490633) (lf 119307280490633)) (node (lf 483381) (lf 828744804740546580) (lf 483381) (lf 483381)) (node (lf 15772459235) (lf 999913479773749318) (lf 15772459235) (lf 15772459235)) (lf 3473785))) (node (node (node (lf 1597579) (lf 425991) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 112162668904506) (lf 2617548835) (lf 2617548835)) (node (lf 180325276262470) (lf 1044949472826228758) (lf 180325276262470) (lf 180325276262470)) (lf 131407344681134)) (node (node (lf 1187979) (lf 8486204919017992585240) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 7674521149379438624776) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7453277329477995986980) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 117108525703317) (lf 112160655638556) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 7453151215494289850380) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 855785096081817648) (lf 135804653068487) (lf 135804653068487)) (lf 3375437)) (node (node (lf 85232590957989897410068490) (lf 8412553061706957799468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 7305649324896429572116) (lf 12819292319) (lf 12819292319)) (node (lf 15369789605) (lf 15571075288) (lf 15369789605) (lf 15369789605)) (lf 1105931))) (node (node (node (lf 1237127) (lf 12214951990) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 7453376403172240179226) (lf 119311039013001) (lf 119311039013001)) (lf 2023543)) (node (node (lf 1140957193) (lf 837753101628162072) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 828752500516749320) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791167120) (lf 1044949473765752868) (lf 114912791167120) (lf 114912791167120)) (lf 3277083)) (node (node (lf 84023517546408279781031942) (lf 954857684640038952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 7453205258689818394636) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374549144) (lf 127557845778480) (lf 119311374549144) (lf 119311374549144)) (lf 3473755)) (node (node (lf 18143888236565) (lf 125355869110316) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 127555698065428) (lf 6644359235) (lf 6644359235)) (lf 128108608413863) (lf 85770967089180))) (node (node (node (lf 109961364447366) (lf 963880280480464968) (lf 109961364447366) (lf 109961364447366)) (node (lf 30239321546787) (lf 14228062292) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416439491) (lf 999890387479085088) (lf 120410416439491) (lf 120410416439491)) (lf 25233924214)) (node (node (lf 14026940553) (lf 85765396955164) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 972874285662470152) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 118759605190694) (lf 14430134467) (lf 14430134467)) (lf 3162411)) (node (node (lf 18143619768329) (lf 12482723880) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 972874285930905612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177982670) (lf 127557308973136) (lf 122610177982670) (lf 122610177982670)) (lf 3162479)) (node (node (lf 2214846487) (lf 102262634922036) (lf 2214846487) (lf 2214846487)) (node (lf 15369674947) (lf 7674566193072293806102) (lf 15369674947) (lf 15369674947)) (lf 15638249700) (lf 102263641554984)))) (node (node (node (node (lf 286731) (lf 102263909990452) (lf 286731) (lf 286731)) (node (lf 2214830097) (lf 918834387595395126) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497987) (lf 127555698081814) (lf 118210990497987) (lf 118210990497987)) (lf 1071985919098699946)) (node (node (lf 112711552966797) (lf 15301640199) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 6051198663690790535176) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 127557845647392) (lf 5436465223) (lf 5436465223)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 1035913683047710748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227842846736) (lf 1071978766232567816) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110882003) (lf 1071984265803972646) (lf 122610110882003) (lf 122610110882003)) (lf 3457347)) (node (node (lf 119309428072601) (lf 954857684640104492) (lf 119309428072601) (lf 119309428072601)) (node (lf 434205) (lf 1044917586854330388) (lf 434205) (lf 434205)) (node (lf 15504007363) (lf 127558248611910) (lf 15504007363) (lf 15504007363)) (lf 3219847))) (node (node (node (lf 873787397950750854) (lf 9060679732) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 6644097059) (lf 117660227125306) (lf 6644097059) (lf 6644097059)) (node (lf 13490512009) (lf 1071984264730230806) (lf 13490512009) (lf 13490512009)) (lf 974931)) (node (node (lf 1695889) (lf 1026904284635398168) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 7305604282303086018568) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 891813892295540772) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 116558702747794) (lf 8043744272225569259548) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387137825643986964) (lf 1044916486805815308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 127555698294832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244369)) (node (node (lf 102814874558611) (lf 837764096744439852) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 6494001592850987663380) (lf 1564857) (lf 1564857)) (lf 61029808365639) (lf 83571943833624))) (node (node (node (lf 22541666164741) (lf 954865384912748602) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528894308389) (lf 116561923440716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1044943975536443418) (lf 1663051) (lf 1663051)) (lf 8121147447)) (node (node (lf 2214731785) (lf 109961363914776) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 1044925282630533128) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1071984265669754916) (lf 6107603027) (lf 6107603027)) (lf 3244321)) (node (node (lf 118209782161559) (lf 11543085096) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 7674584201973245181964) (lf 135802102669479) (lf 135802102669479)) (node (lf 190221619183642) (lf 936853188446388286) (lf 190221619183642) (lf 190221619183642)) (lf 3408225)) (node (node (lf 2214830093) (lf 900819985864507444) (lf 2214830093) (lf 2214830093)) (node (lf 1728707) (lf 999907978860085268) (lf 1728707) (lf 1728707)) (lf 135805726941383) (lf 837755301926486044))) (node (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 30239724199971) (lf 126458199326806) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634004080183119200394) (lf 7305703374689027883040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 210014640652350)) (node (node (lf 7674638256168252833928) (lf 1053928081825529884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 936849886690279432) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 7305766428382346068006) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309867)) (node (node (lf 101715094462613) (lf 112158239719464) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 127555697999884) (lf 1531963) (lf 1531963)) (node (lf 122609909481630) (lf 15571075256) (lf 122609909481630) (lf 122609909481630)) (lf 3342703)) (node (node (lf 4228112407) (lf 1035944469373550644) (lf 4228112407) (lf 4228112407)) (node (lf 15369674957) (lf 7674584207470803320854) (lf 15369674957) (lf 15369674957)) (lf 15638233288) (lf 126453166161960)))) (node (node (node (node (lf 548899) (lf 117656804573236) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 125356540198966) (lf 10805829789) (lf 10805829789)) (node (lf 127008023109831) (lf 7674737329858134196246) (lf 127008023109831) (lf 127008023109831)) (lf 7449960495)) (node (node (lf 918828892453707914) (lf 126452897874022) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1333091880732491784) (lf 7305577260705321746440) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 7305658340891777351716) (lf 7449731143) (lf 7449731143)) (lf 3195149)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 5903624713299868942348) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 891813892698193962) (lf 135804653084887) (lf 135804653084887)) (lf 3260743)) (node (node (lf 7969822190145161576596) (lf 1035922479140732972) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 972862191839690772) (lf 4228341815) (lf 4228341815)) (node (lf 8634112179769926238370) (lf 122060287852618) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 900819990092513334) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 972865490777276442) (lf 128106595147913) (lf 128106595147913)) (lf 1666396739890462770)) (node (node (lf 1302663) (lf 8412490000317058220056) (lf 1302663) (lf 1302663)) (node (lf 8633913991695816810634) (lf 6125039683181291503624) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436416017) (lf 7305766427282834440228) (lf 5436416017) (lf 5436416017)) (lf 3211543)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 1044917586317459468) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 7674737344151785357360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424597)) (node (node (lf 120409073901723) (lf 116559775957036) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416589985) (lf 999890386673778708) (lf 12416589985) (lf 12416589985)) (lf 131407277777123) (lf 954846692946640920))) (node (node (node (lf 79790579942186610048679940) (lf 1035930177937129530) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044026257412) (lf 13691191372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99739700883462732043010058) (lf 6493992592248802672672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798679)) (node (node (lf 5436088337) (lf 116558433779736) (lf 5436088337) (lf 5436088337)) (node (lf 95119165653132) (lf 7674593206973476683784) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151171) (lf 7453277330577507614758) (lf 5839151171) (lf 5839151171)) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 116553870114856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 7305658327697637818380) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 936857586492899398) (lf 122610245001371) (lf 122610245001371)) (lf 3391845)) (node (node (lf 88521223348365) (lf 12214255668) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 122060287410196) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 1026906486007955484))) (node (node (node (lf 1269899) (lf 13690830859) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952419553286) (lf 126458467762266) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 936849888300892192) (lf 1679437) (lf 1679437)) (lf 3195139)) (node (node (lf 3422724115) (lf 7379472334386467536924) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 1044939576281907208) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 7674737338654227218470) (lf 186922681647124) (lf 186922681647124)) (lf 3309873)) (node (node (lf 119307817394327) (lf 14362001448) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276699) (lf 999907978323214348) (lf 105015911276699) (lf 105015911276699)) (node (lf 23622975520) (lf 972886383914434622) (lf 23622975520) (lf 23622975520)) (lf 3424627)) (node (node (lf 14966595743) (lf 14362001460) (lf 14966595743) (lf 14966595743)) (node (lf 125358554316994) (lf 7453232285785140805654) (lf 125358554316994) (lf 125358554316994)) (lf 1630363545429098570) (lf 94567328546860)))) (node (node (node (node (lf 1335431) (lf 126452897726516) (lf 1335431) (lf 1335431)) (node (lf 10805813393) (lf 12214796342) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093574) (lf 7674755344256643710998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 131407411994799)) (node (node (lf 385055) (lf 983051) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 5903633718300100444168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 972870989006585892) (lf 16040730831) (lf 16040730831)) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 8633913981795782049820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550856883) (lf 6493920523659648335884) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 7674737340853250474026) (lf 135804250415255) (lf 135804250415255)) (lf 3162443)) (node (node (lf 1269787) (lf 8043600165833586163756) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 972865490374623252) (lf 12819325111) (lf 12819325111)) (node (lf 195719848542244) (lf 122060287901776) (lf 195719848542244) (lf 195719848542244)) (lf 83571943604235))) (node (node (node (lf 188423) (lf 1026920779659116598) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 112163608428616) (lf 12013887651) (lf 12013887651)) (node (lf 15638143177) (lf 7305703371390492999706) (lf 15638143177) (lf 15638143177)) (lf 1859795)) (node (node (lf 1695903) (lf 10200973336) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 7674566185375712411656) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199944) (lf 1044943976207532068) (lf 114912791199944) (lf 114912791199944)) (lf 3326231)) (node (node (lf 47832447049751) (lf 94561490010152) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578646) (lf 972862191302819852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307448473) (lf 1044946176036126768) (lf 119311307448473) (lf 119311307448473)) (lf 3490135)) (node (node (lf 8043618172539944263818) (lf 8486484153190006341676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104465954111648) (lf 972874286467776532) (lf 104465954111648) (lf 104465954111648)) (lf 131407277777095) (lf 1053925884748972056))) (node (node (node (lf 110511187435657) (lf 12483387450) (lf 110511187435657) (lf 110511187435657)) (node (lf 15302172834) (lf 119860995244116) (lf 15302172834) (lf 15302172834)) (node (lf 129206509478091) (lf 6494001599448057430048) (lf 129206509478091) (lf 129206509478091)) (lf 16577781943)) (node (node (lf 11879456909) (lf 126454038577176) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 828759097586614280) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 855785095410728998) (lf 14698586323) (lf 14698586323)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 12214255656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 972870987395973132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 936859785516154954) (lf 122060489179290) (lf 122060489179290)) (lf 3359083)) (node (node (lf 86321998758028) (lf 1026922976333217844) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295834819) (lf 7305604289999667413014) (lf 14295834819) (lf 14295834819)) (lf 9076870068535266164902) (lf 85770967646236))) (node (node (node (lf 42334217805837) (lf 116557293224020) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 128658162139236) (lf 127005875364007) (lf 127005875364007)) (node (lf 182524299550732) (lf 1044939577892519968) (lf 182524299550732) (lf 182524299550732)) (lf 3350935)) (node (node (lf 10403094675) (lf 8633850931400998748188) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 7674755336560062316552) (lf 12819226791) (lf 12819226791)) (node (lf 14564368533) (lf 7674755353052736733222) (lf 14564368533) (lf 14564368533)) (lf 3424567)) (node (node (lf 88520954912905) (lf 125352379449384) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 1044949472155140108) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 127557845893182) (lf 7181492323) (lf 7181492323)) (lf 3375481)) (node (node (lf 12819095703) (lf 15435874356) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 828759098526138390) (lf 56629748359235) (lf 56629748359235)) (lf 131407411962059) (lf 11543085063))))))
set_option maxRecDepth 524288 in
private def p30668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c6e14f0983e6030a783c02d07ed3c16118825e9e07104c2994dc780f2371a032c04500c91a9e25385e0814b1a9c0524f0181da126c0614eff81da19fe24e80c282db19fc042406182da018277ec0711d293bee38886889df300f403986751dd13b861e18ee09cff39fc0524e5385ca394a77bc7130e431e3c390447180f611c2350c03d014a1a843c6868900b6001c76e4e81814a3a040a1447580f611d277ac04905e6030a779c1ed00de3bca370c3370dc13bce07d8ef1866e3a52772cee508e93bbe01880849ddb1a343754ee9891a00f41e18ee89dd700f4774c42508111a9635280a49dcf1cb425c4ee58042030a352c6a50d1a016a355c6ab01493b8e01e816702853b862fa845a9dbf1a840524edd9cae09d23bac7910eea18da743c03d051a00d402b4e6382ce033c14782df0dc300f4743874b0dc209cc00980071cc53a1e01e86910d7a3a1a73fce7f04ed1c1e3b587069db71ae43624e698032029473486768ddf1d2c3774ed9808e080428c81589da707b40378ed29daf097c76ac23305a91c6e385871a9da70e740d187090e961b2233fc67f01493b461668ecf8466096a351c6a3014939ae1b980a51cd6068a766ce99042539de1188e769d970e1c51a4ec9807a031c04080591d8f1a3434c4ec581f6050214dc3730535392e0248e4a9d87133c2794ec180e20a6a75fc2930dca1e1a75eca01070e28e275dc38713553ae63b586ec9d6f1cc4385869e8d3b1bbc3a5869c9d6b0e1c48f409180ea037c16780909d6708740ed4eb185e60a02372c7710dc9390e2678e428d071a0c39c4e4b85e6392a757c4c90ae93ab63cb87438f221d0a755c4330985380e2ba84c90cd11e0e3c287828d531aa405247358f221cd2373c6e71c060c22754c6530ce13a9e0fd83a88f271e543c98e369d4b038c0b980609d47127c0614ea1895615b274fc23104b523d61c388f49d3b1e343734e9b845616cc13c46dd8efa1b7274cc6cf0d1b1df43464e9180820a3c7484e9782ce084a74ac03f014a3a040a34e93817e0ea2748c03300ad1a5e3c786968dd31e3c3744e7f9cfe1b72745c0411d151b660f281c9014a020c33fc6a10f1a1a5233ec075012119d638d80a50cfe1aaa128c6d90dc219d433e86890e320942747c6a501490946128805a8e2b1df438a4e8d894615c2745c22b04e93a2607d86f69d0f015c0028140861b0c3405246f381020c2434b878f0de53a1603d849901853a0e74080a48def1bdc05246b98efa1ae2740c6b91cff1df435246f78d4e37ec0a0430d8d520c3435ac67d0ded09460048408849b1e3435a42498492094412689949cfb05840304e7b807e00d406781671cf3015c728c0a51ca21a2273bc2ff00920d241404e758ed61b1a72fce5f0db139ce0f581409ce30bfc1b24e6f8f1a1b62736c04500c11b0e3c786c28e231e343884e6b8d8639a63c786a29ccf084c0528e510d9506fe03b81be9ccb03f40ab46bb8d761dac36f4e638282015c730c6b51cbf1e343444e5d8426047436686af8f1e1aba72ac0791ca937be03d8dee9cb719f43704e598f2e1d863c887609caf1b84052867d0d51395617d82b6838701dc0e14e53845609ca0e1c10503851bc618480a50de239463c686a09c9f02ac05683a89c9b012417f8e4b84620a02033c04500cd3926016825a9c8f01dc0e14db78c9236da380c66106d6053c19083628d0b1a143804e45847608f43224e4389ea390639c86690d071a0c3c44e3f9c5e1a1e34387929c7b08342ba4e3b829e0d9271cc64b0cc938de32486708df31e4437c46878d0e1dfc3344e358c9219a2719cdf3005d38c6119825c9c5f195433846fd8f2a1bf2716c12703b538ae26a854e9c53137429d8e27824e14023bbc4cf09e91d063bb86368e6f1e1439b46ff8e661a063ca8740867f1a0437f833e9c4b18dc3a287850eed388e399873b8f2a1cea710c37f07020c9415a4e1f805200ac2cb4e1d843e022c0ee465b8cb6386e09c850a9c330bec1594e1785f20ad270ac6651c2715cc264c7830f0a1d4225fc4bf015e1322708c4cd09e5383e01583f09c1b08d411983829c170dfc1c1807904660bec15a4e098a5214840874e07808a0394030444b808a112c0334dd187a63742702c07b09420f4c23a4e038f1a1bc2700c0af017e088a6ffc04b0836197420c4063808a038c0bf80629bfb1c5c6fdc76b0d7537e620d85b98b72170c3224df783ee15b26fac0b5017600ba6f9c235046e1912297c65d0a5e012c250841a9be3012c25084189bdf128c23a4ded830204a26f5c4ab018537a608184ee9bcf18e431f85309bcb07dc2b44de381c607cc0b982229bc3038c022818b00c1377e0718045031a11040314ddd830615226edc16b01fa04aa224c045089201926ecc49d098d375e02280e500c93756022844300c9374e17b86289ba301ec250846c8a6b14d431d852e9b9f07dc1114dcd8a6214bc32e856a9b9301ec1e68dc88ad7126c02584290796106a2b3c56b017e159a6e5c04501ce10f40324dc9890212642364dc785fa0ada6e2c239056517ee22985fa9b87199c2ce8dc18f021d5e3c887569b7f190c31d81f903f60d8a6dec4530aa536ee081810d03b536e632485e10c2236de333866f0efe36d63ca87929b6719343344db18c9e19a2270c4e109c600ba6d7c23905f20a226d6c4d50a99) (ReplayFast.packedGroup 6 0x13ca7ecc08f0366077a7ebc14f1fab198429b4fd38cc20d8a7e8c3cf07e13f3e26e85009f9b19840a783629f970aac1c14fc98b0e181a7e3c4650ab53f163a785729f8706cc2ae4fc1879a00ba7dfc58b005d3ef639a84f89f771e043344fb98e9e1d4439a878309ea18bc3344fb78b1616240174fb5895e15ca7d9c4df0ab53ec615586089f5f06240ed4fad8b0e16aa7d5c2ab06f91cae39587469f5301cc0388fa29f4f38ac7d2c7450f0619a27d1c57d0bf93e8626785529d4f0bec1bc8ea69f3f010438c87151cb63e76747800f04e93e6e70e80c300ea07727ccc3cb08561062366c2130d9a0202609c1eb03da304a7cbc6970e253bee2048efb00b53e560fb80eb0cfd3e4601b803f01923e443b98f93849a1a527c8c1cd01013e3e170839c9f1b16343034f8b85c23e26354870907393e1e77d80589f0b158c272855a9f0707e408281ba9f0303946ea4f1b83d23c6a7bfc1ef066e0502798c2e504563cc21fbc5a907e60fdc21f85009efb03fc0f881d103753d0e1e585291e851a76172822b0d393dee0dd81bf021a156a223c44700d13a4601881c90105173e2ca8e908b9317242e786449ef3165c32243d787ae0f543224f778e36101a735c07105ce39aa7bac3d107e13dce24d841a8e831d043a2854c9ee3133c2a64f6f870e068a7b6c2271d0e397e72f82729ed70e3408e4f69894e10827b3c42d08353d9602381ff01853d8e76380829ec308040ab4f5f81ca3ca27aec2f706293c260238f089eb70ba47474f5986e607b40d14f57863e0e0a7aac3a301853d4e17a82031dfd37ae1018dea9ea318a43138f4f8b1a18327a6c70b0dc53d2e07e815e8d9b1a5c3664f2d87a20fd2387c4ab1e590f261e4870e9bd70c0c6f54f498b0e18327a3c6b10d313d162c685dc9e87129c20c45a58b4a19127a0c44100cd3cfe24483f09e7b126c20c4f3b8d7609e200ccdfb00313ce606e84c69e6f15842b84f3587960fc2799c02d07e53cbe3aa86ab0d121c6c7974f31973a1a2474e82c105393cbe02d8009080d3b9e3aa8ee69e5b0c0c3144f2b9c1a096a794c1851cd93c9e0a18edb03493c4628185689e030f2c2104ef9857a0252779ce5f1ca539ee25483cb08351bae73d86ea9ddf07fc07e81569dd70f2c21683f49dc716a41fa473f8e7e18da770c1e50d371a6c36882129dbf038424380948d3b020434e829c8dcf01c415f82290dcd0f461e883cf0c893b7602b8e611ce53b26071817f1cd90d9e0e583669d371d4c2b946f385be0a2c0658039058e1bca73fc6c702b110d628e8435083d39ee36e8e529cc7059c73946c78cc20d821b3c0f50d8d0d7e1af863d06cd1b9e16e86e68de701b4379416d80da05b26fcc0411db91e560208e7e8db3032436c4791809637e23c7c4931df1094602182508f1b079c73d452f8a5e14c2363c2e70d8d0a6e038829a861f0b84187478580e63b823bec2eb1de51dee0218e9a8ef301b4764477383ce3c423b8c04b1e011dbe0f38ee28edb079c731476b891e3baa3b3c06d1ddd016e01e805a80af00f402b4059807a016202ec03d00b9068e03781a284e70104139408580da021214ec0710539069603781a4834f01bc0d3440980861022040c06d010111660398458880f010c203440d80861032205c043081509e6020827884eb010413a4277808209da0a3c03f028d050e01f8142828b00fc0a24141807e050222bc07308ad020e0368082810f01b4043429f80e20a7a22dc07308b5018602380608e831e143a047598f0a1d62394c7910e5119e63be86788dab1df436a46b18efa1ac23aac78d1dbd19ce3c686728e3f1e343b3470d8f1a1c7a37dc70d0df51d4e3aa87528e931d543a4473f8eaa1cfa39cc7550e710f263b883c88ecb1dc43b2475d8ee21d72395c7710e551c763b8871c8cf71e5433d475f8f2a1d7a3adc7950eb51c2e385876e8e631c2c398474b8e961db236bc74b0dad1b463b586d08cef1e3c33b46d38f1e1b4a31bc77b0c6d1c3e3bc86368cf71dcc31b43c98e1e0f2200cc67b003119e633c80188cef19dc00c46738ce6006278dc0cf007a3c6a792c37303da0b9c1ce4e538082394a739c0fb007e39ca78cc1e51e313c8e06d8e6c9d6301247584e1780f2385a70cc0791c313c860758dd888db01ec236409780ea025a04ac07501290a06024828088df01ec237447380f611ca144c04905110a16024828485070124141428780920a1a15dc07905750ace03c82b2856b01e415a42b780f20ada6e2c0791b890ae603c82b88837012c20d4157808e055a0aec04702b9057e023815e80d30114034409380ea024a0adc04702b505660238158837b01dc0de41bb80ee06ea0e0c07703811076025841c883f012c20f4419809610626f8c3d31be1112607384489b5f01246d74f1f8d9e084a373c6e705393a960238ea49e3b011c0f9817502ad3c6e76680569ccb0af412d416b83e6011c0b58e649e3301bc07a81c703453a462c9802e973b03447484b47968e07240e38b26968f2d1c0e58b9c9e2f0b8406a83088d8f01c40f683730d8e068a73ec0db008a39f2762c1ed00820cdc762442180961082363c6c7053d3c562b6856f1d7313942b046c79d721b1a384c74b0e111c9638587248d831e343604f1380da032c163803901013c46079816302813c3e01583f69e1b01dc0fe8efe9e17)) (q (ReplayFast.packedGroup 6 0xeb457a81ef066e0bac3be8aaf03a607445458a9700da03cc74a44d38846012c268804515f615240238aa50f82058c27f8a9689a312c425b8425113a19ac3c0877f0f121cd46da8753156621d443e8e1109f213cc2ba862f09a6134433a816322021f0233ac7a70092011c022803b154219c433681e905d616cc33a840ca203058421181e702861afc38d90fd881a16b42f64875956612cc43a842307de17ba559c89d0cd61e243a987810e6a1094211804521fa2bcc58591011e4e2a745599105008a109458580bb016e14ec2b74ab3808a109458584b10966108c2a4854110fa058428184f31566133c4444ab3884a01142118b0b1e4e2a7488090fd15660eec87f4f2783122c0627f85489567079c2a580f31e4e050c55986b70aae1c848838b009d5f3abc335510989f61502883c3c308ad1e8e01d833705d61e8c74151058f82058c2ba51038f12081c3a985749e8f020c7a3811e9df7005c0038efaa203011c0228aaaa1ff01145624b99808e01145cc484b870e212a7cbcf97010543f602580451b1e2c362128b0ca1f7045c27c50f98096011458484251b1543de0258047084a30640b38c80a1eb012c024804515a6336664b829119a93266024804515ae32641488cd895cf0a2c1468ae6a1df02ec05b804b008e15bc877856ca1e7012c02384dd0a6543c60228b08a1df13942994b99970e2e6454a8047008a2f8e0b18aa29733011c5c3804515752e1e5cc816702d22e1a5cccb9902ca2f8a876c2790d76051a875c165181136ae6c785b31b5543a60258d5a9d3719c474d879c95d30a2c57450e78366076a850c3870f65427e84f90a0a1cb213440681170f65438e18f836899470a3c1468ca2a1c3012c02490df8b0a177286ec04b008a2bb41478d28a1b7007c12f50d9817602a42634e23899a4364711865aa1b3045c7f550d78d1e1c5c212840700120162302c6030c0a175a7c7c1e91f1d435616f8df884a3094413a50d38c7e190c12150d1821604040ed50cf8576433618f837ea1970bb413a50c981b601a2863cdf508354316254841aa187171c82850c18c3a16342eb50bf815e02b431550bd890a42ee1e6846ca1730b8c0658e8ea16f391414050b583d603ec0a350b381ba074c33e50b187b61912857c0a9014e3f02856c2e504f142ae0ea8fe6a15307bc0a350a788ba3e12793c1eb01f6071c0b18f26a14b036c03250a38eca1d1a850c7ab0f6e04643d7509fa13e1f1c08b87d2a13f04540898814a13b012414180250185426e3c090998eae166a84bc4dd212b198432246338c660cba849c57d0b3542460fa901ca11f02540ee508d8b0e0a94304508b8cc214b283ec45f09113d3e04782d497ff0f84017489b80f601e47a748478166009414087cf016a01ec03c8bff0bce3d2431288470fe6225444d826d1a4f334467185f519d92ffe059802505021f3c42387f3112a09b467547f997fe334c19b8d268fef1fdc83e87f8a113346c5b782c31a5d421e39d850aa10b092c2d0508380f601dc2af507f827230323fbc3890fed417e31b873909e52e4603a802300ee04b40ef466f8c2219ba418cb991722072459047cfa0fe1f3c41887f7870e1fda41ac07500f2009412f82d690630ee4407c07500f20b523e7c831106a41fc3fc880f20be1f3a407d073048a4204088880f06320cbc37d878b1b61420603a807703bd41fe1c4907d871a203a83dc65d1e0541e61cb8db6a0eb114c2a6486380f601dc83a48319062218a83bc4530bf941d626f8560a0e701d403c82d6a0e3009412d506f8062015a836c5b70c8941ae012825e867f0cfc3cc50698cd21a16342878aa0cf131c2445063a0ce418c1c583870f913ae603d80771d71419e03a807720ca05ac0ef4831870e20c2831d05f0f9e418c0b5906580ea01dc0ee5063804602c40ab905f0f9e01d403b821d03b1418605980a70629417e1c7880e9697072c5a5505d85f208e4141505b9cc2050282cc2f320a1415e11f82410c8941566d687430e9e15d2829c07105ba1aa2828c2310505413e24983c3081a3bdc22d504d8082089c3394f6787963d9a825c495078616cc20650498b66102a823c0df05960252822c1fb06f206ea821c6510cdd410607481f5018540fe074903d83ee030a81dc2f1059240e611982b2a06f038c736503596de00dc5e347938f261dfa819c4cf0a9d40c62d0902f9b82199a814c047205140b62728fc28b3f15f42cf4f879f0e101a815cead0a9d40a60258534a04f03ac06e8b28a04b00c4811c4790105404607a8165202140860f580fb0345407e7638080a03b01e417d80c2a0373724593501985fe0a0280bc0f301f62c5280ac10b1c8d404e33b868a9d0300fc740501183d6068c76d81429ddb3bb4760500f858640361158ec0a01716a412f422984520b1476050098b1e401e32f8644a00b02bc0568626a0070c4c04682d4a0030b7411482bf05393ffe0fc810502bd3f96253841e971b12847f24b8997162e3428a8b889d07079c74181449ffb0de470c4ffb8bf20e4c14c837c9ff3037c04a4ff7873e0c7c1be4ff58c2a19b271fc3971c7d3fce04781e09fe30bd41d44fef84da337a7f6c2070ae93fae26684f49fd3133475484f50e6e1e627f3c0ff03753f961e9841a9fc712141e683f09fc3137c2804fdf8e6a1d5c2cd863109e53f762668fdb8e6a) (ReplayFast.packedGroup 6 0x41146884c3b815219f415e81e701e605a40678033009600ec3aa86a30dee1a243748057173a2f241338cc51d8234425efc1c7038a05a4067804b01520124023803b15f630ec6208bdf0126079c2428c47077201cc2468c3f173a0b7c7284d21954a012c25b8d569a2f1a5c0404cf99d8e2e725e4cbc9009643d4652c28d19492be6022804b0846436425b8af89973073465c4cc581520b3433e4cbf80e208ac33b4cbd806e32e60648082971300dc0648b88996f0cdc3b64caf858e0212640c0bb0152130263bc2bd0b520972626c22704e5312e24280928d071a0c3354c438d0613ca619c0d1051e0b7c3aa8e810d12001402b47d5871e1f5260cc4251b4130461158df897db0b947454bcd851a3db25e4c307051e43d23c9c7931c692f060d990cc976b0e1c430422f98ee109463a422d845e08b433d4a998cf61dfa2efc423017602a402284b70bbe2ed42638a9897771c5c38a8dfb1d1e00340a14bb58bbe12dc5da8423017602a402284c71e4e2c0a5dac0bb0152108c02285df096e131c5774bb38cd61f0a5d4c5850b552c0631f86390a652ba65748adc955f155c2b645df88462abc2ef8f2716011b6603786d8960312dc55e8b00974f1c8436d4b9385d61b82580cb01096e108c05d80a90092007c2638d032016331414687f496ef20bc5a6c38f0fbd2c062118aaf0bbe3c9c05d80a9096e131c6d045df896e108c05d80a91602131c5ea45db8bbe18e42ed4b01896e108c86c8b4d1602436c5d44b0180922c045da4b4d80922ed42d48ba916030a343fa8abd9c2619aa557c4b7084602ec0548aaf098e2f0a557caaf157a060c5804abd896e108c05d80a915792c062118b00955f108c0238aaf02c22c04605816718f12abe25b8423017602a45578abd898e358a557c423157a2abc5804abd884613fc2a04aaf896e108c02480470042007400f85030a762a946b28ce5181231dc6b385170a1e033c0f383f509a6168c65886451d0e1a24126876f028a03ec198833718860ca41bb8d4e954b108c86c44d380423b8a25bc4230096012402380450042007400f84b709a2134c5768ce1180e356c6ac8d5d154a2f0427f85490a8237741fa81610a06145c2878c750b4616a40f38645195e3a1c344824d0ede051407d8331066e310419483771a992a96269804b09a201145768d59008e301c0248ce1096212cc25b8423022205940798aa50d121a2c348824d0d2e1abc35a8f7f1a9a2abc5b58abd169a0ec40c94b4d89a2011402584d315da011c60381650f812af6023804b180e03cc0228aed00660594088804919c202a401d8d2921ba0b7c18582bd012a19f424281c51aaa047c03984f10eaa15240f5819303a63102557c04500962bb4019801f01061d9c0e681cb057a31d46208ffd0762345c1618d28954b01140258aed008e301c0b28d5d009233847438caf0ceb16a486d44d389a2012c02384d3169a306a269c67509a22af405d80b70096134c2b78bce89a719d421184b7096613442698aaf154a1504278818f02c202dc054804b003a00cc0798b4d1906079c27d8b8916ee2e4c0e281c7012631342428b9b8ab606f25c9c033023e1ac478f4b89839a3d1a5a6c675167702ec05b856e95f72bec61981cb16892bee0e681c716752a9605d80b715492bd63358ad38d06384255ec675017602dc557818915492ace1268140955f19d421180bb016e151c552c56f21f119d626984230cea2a941dd8f2721ed2a9633a84d309a2011c55283bb0f452a960b4816717111e8e025804717ca05945cd467589a6134425884b3096e108c01086750f822a943d183f4954b02ec02380450a7643e40ca8fe11bed1e8e281842300960124023801f0f4633f460e8d8d17a2063c0798c850ede1adc6fd86970d1e3a1c5ce8cbf1a76096c15e82cf0ece2de23d1c5030096012402385a9154a063c3d18bf518c62ecc01980f30ede37ec3478057077243d23d1c18f0b52168c0258047003a007c3d18b8917ca306c5f685170a1e0a3474386450d121b045578c1106860ca41b783771e322f7a557c03b03d20bac3d087548f47063c2cc8503009600ec55787a3057a2acc7438c59174e03cc5ce876f194a1adc34b876707562d3465b8fe30f4e01cc65c4ab3809600ec344868b049a1b4c0a18145001a001400980f30eaa2e9c13582548f47012c55986891d0e31645d38b9d194a0dac1d587a3196d2ace025803b003e09340a18145001a03cc07d83370eaa2e4c5e482e51ffa2eea557c18f0096007400f809f03de07ac0f38c7d18b230cc641828d0a2e143c7b6864506620ddc1944aa5809601240238045183233e45e68195197a03cc7438689049a3dfc1d68d76954319243364a978af2166a545c4650c0d19d626984d1096212dc21186750f811e9e19b82eb1d0519d6281804b004206240c08d8d19021e9c1fa867507e51e9e023804b1832079c0248cf9003e16642d48cbd051a00d474382270d121a2c12686d30ede051412a800d01f60cdc15e878d189635dc1728ffd1a4119d687983ef0cba17aa269c4d1008a012c57e87a7096212dc05d80b715f6134c0b08189031e2a5c55e867510eb140c2b74675808a012c0238aa503ce03cc0248ad31d020bac16f8af507562b82269c04b09a2011457d804915a6011c55284b1096e108c05b80a90a8e140c2698abd0446))) (q (q (ReplayFast.packedGroup 6 0x9562118169019e10940198047017602a4024802109822fe461383f30b3216a41dc8bef18060a341138e870d161a5c369845504aa3be459a44b7808a05b40238aa5096e2a9a22ac1cd08a91b5e0e9809282db05b42ef86d702c612dc37046d78bbe05b425b86d70dea108c022816521b22afa37acbb315461e22359c4cf1fb51ab6343866c88031bd4184433580423cfa0b6c5df012208bc3d1833502da12dc55284008ceb152c2b44401831e011455f840107722b92200c04515fe124c039804915ae058407982df0962140c59d8b0482db0cd43d1822f031e05842ef8111084602ec054804500421acc0b683f108da13c425b8401151a024c0ed85571609100601b854b01e62afc0f381cd023e1ab436081a5160a155c558416d845e0ee424284230d660cd4022816d00da21d20b6c48508ee108c3d186b3066a08bc0c780910bbe044405b8045003a100455f8ab91512123c87f80d902da07ac5618aad0aae07840de416d806e01140248ab705be00ec0b682c70cea2ad2200c48508ee108c3598335008a100443ac4b715191b362ab81bc8803079c19a81610bbe03cc0488049008a00ec0e680c9197a1a5c25b840115ae0b7c57246b389023202258c1e701aa3a02200c6b70d4610040a143ff839a0ff606486cc866b2a9404884250bbe00cc3d1822f031e058402486b3019e0cd41ff8d0707fa015c1dc867519310ff62128049006603cc21180bb016e1a24345824d0e1a1abc3b784b11a0a140c1fe840108ee12142b48cff0a96115a1ffc0cf084a00ec1ff8875167e3a1c5a24b3f80760ffc2118425006603cc344868b049a1abc3b784b107fa12141dc8d3d195201cc826487580760ffc21286750772350a1ffc1e7019e03cc5ce828f05be1a24346824d1cde1dbc20184011f390cd6212833507fe19d45bf43ff884a01241ff86751a0d0ffe0e6806d019e00cc01d801f167e015c1ff86b70d2e399404043ff83ce033c01980f30ee61dbc135826707fa1004734433581e60cd40678425017602dc0248b59169e3a1c344824d0ede21d45be4335819e108c212803301e607341ff8b49066a015a5a4c3b919310ffe0678425006603cc01d83ff167e2e745a2c3b919512cfe0e681e7019e3b321ffc06d07fd1ace2118425006603cc024803b18ca322c3598b4900da031c33a8c5b07ff089c1ff8e8707fa404a359c6b30cea316a359c04918ca00cc01d828d044e1acc24283b9190e31c403983c320262e721ffc227051a01b40638e870d120934737904d02860ffc04f8274966713bc3224afb839a071c59f47a381222bec3d185df02ca10941178111008e01143e18195154a012468183b71a822c0e14787f495f71e8c048842515792a8e3a985768f47108c86c8045096e2c0a36bc3bb045d160631d84d18c860da2117c5df045e01140488423008e1344551842521b243aa268c049008a08bc2ef816515a204445cc8047076a0d7c5758337108908be117804501222a942688aee84df00dc03680f303ce32e406486990d2a1ae433c875504de0502117c7a3019e03440638091084a108c1178d2b16c61604636422f884602ec05484c700961e8c06783bd045d1ace054802107e602542588599057a1acc36b82548f47024421280490f462a946728d671d0e19d46584af9890213023d1c689049a024421285df0092011c3d18aa5181233940798f7f076a353a3d1c0450bbe0444023819301221094370ce131765024669083bb012112c6054802101260fc40e284b08b0302ec79c4455858e0202048c04b012231d422a83b918dd11562ef804b008e02445f280f30092318c0888af90f4602dc00e8b9d05be1a2474e824d1efe31f422a81c50b022d1457d9045037631ac1b7900e8b03177c57c8091009611540e281110f4601246318b9d0d221ad416f828f01a202a433e84d3857a0c2222ac04b008e2f9407981110f4601246318b9d0d1209347bf8c7d0d161b4c35786970066047c27880490096318c14780d1084602a4010801f190a134c1f883f518b211dc2cc8227010609545a282bd057e19f46358ffd03b50246552809118762be42ef81690846012c0248047096e33dc60b8d37173a11546c244b189e2047a22ac0f302d200cc19ac6890d160934357876f023e140c278854081232a9457c85df02d2033c05b80a900960124023801d038a07340e3833519ee305c5ba8c4903ce19f40dd82bd06de115404882cb1976347c743822705ca3bb222ac01d016e06ec1b780470096305c0248cf71a6e30fc5ce828f0dc21a246ba8e9d208a403468f43358bbe07340e28af902d2033c02580a90092011c5ef8335180e2fd4599867d057a0ee46008c3f173a0a3c1e4c6910d6a0c2219ac01d038a02dc2ef8af917be06ec0e6804b084602a4024833519c22d5c67e80930cfa0ee42428cd519ea01cc24683c9198a0de45e48c9719de0b843c643c987720b4c19dc5a90bdd0cd60f385df01e6071400e8af917be07340b480cf0066012c01d84b116d60ee45b28c3f173a0a3c3b686e10d121a2c19d833516e20934822876f16ba01c47988cbf0eaa135c22a8581079112c657c85df096230ee1dc8d20896312c40548c4a896330fc05b801d03ce06ec1b78169019e012c62084b11875310603880731a3a34d41bc828f0dc235ca61fc04b003a0b7c17582e51a62) (ReplayFast.packedGroup 6 0x26f287bc4190bb543ae03b80251e71437670581d51b96122286dc5671ad536ee6dd84ee933326641f683ef21b6280a4eac9f5117a275426a865a93a3193c32689d0a1b727b44f48e139c2638d286cc0b90569435e0ed81df043e0252866c37f070201e484d50cb80ee01e41c050b9a13600bc858c1af1e7142b60578568937b271471589bca1370c94193802ea123162c1214b5999922c246468b591a89410e06080af06293e9617882b497cb07541bf49999332137c0d9856117ca128c7d24e138966384a7d2c3ef180d26664cc83ef0ace3db41f384dd205e0e344d984531f4a200440285850cba410a826c3250b161912744c03f1d1141262598a4494d72234535865d1efd410e7f38f7ea0830e344e6501f8966292a4ccc3ed07de266425f8f6d203e40be1c689c2a03f0e344d984531b26404e25989b09ff715fc3098ffb20853bb60938eeca01f0e7c18f836917920dac0ac500d8b1616148634fe7864e19127e2c4a90831266603d899909461e8c2b68e21817a080c7104fc193323efe1c689b69f4b39644e4499997ca266278dc2991e353e8622284c69f3b081c0ed4f7f805e0c945534e8b9fee0e7c7454f6d871a272a7a5c19f1cc926661f78911879a11ca47fc8ff133224427a3c65f0b22191279fca8906f93c7e31f863b1e3d3ce61c1837f05f60ad2798c4b30ae53c9e18f90969e3f09f42f04f1b87260e0278bc64106f92cd659a891492070e3c48149419e16250277dc65d0c893be632f8aa68f331d143cc855119eb33d471b4e83a05e424a72cce831cb23b3247dc38f11f509be020826e91ff0e341c788fe9ddb08740f04ee3822e13d24e0c9c1071a27e2766c6130ca219b2760c38d13893ad618c822e9b87092c6e14909931e0e44484490d872224323adc75b0efd39467df85aa8e731ce47084d379ca211740d98bf90aba190c1bf82fb090a0ad40ee8d37003e424269bc08b03ba34dc0ef4e8b95122f22481c38d12053a1e1ec90b09d0715fc30985f69cd70e3447c48fb871a23ea732c31f073e0dfa4ccc3911331398631d855c9ca313b40dc855c9c8719742eb4e3f863e402270bc3d3094211ba6fbc64306fd37161be81fb0379361605784749aef19742f04d7580f6138428083cd024a00ba6b9ccc51b6d1d8e03d8fc08eb31d8c3ac909290e702444394d65843a3fca68fc0bd017e347a6acc7431f89310e621866a9aab0e4c19e4d4d86320cba25ec4bd018534c60108d309a83139c0174d3b822e390a69bc21b025934d60d581dc9a6302ec23a4d2b8afe192c1174d29a146154a690c241046616aa68fc2bb005a11d264bcc970f31347631f86390a5934461b18d0583f204140de4d038c6a13d267ec0eb098d33e61c7892c99ef12943134cf58726067c1bf4cef871e24da66cc613149133563098a62998b184c4ff4cbf899e15343248fa4997b00bc1938cbb89d2191237fc4cf1f421bfc2794cb986fe32be1c9879299533f7c3c04ca78afa3c2a652ce4109f12d5e5ab819a9933007c05c82ba98c70c4c16c44c9899219aa4f1cc6313c5325e3c18e34990f0dac1af481181222042640cfbb0e6a1d8427986310bf931f60cb844103252196048886498eb08e417c82ba98e31ce47f54c6f93ca0e2c4894c6d81fe04ba635c23304bd31961c787d292330e1c1c7891898c70e3c75a4c5b85fa189a62cc38f0fa1312e4ef838b1219278e4f1838b1221312632a8e3e988f07b4735445581aa1152620c0d321ad30fe03690b88f1f034c3c74039807232ba61dc041197d30de24b9048984b0bd48204c1f83ee15ba14dc2e705350c3e06a830e8f0b124c3c2477b85d21dea3bcc0310ef12dd611d8b748f4707f43d14c19806e32e23b9c03f0ee51d9e06387668da716ec3694c1785f23712603c3cd08dd300e2d98250980306cc2af4bf983662fd62ae864307052fbe2558ae385fa030a565cae315960a3c6534ae385160a345714b5985222d625f3c4a70a2a3e625f2c1b3155d2f7e118828090070e344014bc9863e0d825d9c24f0b392e7629e853496ff0bcc1434b7d8052097a5bac34505092dc6118828496d719042ee4b6581a209425b1c64306c92d76730805896b305a40198f1a96af05747a5819c969f0afc78b4b4b894a0bf4301862484a33bec1284b4989562d16101856c967f08ac8564b3b9ac235c42fa8d1a966b0e3c1c8899c95f72bec5a58c36960b2e1c5784aff8cbe16142eb4ae587060b247054ad7961630646c64ac382323fa2476c03111d92afe06d809295630b242d48e30955f137c2ae4aad83fa3f9a553c64507a22a962c8802e8d5b19243564aa387963cf254fc38307512a362df90c4951308e470b48ed818e407c02b487599b20a3c65247a389462aba37ac59308c6181a311c6230dea23cc12788fa8deb091c125890c8c472394476825311cd188631080c10c451b8615582d28da718e431f8e450bbf0bcc14144b79db6069a12ac64b0af6426c333422f9532199a0b6c5b321950246023804502da08bc0488255096e0eec54f44b7884602ec05484c7084a011c1dd8be684ab011c0b6822f0122177c2118049096e00cc212816904aa11dc36990d917f22cd41dc8cb919f2300a369c255084602ec05484c708ee05a42128047017602dc0248bf9090a0ee460f8c0309260f0c5ce86890e1a115c2a5856d1849)) (q (ReplayFast.packedGroup 6 0x1e043bf87611b6a3e8c78d8e368c6f0cd4156831f0c86285431b838d136a15f43248f0b13423ad426a89488c6f0ab43218a15066a15f418f831713a218dc4c989911312135454c4637855a190c50a8637063e0cd44ea89c113ae26fc4dc49d593a2267c4ac4637855a190c50a8335063e0c5c2be89fb13a227044f989d713ee26e40cf84cf043a076c31b811118e117de2fb90a30aa126fe0cf81271d6525362c78aa4917b06cc1bf47598cba2a9a156c759055a0cd445e838d0c9219a44fa86311e16253245ec759066a15f43248f0b10470e344a74759855a0cd44df89d50eb222f471489f11c6a208626789f48eb3192441088231c6a1dfc3c487831b6a1d4c3cc8e370cda15d42b9848d05de084410586ab0e161d624fac7810efe1d0c6da8cf50a9d27564fa89d5043a38d44fc878113e21d0c09390071c5527e66548e3493ab27d4326866913ea1e043bf87430e7638ac7a589d4937f26fc4cd49c19c8227da4dfc3350c92252a4dcc9f7117e1354858499f8afa370a4a5c57d1b86256a156c99f055a27044dc899f055a252c19a49b9933e0ab419a899313f225641258dc0933f0cd44cf90dd13f626d64e0894b8c9215f4785838d1295267e19a902f197227ec4cf8ff71cca2a240d5900f0cbe27041c69087137d267e4e0857d071a26d44cf89b9099a3ad2843c6130d5932e619a81b31971325e64b8ea89c17421c3bf42ada1d606cc7058f3907062a2415650dd89be285286cc5391f9d1d6612a861a855b06cc1c18241005a0dfc1d1902d09ca158c2b082ad1c3a11ba2fcc7590bf137066e0866aa173036417186f09d6b193c75a4a99953236c26c2cd850ae937066e0859ea16336c432d873b0efd419e14c85fc9e7f0c7c79f8bc8a083194c26a902b0ce140be01490b09dcb01ec7725007833e076a7f3c62f0a9d17e62be85f89f83184c4e44a1583663f0c2b08a150dfd271e1c689c6915b092c4564faf84da16d27d3c16f02ea076a25ec4a51d0e11d225dc4bb09793e9601684ee88f7114c23d4f9b87ae10827bfc5310a66129c2b64ec1825a076a728c301216d390e057856e9c8319347d34e23895615a2710c4e70c891d163b08db51ff51cde3a287371d8536ee2598a4093332a24343c34906f911760c78fae803736ec5018999003636ec0d9845d0c921a1c5008e371d9a2a841c98e2113fd36ee6dd90409c430e041bf86111512190c31e85e11c2e15826ddc9990366399400d838d139611744d089b30c9e19a43bf87891b6a1d4c7178aa11d9a15cc1c98611139212cc1c0837f13622a2431e85e30bb12d66251846e93332d644fd8b591332280a582c5851609266600d8b59140226646dcc41713d936160cf8f9c9afb045c3bb4b5996b241026acce431a6f0c041404d3184663e924dec649137932061b58fcc97cb178c582c4131c8527162298d590a9926f67208ec2933326644f94865805a0fc22e1c585200d105e2298cbe80370fac00d8335a082280a00dc9c508ba170c79583e50b5617b419a865d082e132c62189c508ba3cac1f285ab0bda006c19a44179fce26f200dc01b076a0e8c1d083930cba170c22e899910ca3e6c84d841707062a246dc49c5836626644e28a03160a27ca4e2c1b3033e26645f28a671d82133c4e24be583662d665ac86490cd21e0439a8ec3205d2d664cc8fbe960b38d43c087351d8627ea4e2c4f30e660e34340854f138929ae192837c8ea30c64327833c88bb19042c58f3880370dfc1c0801b064a436219ac335036626643a88a150ade02d405d845d094e12ac2b083e507d618ec31f864309da00bc1c18a891a4217842f64a15816238823a8cd3718011bfe251856e8b8701d403d80a7016a419a19ac99907d615043a885c3066a0e7c1d78a14866b0fac1f2899900361bfc1be8381064a0c9c84d81d51bea02a469884c7066928561f28b05142a0074022804714d528561f28b05142a01dc05880b3016a3e6a50ac3eb07ca1bfc84d90b9070600a47ff812d1ca2066c86e8d8500c9170e3a8899907d615041f290810b861bfc86d83af1022236a3a8c56713320fac2a083e5038a16a46648b591ad60ebc1dc801b142a35143a88d090de618f45f28b8096b3159c0e28bd721b60eec1d783b903c235f48528b588ea3168c3a8401b80ee006c8664b05843a0ed40e8812d003a4332535c19b0259170e2e1856713320fac2a08da68dff348486c45c3a10243e42b383eb07ca26642d185a90dfe0eec1d781db03c228540d5808b1fc6121c535863d0cc616f42e1837d095a0ab486c4a6b8b4626643a8ca6b0bd91bfe2d1908121f226641f5854107ca43fc3a88207076a17b4535863d0c8e0dfc1be819f035e074c14c86fe94d729ac85c801d09de26f2535c02909de413250ac0491512236e84d837c8ea326641f585a90b4642042b3854107ca076c6dd81e1035606bc7ff808b1fc6121c8648b0511b626f431e85bd0b8617142568751055b007c12182ad018526f68268f7f1bea012402580b90c4e178246dc663209a1d463e090b88dff0fac4cc854121f243fc84086ff091212bc2bb874f0ea21d0c3c1866513791bfe4cc83e509de43e42b3844f1f823db437f8c8114d6236c7118a14a1ff08740ed8fff032d43e61f583e5063e39947fb90eb035606bc544900f0cbe43642f68d20a1b3436485c49bd871a) (ReplayFast.packedGroup 6 0x15b43e0880b105e1f4439987ae8fa3191c31e8047008a00747018793040e0e4c1cb819510fa20323e0c0bb016e16c4814856d113a1f443e0487d917a04ba3e0c7c110fa191c31e8047008a00740ca8111025e32943c98387072622f4426487d840e191c70147d1913a16c43238047008a00740b08733825a19a48818a9a8b63197433086470a2e1f4444b882f10920c6443f804b00920074439853d0f8604b45da85b1111a40b45a645b1822e35f42678bb7179e16c439947d18a2e197433086470c7a02e405b80490fa2202c40a881f0cd220443c0853d0e6a21f48bd83a9101a0e5c3f0836d1fdd45ee8168821103121f640a909f09f11f463238669012219843e8917b111221f429e886e90fb1e0439a887d1afa1f028bdc517205a0e1c42d47d1871e00740978091016e02a43e8853d04461eac1b68b98a2f3066c0cc821d025d43ce29c90f2a2ef0124674517582ca058c5625173863e3eaa8b8cfb105563c5a8b7c5d31ed9115601b84549883123c620516d82c645b201cc0cb00710cee21d833a8f4f01043d346f7807e1bda7c5c1e91f152eee01f8bbaa2db079c56046df8dbe1a3c02b800704e93e1e0b38c41084a37ec3b78015000a3e1a8b5c3130622030a8b4c7570b41459e0758ea2a2cb0bdc81f5163978a2bc40b28c0aa2c30b6416b83110575457e16483ab0701318e0448c62a2bb12b46bb8566a2b702f405f8626a2b3182460b85e08de734b46598b6d0de6339a8abd1230629455603b807b0ac1454e0a98533221a14c28a8c15306c9453e7d1902ea29b05241b2514b8c7618f408751498c7a3dfa8a3c0db012945163b18560a28702ac10d8b66a28316ac2c483f0a27f1984299513d8c8218e41b1513b8ba2191289cc55b0ac23e140fe80c2a26f197c2ee4ca38cbe138465144e389be138c723513589662bba899c58b04b216aa690cd21057544c60f88e46a25f0784896c1dd01fe04b2895c3231c8d43e675c90f8a25300bc0d790cc9c4301dc72380b7005d344e0d7810e97c719847104b8799962c2c1468d0a8e6f1cdc7b84abb86a2191254acb8715762f8c54a4cbb8cba32ea64fc07700f20e0a5b3ce4703b92d7e101837e96a32d446898b67058a32aa5a8cb51057e0b1c5af4b5196a20b0c64f51279f464252892c49d0add27c60d889f0a12b139484a50f7904e43da891c2f105ee1822890c2f10565447e0fc815897d307e40828156971707ec7234aa98052096a54dcaa9173e2a6c0b38b8a958303cc0a14aa995822aa40b48be89583058c0b28ac0a23b0bec15d511b87b211b288cc36506c207fc0ac4a198ce238bc50c511795e234b41478ce6a15b02ac8565115a1de40a2889c14f1b863f4c888c2ff05051bfe37f8560a21f0c0c315510d894e106a885cc8f1616351c615876d1a1544160d481db03e6043a880ce4703b543fe2358fc89cff39fc1af50f9805e438627681b121c243ae5ac8560a1c3156c2ae846f036237d286ec0c3216315940d6855c930316cc4c050a38cbe328e7d1864495bf079c7404ac795be2b1c6518c949b470d946c7c1090c892c366c78b0d1b45421e28785171be540be3308cbaa057161c3068ecf0b553e8e1908fa29feb0d1c3224fd78a3e3ad6289864495bf3ad456f4fa3864600ba7b6c30105053d866928d7f06e6314a619c04118653d5625985769e97339c659828d15e13c6e2b382150add3ad6148828b15a108560d6821503b53ace5798d2f1c770a3c6754e1b8cc213a41918644944b138401781250a0127ae512838713d5081610a82049b87198471d4cf5811e122265cc14f06bd32a6321836098e315247eb85409433194450c4adf99a6328c56f4bf586520f42552c1551fa92a6608081030c8929a6280818f03c129761c38856947b0e1c5134a15811207724f8c4ed0ab927561c38a3c92d30e1c4b445b18b6219ea4e8c9ed138312cc4f449898b0e0aac304860d00f6252c4c481b317ea0e044dacdeb137e22724c4c9b50556161c3068609094a252c4c4863d00f6023c7a7846305ae426c6e985a921c126fe30886ac93730e847aa49b58556267e2c3860d0c12129485d499383560e024c4c07b07060df40d581b30742030c010846d12b30ecc7a7494b81120c4c16a494985e20c524a3cf0b12e525061c689e8904f19742ec48058a663d8429648018bde35b23ffc1b30ac118de16388ec8c2f0f2c20e44db899e1334534439989aa386a19ac65309aa40ac336422f899e135452e401b803608bc156c9c713f908be1178f6d140208be156831f064e0c9419a8949045e0e641c689a10afa19240e2836f1d6a19a43c0877f0f121d0c3b08db50ea63ea44e184db1fea2a8471b85750ae6185c0f480d7100a20043ff86a30d86068c2a8845312ae26ca1ccc22f12920cd4156831f071a25042be86491e163ad44a384cf138508be156831f066a18dc4a4822f064e0c9418b894b13121924714857d038a0dbc4fd8e350f021dfc3c487430eea36d43a98829105a22fc415882709b638dc7fa8575073207a410880a51cea068c2a8845313da255e1f1802e845f252419a82ad062e266c2be8649133e25644ab84cf045d264617780f51da5252619a82ad0c8606cc2b0844f1291254e18f89d6928315f43248940929319244a4866892970ab419a831f129619244cf895292970cd4327894a9293)))) (q (q (q (ReplayFast.packedGroup 6 0x12c0248047008a362c6848c2916122f5c3568793100e125c20580f303de059438b8dfb028500660c080bb016e15bc443804b0092011c022803b0ca643c46c58d0918522f5c3d480330a0a059407987c3032a081c105887f1fc222342ba874f0e9a1d0c6da822d1b5a38ac75483c300323b12105c5751fba1d3a0d0c1b31bed060608880bb016e15bc0248047003a007c0d0812f025a07140b0820b21e234246148d6b0302024464680cf073220cc1758cb7179a3514664825b057a0b3c3bc8b8087331e4c7f4887e841700740d0812d025e02ec05b856f008e011444387c5043a20ec1b5819a834302ec05b856f0042068440b888704161e4a138c7fb19d1082e10588331075082e02480470f260e4c1b4831f0fa9068613880bb016e15bc0d0820b017602dc2b790f10092011c6b585b10f8634246148167191a0edc5818d44841706841c78653009234240238c290096362c28287fd034202dc00e820b025206f40b08c5103d603ec73986b70d863dba105c653009234240238c290096362c28287fd21e2049c19e8167019e079c3dd86530f260bac105433d8ca6380a0d0d0f10ca60124023882f103213546848c290ffa202c0d087c7024e1ebc0b38e028343206405b801d038a06f462881a11cca2032138c0bb016e15bc0258049008e007426f855d04e2194c878833d105e362c6848c290a0a1ff4405839910fa04a21ccc0471852389c0e883990f5d0cf687884df0aba0084023833d071e1f7c71381d118521f0c1ccc16719190cf68788653009601240238d8b1a1230a428287fd071e012426f855d016e011c00e833d1c4e06ec3e5831f195e0da219ec047185200740948fc303a232340b390a084e3137c40b83870679095629f8872841719a43c487530efe1cec3c0874309aa39046d685730a1601bc2468e88826b03cc26c850a804300842ed80bb04aa02dc2b78811113a191c01d81350f4a20543dc85470cd21e4c356878905de1d4c2ba85730416084424880a50d561c1c38d827106620e1c1ce42718846198c2d6840b06da43a209ac64704e236cc3c986ad0efe0bbc39d87bd0cbe1efc1cc81348f7f011c44b883c8f7b1e4c35682ef0c8e198c1988889026b36cc3c487531c7a1dfc39d84d51c82142c09a83871da509c631e87bb04e2197c3de86470c7219a435687810c22184c3a187bf1b5a1cce227860684e31ec43c98e4107260e5c0cf837f0f6500862ed80bb04aa02dc2b7889d0c8e008413885410cd21dfc6da843f0e6509c60238045003a1f14138836b22f109c641c8857107500860b080bb016e15bc31d80a90096012402380450076008400e8845106e108c29f83e91a1230a45848d8b1c4e11b404981bd1b2e2e0462880730786124c01880c703d601643448711049a1d5420482711ce520de05d80b70ade191c0248047008a024433486ad0f2621a43c0877f0f120bbc1c984d51c821d0c39d87531096304c6d6850b0a1215cc33188370b5a0cdc3c78ada908b205429f809110cd205602580491a12362c40388810cbe20ec3e2c8330f25176e42688550176095405b856f102222743e285db016e011c022801d01221e4c42281bb043a049c40a48458c763f0c42288330a7e3162419c049008e342419b8c288bb7227412a87c50cc621343c988330726176a419c255017602dc2b7804710660e5c42887b3112f0db483f4833912e20ca2edc0bb04aa02dc2b7863b0ab618f40258049004200741be8fc3025214042a3843f07d2176c42dc60308dd1f1605d8255016e15bc31d884d0ab62154408889d0c72008400e887d0d5a184442d8fc3025214042a383e908de3ec43e2485b90b6225e1c3881090fb02dc0238045003a0dac425839f037608740938192909b215405d8255016e15bc408889d008e011400e887d0cbe225c1b5884b07260e7c0dd821d03260e1c08888511fd2213244bc04b0092011c022801d025a150c6848c291612362c5eb8165100e1ef243ec63b10fa20e43c98397109a3f0c632487d8c76215c41d8793072e0cf619e885090af191c569866890ab02ec12a80b70ade3982425c049008e321a3e2c38d071e1f123e6c387071e1f3240fc04b008a2bf42d98b0e902b065429f884a8fab0e1c428433d9f861f5218ec31d0679204644e8255017602dc0258049008e01142b7881118362bf467d88150f5e43a40b38c830fc20edc1478d38902b01240258cfb008e306c3c98d5b066e0dac405481184aa205c05d80b70ade227402488151a12343421f8810903b059c2ba48158c8e201c40f865f10161ff42668505102a011c614880b0f261fec408853f06d9201e2d986ac8ffb1e4c19b8e0b1b651fee023833718191f660238045022204640c9821d0fbd1f5e08c811b0f83033c1098e9900b11cce323804b0092011c338866d072618442ed8c870cc516c60938b4c84ab16c412a882f0c7a18ec05d80b7004221cc29c83e9205215b41c68807070e0e3c43087c10fbd09562d8865d0c7a18ec05d80b700421ccc048825510da14e41f490290ada0e343fe8387071e215c3e087d884ab16c432e873304aa1f46048886e84ab02ec05b853907d240a42b683ed04aa18f431d80bb00420e1c1c6838f10aa1fec3eb87c183661ffc1c182ab08dd1cce40f881107da095440e45b18cc2191c05d80b7008e011400e85b12052) (ReplayFast.packedGroup 6 0x229e453892b022e243a59ec6410c022a7a57dc56d193a030a412c10b0375206e1fa802d04c1204e26e8efa8f9f01dc1b5915f0f9d1f2640d87c9102620942298b3c90e72bec4394b3d80f601d403b8b47172a30d40e68b3c972b01ec03a8077168e2e5269cc2e70ded34a631e86410bad34267a8860a96d718f45b54d0180f201dc7ab4cfb80f601e43064c9d80f601dc64e855e999313fc1fa4ca98e36220264ec07b016a02c403b8f14991b048c0a5853b0331207e01584eb0ac2207c2ad4c87843a049c7f94c8398ce0a9c46d4c67805e06e48664c658b0e00ac15583271f623d241c184a5037211b262dc07900f63d2262cc2ab0dc2314616b80df012530f682e86d30c1130c622f8606985b155c6f24c1b83663992241c48301c2130e24c84c298270aac7fb4c0d802e09d2601c1ef1581300607482d88bf7197c1b445f78bee114c2fd86311a5117de22985f6904f209c6bb84130bdd2fee2c6860897eb0aac158825c8cb319647d74bd199d6303c19b8d52979f182440685e0976f14546f84b9f87b2155423a4b9786c20d940ff8da3212e0562556c561155a156a5c0cfdf1f752d9632285e11c8a2d925bac2a707052d9617f835305012d7e071822296bb453c0174b4d89564592342c46518010c761cb864f063a1a1471a4b438956128c7c64b3983fa2d7a587cfa31df12ba6272911a863b09b418e4acf961e2ba45674b0f961e0a3c1468cac961f32741488cdc960707ac6164afd8a2642da56dc83b05220f22569c4dd158719840a7853294bb193470a49518bce3522436c4d520e9215e255885690d72544435886c88031b74200497f80f20bf48b34951839a21b244bc63b19512236038806f1879222611883592031221e24b8c02910b031c02d488183d2035c355487f85fa0aea43eccb51a5e0a2c67546819b6a1a047f3866c90f734046c085b31b3921e63138f450c5121ce5958b9703922e7a436cb43038e2ce2435c1cb186121a64bf895d04a6254241dc0351075219e01a805890af0c0c31346df851e1b7a42ac02707e521460188080909b03ec0a1484ba0ae0aca422c1fb06f23dea420cbd5084a2f4241fc4a3217520f62dd864490770a4402b48398786124c204483780620162419c499180d20be1c389ac903f07f40dd481d840205723d5cb990f55206658f8b190dce2c7240bc02b07e52056016802b17e9204624882c72171111e0738446901b08e417c828090172f7c0568e6c8ffb041488f47fb89420f4c21047e98022005c6fc47df887e17b23ecc3cd16b115ce24885728faf11942b047d586020a1a3e5c55d0ac2128c1e689b921991a0e7838260899b133434184f48c97192c309866c8f8b18fc2ae856107b62d623e0c4a308d91efe321863d0a611ef610c87b9874e0efa3cdc75d0f351ea6235855a8f4b13a4299479f86d608741df474d824e38a478d473d8b663572352c2df16c919fe3ab87350b420cb427b433f8caa0cfc71745db855e0a8c00d45b181b212e2285c1d50379142601e86a489b3171c7b3440b96ea10847cd802d069e0a121ccc0e7008a080c33f427180f20be4061426b89260f0c203426788523d0a12ac0f503ca0692120c2b705660904303422d98323e4c3b9420b8c06316a0c0c5870c1104f667383371aa100ee068805a803320a401080190076221409e81811b66024435686110415060609e8021007622140c08db30efe36d405b804b0092011c00e836d201e3aa435683930c220da432085e114b904f609e8021003200ec4428181017602dc2b782550a8e0db46d987890ea61dfc39d8db50c9a012c02480471d521ab41c9861105de18641b48317045a16cc6d5881f1836142422281ef09b2361c069881d0f3e1bda12ac181017602dc2b781610312063c4df80910092011c02286ad04ce2fec6338adb04aa2eda133c04b008e16cc40f8c8318362f3c12ac0cf0ee600cc5ae413d8042006401d8885030236cc3bf8db50122193405d80b70ade012c02383191d521ab4308813d041608b419b85b3183508b60258049008e33ec5fd85af0a0a19ea105c64d00960124569820b0fd221b42f085850af23c2c435420b8096012429f87eb10f617842c285791e1621e20c0cdb30efe36d405d80b70ade060405d80b70ade36cc3bf8db50c9a012c02480471d521ab46ad8ce907261844403835f108217842c28579107e3c2c4af4181809209c4754413f8b1a3ec208dd1031c6900ee443803b017602dc2b78021105e046c09f8849176a02dc024801d201d04fe0b0813d86620db208dc047023641fc424411b905e0124023813c8077006405d80b70ade008402480470f8600ec0c4882f0236212409ec365063e2ed208dc189022208b47f48267066e45da01dc7c3003202ec05b856f030220bc439853f10fe082c13387a90122012c024804500760dac42487f5027e046c19b8adb0fae2eda08dc13d063213345618fe902360952133c4cd0ca6142c7ee873c84ab04fc3e08afd15b604fc329833704d6099c7548e9b0f2e035c2478775078e39a20c0c7c30032011c0228193040e20bc0c0822d84aa21fa0c0c5750e9e1cd43ec8fea8033060405d80b70ade012c02480470032192471a877f1b6a0e6475490f11b1634246148bd710660bac282880701e607bc0b28141045a3cea1ccc019030202ec05b856f0122)) (q (ReplayFast.packedGroup 6 0x250a174ca870816033c0b382e9166245f4118823916322c7401a80570d121a4412686b508623034591443183c607ec433901702850ba6543843105d200d482dd17716310ba60b3840b05d2033c0f1918700ae003482d5187886a00f420581e3019e0ba476e8e79162a0bbc0fd8b229ebb0dac0cb440b8156461c5898f5d0816462e6c58e6c9ebb02ac0b08f5d231339b45434f5da30e2c4c05e843516622c847ae834d17bd461e8c28a870816059c8bc5185965e02ac6ea5183892e2cc2205c40b22ff2c4c1008b2c88172cb410181f708162c5a8bec0bd1fdf3fbc1414c0d969e30327aecb19052230365978f5d163d10d65959179165e058405e816716262c8421a8b1b069a0a1c0ad82810b8a144c7224435817e05848be8b2f02ce2c4c8bf8b25019e078c01e81ff16460bbc0fc8b1500de3a3c36e8715086a30342819181887e151a606cc37081a0154606517f8a3a3e6221ac5ad0b6610d4592517d965610c624b8491092a2c945968b29164e10c45db5179962e1e360fb8b2c85d30cc44068b1d05d201c405e828104622c6414380ab16421e34736819116551e36543878d165e125c2e38b2488172a1c05e840b06622f7c5908b1905220ee458f440b965e2a1c0678b23017e02f48bb8b1905222c7c5908f5d166245e459285c70506102c8bdcd7716593d7605585c11eba417416b517983c60bbc24b8b2d03fa2c5480b806f0ded45de597916f8462402a8b3c80d00e22c727abc33105013a260698508827708e458e807104622c64589916705fe2cb41018503044a16b402688671662125c7448f57164e04ec594902701da2c5c58f82910f193d5e13e823904760bfc10190ad0aae2a7a744cb1916262cac5968225004a007c061849d09462ca4593813b150e3a24736413b8786010c01a8ee90f1e1c4c09d867690cf3fbc11c8b1d04622c642818025003e2cb42558deb0406219c60f8f5701dd459e11c8b1d04622c64012801f05d22cc48af8deb165945962548420a2bf0ba459882dd163e3fbc433514f83fe057a88fc80d1639440e3b480e51cda019463e80e506d639b20adc2810052056a878c0e91e1143b602483570c8a0f4408484e109dd43a61e1840895f3108c57c5053818202f482950b9965a145459550a183de00fc19b90a11d1e3a5436e801304f14286006800f21d941d617f8e97163541b616d82f305ea2c6c591822b066e1aee13c86bb2169414e2b78b2c9b1f041c6c7486781ca2a1c0748b1701da2ca406280ad20a62c6c433906d0505219e06280e5150e03a458b9053163602b44338b2520ea0a0a433c0e9162e0394543816703ce01c401e80ed165203142128867165a1a2434687551ede0ba4591907f8e1e2cc283ac0c501ca2a1c0748b1720a62c6c11d823d005a02bc2108511165541b6246848f164e2c945968d770ff5414e0b381e7051a2e4c816cde5164140a60b0816702ae2c4a810c2dd057e2b6a80ccec51b5e3fbe2e08b2e9fd710cc5974f378406180c79b4fe99e0e2c7a7f3cb211cee2c627efcbe716553f7624c8af89f77004c13a4faf808a03940614f9b86de07140dd4f9383d20b843aa4f6f80e20b9c7474f57893e15ba76cc1771db13d361e8802e9e8b12ac3134f438402056279dce891e810c2e58f829101b20b8c82e830b1e3b0afc58e4f1b81c6409c5438ee7052200d477c4f0787562c821ccc39916593be6069805a9dcf109476dca870ed3377c595474b9d2e2c6c11880d90ed21c543a5849700860b042d6905d20a22c7417f9053164607bc589828507830d3459042c1884a1dac77482c1164e0f045964ed397be2c625cfc4a3173d3b161a48b209d6f2c942178064982301c46084e9b83c6079c5968b13093a14642b74e99851e2cbc5438e97089311245944e97965e20cc5438b211b0e2caa744c191164120ce06c82ed051e1094443472f890220ca1ccc493091e2c9c594807b07311cb608490a28e3f0eb459043f78e1e2c8c0f687a316290f06247872f0ed21c7c38a872d081216c41e0801708ee0fda397c4a300f601240f182e3091e186c2f88e8908121c5439785b108ee2d643d1802b162a07b40f281eb16462c5c58982ff06b2030c11081569d130f046f78557162a07b40f28b23076a2c5a1fbcb2f05c6123c41f8b590aae15542f88b1507ee07b40f58b1916462c4c7448b1b0b660a2c30d8f4d04e93a261ac870b9c162c82160c3c3164e00441e08b2f05c6036424780430d561aa4773870b0dde11dc160861b0b5a16cc58d8b2d107e15541fb8b1920021d7e82e8b1c8e4f0a4458c42c187860f1c00880d9091e010c23e87270ebe17f4160830c9cd307fc730ce2702ba38ae28c8b2a9c4f37dc5904b3d86062cf48874e0b9c162c5c78e8105162a07b41d68b229c17079458a8be91bef05f45954de587562c8a6d5c3b7162d36767c08b2e9b2f14745954d8b82f22c826c3c191089535f685a8edb20412a362de906c90d710b454648318112078228dc86b1061144628d85110c8935de29085271c89356e0678e9691f33e8c7e948b58cc214c2451c8a3116a23e408b88f2916b044c08a898e914722d44518119116505160b381449aa312a48b785d3005a10826a4c0f30ded34e60388d389a8b3adc25c4c35a0ba416416b4b959d022eec00a8406968f32d4675828d15e524ae1c181fb06f9) (ReplayFast.packedGroup 6 0x36745438b21165e11242dc8b2488932c6c02084970d4605d60678daa80a710dc36d833304ce2c7c1798b1b0082041458a82f516460bc458e83730456041c1c2833900de189c70286a308922c942d9816d1b3a2c8454380cf00a62c5c0ba88c288930ccc1338b1f05e62c6c0208339020a2c540378627086e3814351840b165203040158feb083510de0828b150666099c58f82f516460bc458e837305e62c6c11583390182189c078802b0dd21b0c14f81a70be217d4210c54b08ea2c9a133c267163600a40838109165e2c841a682850b8a20f2133c333015a099c1478e991d6e2a1a133c26716590f0674b843684cf0f0424884971652099c59243c1808210d419c8333020a2c540378109020e189c01586a90d6a396c1e08b2308422a1c3b4830f162d10de2248b2e88430ce40828b1500de189c19980c10056056c2108b250b661e541988e60884314a421084190b5a108c35043c181820bec58e822b02da0f045924339866603040568105162a0424083862700560074011809903ca07b45968b17164637ac3b48c2505fe2cc45438b1f16360a3c1e08b25110e20cc21184c716510cce084810700560ce41998b25165a0f0629484210b722cba199cc37166210dc011801d02b60ce406180c506662c8c1e08b1b020a2c5431385b3092e2fd458b81e50f222cb25fac0c50ed2409c7738887150d1e460378795066239a221bc33906662c8c1e08b1b0212041c0158b2f17ea2c943c8843711c12fd61998b2307822c6c61b8bf5166130de19c8b2f0212041c546862891c32a1c1478fe88ddb129c59643398dda102c19c46ed86662c8c3768b210696382a376c48b06662c8c1e08b1b0082041458a806f0c4e1aa47478e5b0e2a45fc59886ed094212645928b290b66238400b816d17eb3a647f448e1891602bc204876b08462a1c6c580688ddb041458a806f0c4e122c1e08b1b008245fc5988e8f0e2a02bc1998b23164e2cb4253849d164a2ca42d983c31dd2102454384231cd205240344333866645fc1998109020e1bb440eca8d165d1bb631483328cf714a48b243c7803a008c0ad80c50816030c24f8b2886670074011815b06660f16062840b01860ce6594849d16590cce5988105162a07b41e08b1b008201bc31386ed1c0a1aa47478e5b0e2a2074281814b1b2e2c942d98c37081a108c00b83c7078a37e413c83390666019c33d8a870efe015433288e0903b2cb4702802b1ed22c945908bf51bee20725fac3c1163616cc0208105162a01bc31381ed0d52396c1c98109020e00a41988351167e09e43ca8645163a089c74c90cf16322c7c2c38bf5207538160838105092e12545968b25164e38243fd46ed9662056c2d68f3d0cba197c0ae86ed165a219e5a1815b0add1bb60828b1503da0e4c1e08b1b0082041c313802910ce2c7411583730dda0a6c14f8b21057a17d40bc8b27150e3814608828d15522c6279ecb31020a2c540f6839307822c6c020806f0212041c31380f1005600a4322858d10ce2c7411583730dda0a7c2fa8b271c0a029473a81a70a9637bc5964e05820e0414015801d0046056c2458491092e11bc5968b29164a12ec7048f3c8ddb01bc31380f10dda1ba473a86a3034e125c24a854b164a3814593486786fe0aea1e0c3c110cd17562e685d50c89463632e8645230f16ec5974fef80520a0a433c0290501189e31382db00520a043138fef16620bbc433513b864604141ac837e9fdf189c16d80291fdd3cde2e5913a8c4f0b6c58d82ed1662461c3138b1b05ca2c741758b23231a0de40158023003a426c8c382ed166200a40ad8601165a15c42748cbd0a56043a2b8cf3709da15c28c6cb1b05be2c7c0ad802305b6461c1758b23003a030c1728b1d00520c4c70c518796360bb48c2cb3122ff12ac596517d87562c7a8bdc3ad162d440e8bd802d083a40b62168b2e9e8f03b42634f1f866e40b26a8c3211e3e3d1a3b8c491092e12545948b25164e01ec3b8400d83de1a3401f840b1ede2c7434487110266003400a875505d60b8458d8b1f1aa22a1c82e85ad0ba61dac5924d51a20620323afc1ef007e102c0b391790da61a243468711049a05140a08503001a00548bb8b311aa22c94247876b1ede16b43af46d388160f4402c8423084a2c945978b2b0da6171c288841ca2f307bc01f840b00060024002803502822c6435f86b920b21c6c2d6876b164a174c598917789220bbc7474fa1892e16cc204403b851e00ea55dc32302122aea751c2f71d452eee5dd84069db72c8c1d78b20981b396c59f415b82b62c945958be716591e36248848d16622c9c1e9886b165d102e06980d70815056e8bf8c0d1652123c0ad8b1b03c62cac3c68b1701ae2cb410181fd16462c5480b82eb066e01bc37b816102ce2a1c22080ab00d1303659780bf01563e845954b4f817e02ac2634afda0ae0aea21ac0d501a2102e76d8b1685d3034441d415b82b64614543415b85d202f42058161086a2cac5988b21069a0a1c0ad85d115f9102e60682e903e62c5c06781f9162a07fc591840b015602f402b86890d223a7435a9177050220341128231163a2c645a7829b163e0af418a517787820ba2606c2e9017a02dc0588035163208c414182810cbe0d5c0a88f4c85d3461417448679d8a2c8a174cb1322f20ba45954431963a2c6458f82d1057e))) (q (q (ReplayFast.packedGroup 6 0x13e0b0829f1636014c589803f01e209a433b804f1e822a1a00bc0531626189c07886f702c200fc74786dd0e2a0a7c58d8437164a1e5413c8017165e102402a86db88962a1a350c277053e2c6c596816d162a10dc5928053162600fc31380f1003a16cc1e38e8f0dee1e5438a86dd02c23a6413c8b1f002e3c342048b29084a381c54343c7965a05b458a801d0046056c0398b270946155c85680c284ef2cb40b68b1502b6030413b8073078e2c9a13bc6a1163e02b414f8b1b00a62c4c01f862701e23a3c37b86dd02c209dc59882fd163a394c147918884ef10dc59286270b663a6413b46a1853e2c6c21b8b2500a62c4c01f862705ee0bc45988b1d0b6601c472b8b3e853f0a7c350816d162a0434085918d20a50a7e59686a105f22c741808b3100e2189c1798b1f086a014c589803f05fe2c8c0f786ab0e4a1b2406080f10052056c788829e8d9305b458a8437164a152c2ab8785164d1a860b68b15021a00ac00e802300520a041419187214519d62558c1e88b7128c61643c78aae15a21e2c01d0046056c062840b0186127459443c187622c8a133c16d162a00ac014807100e62c741338b26873305847a08b2a853716cc74c817484cf129430182bb037211d20bacf9f0fd210320b6cb2d05362c8c01183c7163e099c00e815b08b6030c0b68b3102ea2c6c029819f086e2c94589802b0782124c2478399164e409c5438b170eda0cc410583c487830a6c5918023078e2c7c133801d02b610d422d80c300a62c4c0f5806f033e00fc31380f100561a8c36183c106620ea41b7909b034e043c2a586ee878301bc0ba8b1b00a62c4c0f583c7163e10d41e085ad0c4e2c843ca828f165615c65438d87165d0a6e1e38b1f02ea2c6c0298b13066e0a6a1e3c16d166205d458d8053162607ac0378437164a189c078801d0046056c17b83c708b6030c7d780e901da2a1c58b8b2902ce123c59087910ded116e0b69184878305b4598917f00a62c4c0ad819f229605b4598826707820cc40ba8b1b066e2c8c5968023003a030c0158029217e2cf41d4909b197a15c41c143c58752426c54f43c1963e099c0ba8b1b086e2c940298b13003a008c0ad829b16460f04245848f0732030c8138a870eda2c5a1e0cb1f086a05b45988053162607ac037862701e2056c74a8503165a12ac2b7429b84ce10d40b68b3102ea2c6c0298b1303d601bc21b8b25007e189c00e80230052056c14d86a30efa1b2437687210a062c741b78b2d22fe0aec06185f10c062c9c1e1845b0a9642b214dc437164a014c589801d0046056c245848f01862ca40739027150e32dc58b426782da2cc40ba8b1b00a62c4c0f580f102b60c0c17e8b23163a0dcc13381a70a963a84596416d82ea2c6c0298b1303d610dc59286270b66125c0b6829b163e10d41e083c5150e0cdc3508b22853705b40608437164a05d458d85b300a62c4c0f580f102b60bc417a8b1d164641b41b983370a061dec59686db0d8619d40d3416d853610dc592849702ea2c6c2d98053162607ac037803f0c4e1aa43558e5b0e360f1440e8b1f1d320f040b68a87002e001c20681391cf120760298b1302ea2c6c78f83c48f230cdc6f243c5886e2c9424b8053162607ac313806f007e1aac38d86a91cb605d458d85b301e21bdc3ca82791d32005c58f8409084601546eb8a8685370074011815b078905d60148175053610d42ef8b1e8537067c0ba87910052207417c82ff163a2c8c14d86c8903b05d47f74791886e2c94029801d004600a40ad848b092e2cc459683010512030c191810f09da1bbe27490ac82eb00a40ba82ff06673b14140417580a6067c8a58029165e0ccc21a8b1f1d623e04191836302ea2a1a199c053162616b45918b2f0b822cc42dd8333086e2c9424b81eb0c4e01bc0788e950a062cb43648b1d0dda0dbc4338c748ddb014c589806f03d6189c01f8f888d93014c589806f03d6189c01f86a90e123c92199c437164a2cc424b8053162607ac037803f0c4e03c4015802902b60cc41998b1f086a0a0440686a30d56030458e86c30e360dcc0d3854b0c1211d459383c3081a3c4459646a185ea0bec58f8b1d086a0a3c608467b9fd22c8a2d2c05316260074011815b1ea603b45918ef5066e2c6a21bc6ed086d11262e38b2e886f00ac81690b9083110c626c8b2e86730ce402d4421851e00ec19cc00704e50cce17980291ead0a7e74a829b86620a12133c6c90e120cdc79240538056014c598826705362c9433d8b2c85372c846fb833300a62cc41808b1b053e0bf458e80ad05ee2c7c2108e530662056c0ae833300a62cc41808b1b05fa2c7411580ad05ee2c7c2108b2f020a2c541818b2306e6041c1c28339021203c40148431086e069c36486ef05360af4596825d0a56169221bc33300a62cc41808b1b05ee2c7c3138041086a0ce40828b1500de152c21b86a30926123c5938dc9165110de199805316620bdc1818107020a0bf41c28b1516462c741b980ad163e0c0458d8421086208ac59780290dd231dc14d4421851e462c543429f8666014c5988301163601040828b1506062c8c17e8b1d06e608ac17b8b1f086a0ce4060806f0c4e03c401586db0dba1ba43618e8f053e069c24985f10841099e0298b310212041c40e405386720ccc0828b1500de0424083862704ce2c7c179843700a6) (ReplayFast.packedGroup 6 0x1d547478f2f0d121b74281805d04e6058419b8159162504de2478277150e1094050805b16360b7c1478435002e056c0f78b13026e09cc3718e6f0d1200ec02e800902c205642818f76826f07bc58983310e15016e050843504ee2a1c09b82db05f22c741608b2907322c94212805b20b50e6609b80c108610c2e01783e104bd0976050825d165d0b06160843b165d016e01a8291057e0f2402d42c1965e04dc17c830105822c9c39783cd090206041f942c1826e0be458e8301166217d40508435060e09748b7881884bb09dc543829122de2c6209bc049014210d413b8a87007a056c09b8b291d0a2c9c03982c1164a097424983c305222cbc04e8b1916422cc48288e7717be0d341a2834f05c616b42dd8b23162619140f78e8f0e2a102420684230a06442459542c1826e2ca4024815b0936030c0138b2f0b8e10cc7b9425d826e2ca4024815b089e2cb424e827101862c7404e8b310bea027430587f0826f2cbc0508277150e056c09b8b25091e0c2c2d685c10b8a16ec59882e3058209741488b1916421d2c73b8bdf069a186c5918345162617c432281ef165a1e3c59384a30aaa3b9212ec43504ee2a1c19c8009006a1dac58c87190b5208c435a84d304b90b0613b8a870d121c44160430b826e2c94050830704ee2a1c0ad9051163200d414883390d221ad418591852139069e0d38b168673109477c43339c8a0a0a14fc2e31d1d09de79d8b2a84d32c9458d8e972309099e2538430844f2dfc0748b1701da2ca40d3cb2106620d341a4834f068a2c4c3af8b2282eb408458e416d82fa05640ab85130a3e3fd204ec16d01ce2a1c04e8b1f165e127c5908175034e2c6c14782df162e10d400b815b04ce16b42db85bd165611142f785a91632089c13a8e6f0d1220ec0b0816720522c4c1a38eb502b1099e0b6849f015a18a20d3c0ad0b8218a20b6c16d165d05d6075816d893e10ec2634147879621aa0a2c2f3066504de2e391030505014e0768ea2809f2c5c5438053009e028658f809d87722c82029c05302b6027417b8efe80a7005c012802700f62c9c5978493164a16fc21990c6809f013c0ad804900962c6c592876d196e124c1988b23164e1e8c1d49017162a0dbc029409d962e2a1c58f81371636051c591809d06622c5c543804f0142122c0ad856f0ada05b428186610a96139480b8b15028a391435b86bd0d861c240d38f2506de2c7415d8601212a0d14590409d950e013c0b3809d01462f7c5978b190b822b6c6d78f1c82db122c0ad816d0add051e58b8a87026e2c6c245815b009e15bc0a3816d8f462c9c2498b250ba635dc141414782b6013c80b8b1500a60dbc76283a8826f32dc76d40538142122c2b78b490a06152c25b876e809f0c041818b1b196e2c8a00bc437164a05b458a801709262cb43d18b26802f05b458a80531626189c078801d0046056c5968017009e051c59882670956030c09b8b29204e3c340738b17163e2a1c0b384b0826f04dc0ba8b16826f09a402781471662099c59683c5002e0a7c58d8437164a014c589803f0c4e00740118769169a3b9c5438b1f1e5e09dc38c871b1cb61a4c210813700b909de21b8b25053e2c6c7738023003a051c5988b2d169a2c7c1348769150e1a942d680531626189c01f8017009e0f141338f2f04d60fdc5934269828e2cc414f8b1b165a00740118175162e1da45a68a87051e2c7a0bac04f028e2cc41338b2d078a005c21b8b2500a62c4c31380f103ce3e1c7408399150d051e596804f078a005c0b68b15086e2c940298b130c4e03c400e802302b6051c58f8f0d165205d458b81e71f0e2a1c7d780e5094639b4593816100e63a020bac04f165a051c58f801700a62c4c14f8b1b078a189c21b8b250b6642841e04147886e2c9414f8b1b0b662cb402783c5002e014c5898627003a008c74c817503ce2c5c3b48f95150e20cc594404f802e0a7c58d8437164a014c5898627009e051c1348b310b66428459182f505f62c7c58e8e9920ea2fb459486e30e36412c80d41478182005c14f8b1b165a10dc5928053162603c404c840b086a2ca458f85a505ee0bc40a38b31163a1af42d98c0c84d3005c14f8b1b00a62c4c31380f106060bf45918b1d03de0cdc77e404f802e0a7c58d8b2d02da2c540298b130c4e03c42ab8b2700e6013c1348b3106062c8c0f78ef084d3013c0b68b15165a155c593854b002e0a7c58d8437164a014c58986270b6642848278b230bea0bec58e404f8182005c5968053162603c404c840b086a2ca458f85a505ee0bc40a38b31163a1adc39086c8802f0a7c58d8b2d086e2c940ad8503002e102c21a83c516522c7c06085a505ee0bc42b48b31163a16cc59f8ba70d91005e21b8b2500a62c4c281829f16362cb400e8023002e079c0f78b1716461da433a8a871662013c7ca8b2910660ec458f404f8182307a00bc29f163610dc59280171646013c17a82fb06062c7c58e8b3100e208ac2d98e9921a9013e28183c7053e2c6c5908017164610dc5928b2b165a013c134917d051e15c2134c29f163605b458a8053162600fc3138029182237e458e822706f23ff458c903b057a1bc458f404f8b5a16cc83f4017886e2c940298b131656140c14f8b1b007e189c078833704ee1a8459882671d1e1a8c37b868d0dba058400b8403080a2cbc02783390db5)) (q (ReplayFast.packedGroup 6 0xe0038331001e2c6c0508b130006016c0028e4b1632457c88f400584ee0014001800d00b5001e13b80050006016c003800d963e03bc171809c800f003c58d800301422c4c02d800d1646001c58e915f163208c40a24007801a2c8c0078b1b000e02845898277150e001458b816700b6031400b823900262c5476e803516320b2412d400d80b603b4594800f1636001c0508b1304ee2a1c0028b1702ce000c051809f018a0bbc8bc8b3100ae1a240068ab2802741144188ffc801f2c8400182eb16460b7c8be40078006097458d82df05d619ea002c00300b603a458f82e116460b7458e82e316620b7c80c8b1a8007016c0018013164a001c002878d204d001e0278b1f04ee2a1c1478007163500160018277009e016c077800f164e2c5c0098b2501422c4c543803b16360014344824d1cde10a46f88b8d0a0616b47dd876e801f02845898277092a003a002cb1700762c6c0508b1304ee2a1c0b3804f00b603bc58f800300262c940628057085200142b58aa30b5a140c36f8dfb0edd00ee01d805b015a3b4c0508b1304ee2a1c0b3804f163e016c06281750076000c0098b25089236ba003c04f163e000c13b8a87000e1c9a027c00300262c9402d80af015a056c3b88b31165e16fc6e9403b8006004c592833100762c6c3c680a11626016c13b8a871652409c0768b170eda2c7a01dc013164a099c596401381422c4c02d8277091e125c5949027001f2cc40278b2c800f08c402d80ad05062cbc86185c123062c92001c00f00062c6c0038ec501422c4c02d80c5015a09dc5438281050e393458c8291163e2cbc07680e90b8e2ca458b8b2502763e1a003c00f01422c4c13b8a87000e02845898051026e016c02880a1162607ac58a800f00062c6c009803b163e031413b8a87002e017458e90211fcd017610f904480a3003c0018b1b00260284589805b018a09dc543803d1cf2001401a86f716320cc41cc401380b6005c038806f163a2c5411c90451ffa0ed44184003801e09dc54380a11626000c003cb2102ce45ea001c013001e0284589805b018a09dc5438051163e000c34786910e3e1b4435a8b170612079c1c88d5a8007004c02d80c504ee2a1c02b805d0006001a02ec05b01422c4c0f38b17204e2cb40628277150e01747738fdf1649001e0288b1f00260284589805b018a02bc13b8a87007a1d547478e7918661a2436e80070a06017413a8423080616b420f8b2480a33c1c007403b81422c4c02d80e9162e079c0768b29018a02bc13b8a87007a1d5473c8689000a017474084251656140c7cc8b248027003c13b88e0801f0284589805b018a02bc13b8a87007a2c8c0f78013163e03b40748b29162e059c0078b1b066e2f34597803b1631003e0098b1f001e2c8c13b8a871c962c6401a805b044e028458980e9162e059c0768b2903de031401e8eb1101a2cbc11d8b1d0b8a3dbc34686d28027003c13b8a8700260a44147829b163208c458d401380b6031413b8a87007a02845898b2303de069c74786dd0d721d543658689015e09a458d833717261e54210827304f216b40288013067242a459285031e0109a60078277150e09a401a8b19073308c402d82c1815a0a02134c00f01422c4c59181ef04ee2a1c01e805b018a069c3aa8689015a005c0ad8e7920522c5c5ef82691631069e02d80a9002e01c40398b1d164e069c58c82330ec509ce19b82728537016c0568277150e0a3c1408b1a834f003c0508b13164609dc5438291034e2c6c19b87e4834f459c007cb23001e2c6c0d3801700e22c7411c8073164e42bc02d426980b602bc13441a78662028458981ef00b6031413b8a87007a1d5474786cb0d72069c13cc0a1162607bc02d80c504ee2a1c01e801702b62ca481380ed162e2c7c7318f8b162a3e6c6ad41a781422c4c0f78277150e00f402d80c50eaa1a2405780a9014e005c25781a7163e03bc5908345069e094458c82699e3610c4592425184623d320d3c05b04ee2a1c07481a6801f0cc40508b13164607bc02d80c5015e09dc543803d001e2e4c5e6828f16322cbc58f80ed165200ee01d87551d1e1bdc34486dd000a004c02c8279084a16b47b38b24807701c45588b1c801f0cc40508b13164607bc02d80c5015e09dc5438b2b02ce2c5c81380e9163e0a3c1288f99164a10941cc8003001e397c01d425184ee2a1c02d80a11626059c58b82651646031400b815b0a0619843be8369162a0c7c10f81ba814302847158b2c8143005c0ad80a0826f079c58b405b96562cb402d8be71649016e14d805a8143389c0ac405b80b62c6c09b8b29058209dc54380a1051e0b7c134843504a22cac2118e9b162e3c8459643b182ee0562160c5b301390a6e2498b27165a04dc594849d15f204dc59480a100b62c6c16f8277150e0a3c21a8887013909a609b8b2904d2027604e8b3084d3028402d8b1b026e2ca416f843502b6125c14d8503224a2cb209bc3fb0142016c58d82df04ee2a1c147843502b620cc1348425091e2cc412885ad026e2c7403c82fd0186011c58982c10f420e6601e87551d1e142479786890dba001c02e813904e50b060f782c0826f016c58d8277150e028414782df091e10d421282510b5a20cc598813705832c8c3878b2c826f016c58d822b00e2123c13b8a87084a028416f828f086a00f400b815b026e) (ReplayFast.packedGroup 6 0x2bfa569c179069a202a41ecba90b0a20f255ccc93190a16cc6344ab78b0e20ec2e942798e6a09e255ac05d094a3ec248ac38b070e2452559c189156313fc098429d84560b9414e4aa38b2a0aa43044a8785560b52350c63f0d423472534c049005e0a0c14084ed0b8528662528f6d217613b479b485b894a216a302c07b101a417432f8fa30c0a31d4239913b13eb06e44f7c4ed021d0dde03c8bee83f707ec1bb8824909b21346f342c18582019247ac38f071a23d24eac12103b126be2f28d6c924335c439e8cea8233099c4548119117d23e605a84690abe15846f5863f0c1d238605e80ab0629015e01980cf02d2015a46ac77b1dee09aa468c67d0911233608a85e091970aa42ca82428d4b1a947d648c983fa06fa113c2270ed20f2c3c648c38a7204c245dc0e300c9229e7d1802f0b2a425a443c5e3175122162bf865890d7129423648678506417417982d090a3054c087484da21a2c0241eca991c6520ee30f8f8c903f02cc7d1881e906f16a477548339c1e04ba40fc6611ce223e240ec0c720dd125624a8e9490332e848ba8bea8fe30c8c5ff47e985a2417456747e582962c02144cdaf05120c040c047d58c7a190c57e47bd98de1ed61c3838f12411e86083914e8f2b190431e864320ae31d443f85d88f230e5c754478f872e38ba3c6c123005d1e160a48b0e8b6b19442da44058cba101219bc323066d1186230881e8b6312442d8477d805243823bdc493220d0c2632e83088ee30b3471843b183e60ec23b7c0c7106d1db601888848ed314ec569420b894a082a12ac1c704a909c602482708ebf0dac3de41c383f2070a3a5c0451c651c9e27291388e4b38dc50c426f8646368a0b1c16304dd1c7e0938a688e331624806470b9be22a8c24444a98c0e18342548ae28de313747148b9a8daf037436b429f8aae0a7a377c48521923f8c7148abe8ddb07ac42646e3850a0a0c19882db0ded1b7e16188508db70f3424283f28da718ec5b146d1824a2532143c2ff050d1b2e2648e3c8d93179c352c3eb0bd91a8670b855a8d1f09fc7a2467b84fa090a33bcd0506fd19d626787770a9e0444803466f883217bc56b46338826197426e852c8b1f163c6d7837c8c5f190c18f832103764512200ca830c262a12065c28b058e032c200462d8cba14ca2dac57f0c2616d2313c1e90f25186e89c846921b9174e306860705fa18a22e3caa9025d16f62c28efa8b7714cc07e88048b6f0ac412145a586c60d9417f83328b3b31845f9816715a1163e17f82888ae30e7c18f8fcc8ad30e1c4d7451f8af218b433786088a273b5c131450b9a7a33041458cfe845b2eb462e8b5317e2330c6638479045913d60be84d38a321ff225bc38712cd12c64ea8a028893111425f4437891e3e1a21ac32306422ffa219ce1f025110c62e087d487af03340188f971dd104561eb84188227229c0898115023222ea089c8d5022627ba210c2c91d9d107e0818d40881f103c33084dd085e3e8c6468dc31c8a00ba206c0ff0379102e06e8092880b14f47814403a09229421fbc60d05ae129485e43c9805a0acc15c82fd0de90f1e2ca8050878b0f141e38ab9051a317a1e3c29105162ada1e2cc57156a0a3c62a43c185560b5a1ccc7570df218cc2ce43739a1e333c1468b10866f39947fb839f020a41741b443358b1a2f3a184c58f082a175a15fcd531a360dcc62242798c5e13d213ac41321bd09ce54485fa84d300ac094426784ce045408b891284cf24b408989f2847701ec251903c801f003c5b48b53057e2d820d4c2690476099c8b18e0703520d7c1df81f104e60c2472341a986460d8c32f823b04d2099c8b1835f227a0cdc0d4827484cf08ec03d835f0092099c89e83cd066a428c13a427798122f0c0b28aee847709dc07f823b06bd09a613480ff06be09e411dc1c1063e0d8c32f823a84f309a413bc1d1077e075407f835f05e644f413c8315015609da13cc049186a09f43b1426984d209e419bc3371c0e0efa19bc1f116bd09e6134835f227a09e479181e084d344f41af826904ee0cd61af8049227a02fc0f88335066e07047fb82390ec50cde85e81e0866b00ac191902f08da151c1f4854286133fdc1b182f90472197c141429f83fa3a32134c26904ce19847e98531063e0c8c14dc1fd1c8d09a66e48269033e113c198829b1ba242ec41f844d15ae122c46687b5119641045eb9055066a367c5848c2903d20bbc0698d488537372424282670a0209a4227829b053e0d8c32f87fb089a2b5c46688d1197e232214fc31f06460ef40f081c0853744f41af83bf04f307c413bc2750cbe0d8c139c31f225509a61af913d04d20d8c32f827303e209d682e8ff71c8e00a401582831eda0304304847484e744f41af83bf05e641741418ff7005200b472380bf001a30f423a426980f60d7c02483cd1f45099e31d864306c509767b68608847741747fb81c1037e00a405e8282844f14ec7e741a789aa27d20bac46b0c0d056e0d78383059a07620a2c43f0a8104ee8998bfe826f342c19b8c2a814304847f9409f8cba18ec3eb8fc7035a2d0c2b7409d840615ba02ec2ab0c19016e017859505620146232860c809f190431c83608077008488a401781fe142a009c0d5053d003e0078d15058a32b2007c2c705863282006c6210c521294306400788be3e32002c4850129))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40cc3dd90e718921eca00fc90d003a006409683c50076111405d80b901520124022801f098a3fcc18a8a68878b007409681e100323b040108049008e2a3c1e28245059a3fdc2858369062e20a45da866b0f020e1c37c90e5065d142e1c983af17321e4c3e143c58092011c1e283b907660d7a1e2c503017602dc0258049008e01144368875078a0b4c1d783690c86190418f90151faa32642a587a30be2174c2d6904f1596142c5fb8cd715aa036421b4a8f803a04b400c8021017202a40258049008e011400f831504b620a45678a8f15220da4321843f0a652a461cf8ac8951f01240228a8f15b22a441458a9295b30a341488bae95930e1c8724a8f809201145d18a8f051e2e9243ac04b0092011443a90f515c20a2c5644ad3871e1eba534c25b159d28662f38ace942b023c16c490d8042012c02380190a7a43bc5ce409981320162480c04b008e14f489f48fb8a72006209ec13d181522360258049008e1b4c7ea488989fe04b2436c049008a2b1a425c29115b120f610f8a14901723ec48689948fe33e0c0828fff03f2403a3b9c901071e266a1bdc64506f6212a396c6410c7a190c2ee8e511a511bde303860d05fa212a371c2fb0fa91afe51184b3144d18168268cbc8ba32a6427e8e328b97162c11885aa8aab11e43b344bd870e268a160c4a115d237c204dcba907e900160228231000a019416080a7015a02bc828809b0b9a0f2c7d182510831026e0228231000a0b0403280a7015a414404d85cb1bae097c2e8865f117612f42aa8f74897b011411880050582019405380ad20a2026c2e58dd701ce097c32f825b214a0f947d181e3091212f430182d48ba30f9c6514555868a0d4c1df409b800a019411880ad20a20b04805809a80232e540088bba89df1554251911a884319842998b010c860942180ca7f14da29d44368a5285ff2dec5e98f91191109465f18b5c83c71914081c4ed09d600ba002c4430009028e1f6825e813708c457f825e810f123c248848d1b0500166e58005010e309c6e58ad31acd021e118825f05fe0c045ef82311eda172c2d685d102060944211842f010e0014051848f008a0f841f581e300f21fc45ff8e1b14d2026c8768b8f184230145f090e901b21c4c34b834f166e0b348a3434f806e072c81141e387da0f8411882ff1eda16b40818251084610bc04380050146123c0f1807700ea0d3c5c78c21180a2ff45f08b3721d2036401b82c30396345c389434f814e39b4011830117be08c47b685ad1d4a2224569814f06ae3cdc277854b1a3610846398d3f1a66035c173834e8843036416e8d61069f01d40358077091e010c87487130e2a1c84747877b08f22dcc0f68b4083c70f8417f830117be08c47b685cb020609442178005014601143f88bff0e5a2ffc1f08f6d0b9616b4180848f0086108c6108c0517fa386c534809b00e643a406c82dd17c21c5474781e31c462c0a17fc005088208c402282ff15c60a0c05980ad1cda097c5ff814918550bfe1288423085e001405182ff061711046b642ff96e216b4118828105b6393424780431bc22b4c5f58c21182a01cc65490e884a308c4128830b101a0a04060825f079a0bfa185c3cd04622b8c82e82830182097c17fc3eb030211ba128c3cd008a08c43b1807b06022f7c7d18a1907d63c12081c441000a040c6478ea51855040e725808720b22b8c1038e4b0462381c12f83e108420bcc022836b18fa05243b18df51ea1028e60e8ad31ab900162208005191e37846b6409b87c201dc5ff810d214500160438441085e108c0228103000a0cc4051905d15c6172c5ec87730d7e1c6c6c685ad00f2026c1e6860321462e7c6d340a3884610bc2208103000a081c099808701463d7470340a39d3e108c21784410206001412890510b5a0cc406b81e7040e04cc043804505fe39b40b081971cee2f6407987730d7e1c6c051809b1a4635e46c0848d1a71026e247809a85ff036c16a4251884610bc2208103000a0cc406b81e7040e04cc0438045015a0bfc7368bd902c2028c0798d991b1a34946bf84931a71001606b81e7007e08c44068e4b050239345b880ad05b60c042d68d471b1a34946bf8da9091e01c48bb830d0e2a0af4161809b000a2e0a081c4411b963682051c2310ec60c8c1e6825f032e169c1f5834f0c0a2864322818109da2442043c4411b96202c04380230056040c12880a3061606146b3430b82060c8c1188e6d015a2c248284251846201140b08e6d1ada02b412f9051069e20f2051c08715f209444058441085e363407881e701ae03fc1918231091e2c3c82e888d0dc5021e02282310ec609444058331088210bc6e58423162639b40b0830b00ee02cc82885ad010e36246ca84931629021e043806b00ee39b40b08f2904a2202c1988af9088210bc06b86f71ab9021e05990510b5a01d403b8e6d02c20944405833115f211042178dcb0846028c58a8d89010e0af474f4b1581361c5c6fd8e7318a5026e8748d98810f026c5bc8d81189e11e40e48ee1010d1bde0f3848f0dee03ec6294b1384620114053830a961f040c584c5c304bd094640580451612018407e835706ba029c1284b09901611041188045181e2c2412f8f2920a20d3c1a28585014e2a641284b09815a0184615480b9d92392c4058e4d030a0efa57ccec90882323a571cf05085e) (ReplayFast.packedGroup 6 0x14024e9ca07070e274a0dbc1b713ea157c3218b3893eb06dc2b045378a6210ac29b493f864e27d2472c93f11ca0e34473493f871e0e4449f4bbb9c522ed632e84130a7213742dd90d893bf139c40249a7840607fc29a4995934e277c1c4899493170e441c5898a84eb197413a490f835e1fac1da81da91fb23f44874baf81ba0b524aac9551fc12eb64eb838714112e9e4cd838913c92e961c48966904b13742ad856115d215944124ba39d8625e25d0c1b321ad27be4d0838914111dce3b989ef0722244a0dac103036a15825cdc38b071223924d3c387071a269a5ccc0fd1e852e561f387e09647169c5914b2ba0ba2caa5c9c08d09112dee2d3899296f300bc4308be2964b13a459249ef871a1dca4f0d0950b161fb24d4c12113dd265e18f8ffa921f265c1c4839113c2006c48748fd871a0e1c1c789a9003623f25bbc9ed1402114c4fd4975871a0e1c3b9801b13590d467618e1112e9054633487810e6a1be4681832e803b0d440a8801c896f12dc4ad4b63815a024a595cb2b05052d864ad8b5f871e23c25aec0ad018213125a9c3e70b0a2b8a5a6cb2502512d062c38e1a84bb417412e4b3d9da2077a59bc91d070e243a598c15306d12cbe2c58b2d8506013a595c2f305a52ca61b583a7029a0d7a593c42f000a437a592c66122a52c8e27d86449643024c16a43638c820d8a58fcaf1178a05a463c43638c720d8a58ec1490b490d8e1b28b1d06c521362c4884c963b172c8884b1b9c3e386a58cc53f15263f8258bc3df0fc12c560948fe09627415c1694b0f89ba14da584c217035a423a556c4e521610906120860a832f064c0cb853f00c9255626f8aac928725541c3838d128525564aa8389127d2c0e05580af0ad909ce18f839f003609ca57dc0ab1c852be618f839f04e52bae1c8894284e739947fb8d0504e52ba626f864495c713844374ae18c860d5c29b4ad98ace15bc0fe856095ab040c2ad47af863e1eba569c25f05a5173631f85cd0a6d2b2e31f8525226d2b2610180c2954f0c7c1cf8d111cc910860a984208cef19dc1b44a9387be1e32548c32322991ebe3d7837e951f0c7c1bf87fd06d129a613e913693df06c44f7426f84de4462524c3a70185264e3e9825092ff139c3ac494192fe25044d8451f8726147a4bfc99312fd28964df813e9327291c32487ab144219244c98a4913d215ec4b54a2193d2292c2be896b9e1625aa502c54913d70db46b649939136264a4ecc7e30ff1264e155813f1296187430f87e31326030a297c5350a5e10545c6498d811e07723d5c9eb131a31244c68a2113b2193c3d5903093ab187430f80c28943187486084a11f19273e82b82b8937334141b4498d939e0e1c502497f924a25861c789e892af043c017494d83961de24a2c1ab0fe9243616e8cd0804300840ef469d96de00c4063869c920f20541f948cd8c7e190c4664901858e251247bc38d136117462e8838f072226322e8c907071a23da00cc0190ba10dde00c83768843006421041e38032078a081c0190205094600c82508c0b006430242278032089a453c019114d23ee00c8e328f1b00643c648f9803223e240fc019103d1e1600c878489530064254413b803204ea368c0190da118be00c862e8c37006430d440f8032103a21ac019086908ee00c823a883f006420f48db803225323acc0190eb1227600c8f4c80a70064029488d8032255a43ac019190521be00c90a290db0064633486180323eda424c01915f5211600c8cbc905300644bf47f98032236a3fac01922d51f2e00c87ca8fdb006487c47eb803244a2393c0190e4d1d8e00c87628fcf006489347e3803226e23f0c01914491f4e00c8fa28977006425d47d18032426a3e6c01921991f1e00c8d748f87006455347bb80322ffa3dbc019207d1ece00c901c8f6300647ca40c38032030a017c019005d138600c84e08f5f1ff41b147ad9ef6157a3d5c24f12c11ea6318859a8e1f022c8a146cb8b1a45622e7c0bd01560c543af450b811e0b5a268c0291f49016e1f1805a888b0aac78b805c834306843ff416382c60de43eb43c589563c520b1c46500a2182c2c6870e81733f1c342863f017102ee32e85468173119402888450abd02de2f685aa8153006408187a9005d024623c816280b700641f987d70372016a025c645009300642e74047835e275201dc01917f23f0c1538102804344c40f0401d9b1e056200cc01d0fc2006400e87e3070e1f9c01080468033012401d801880931f4447d801d0092193c33387810e6a1fac27c8e11022e1fb429e87ac80931fd400ec091003a21ba023c049008e0c7c1cf8368803b007401090f30031007600e8018803f0ebc1b4401d803e0074330804b16ee427c05487d30d961eda054c049008e3ee405487c70f261f341c990e281530e3c71e87ae80970124023836b0da6240200ec90d003e007409580a9016e088c1b687ab17322b4a022c36d077d007e00f80450172081c05d80b7009615b40d98e650789012e103804b078b3abc42440b981722272022c0450236007a025c04b0092011c00c888d0cc23f541d684d08173007c103864f1c05011600f83bb003e0124023804510920ed41af404590c202e405b8049008e011419883970752337c575828f077a1fe200fc01d003e2434096836d17321f0c3db87b11b621e043a181db033e)) (q (ReplayFast.packedGroup 6 0x270a6adc5ed18de10fc2219043051d2e8665d81b30f9a0fc41d783b308862b1a549c38d1d7527064f689c10c9e199c3c4875307da2e824e0c64f1526360c33387810f0e1ca439a875d1b0e27b45008d5b10ca458403e89c108fd361e0e78c631b0d2dde5bb8f7113f500ee3be8c9d03660f843dd803b10ea1f44153820307422a7a6c3c9f309e635dc26581b30f95360e5498d79979e073a6bbc9fb1d8627ca549c64f152627cc33383ed0f121d4c4f68ba19e6227a2549c1cf0c9e19943c0873509f204447618e111742318c5494ba193f6266c5d08aea9527262462d89f713f6279430d90790c2242320e7c1cf152533e667c89f2839f193c6bb8d79071e28044ad8db10f0e1d740e78d5b910e356a0e7c1cf13d935e63278d77127623c433387870eba35e46c0c57f127135e649388871c2624924fac443087e06744fa812e95272a4c4eb4d778ee635d662c87bc9ab715fc4ff48ef871e23ba264c0e505b1073e4f486670f021ca426484b3039d34b66598af1052234b259cc9f30eee27ea484cb39121135662558fc88a37146c4544d559ac6458c19c4d498966249a3d6c465151601742e984ab017e1eb26a3c2ab07ed35061548aa31e92187423648458cba2112468c4651516174c64c849f11a116fe2df8dd11f9134460448b6393aa05d2573d16116c60aea2dbcfad0b6e34424f0d0950b12278251cca370afe28e24e4c31d139115167d6854515ce0a3c2e086ca8d0f41743434d3f83023f2415980c1217534f615483f69a2f0f4468b4d39847a21840598282946721840f14a299452114c5194d31804a009c2cb4d2388be030a68ecd1d12ee067c7ce833c9a3b25e472089769a2f37cc7bc4d15901a2fea688c7bb0bd9340e7d683ed0bd92e1e6858ccb170e0a2c7af8d468fbf1f7c221828e99ff114c5274139942e237409c8a6c99e3164c1f94cdb9e660f442cb4cd98a922a6a66bd1811fc13356017841f01fa14c2469cec3149d0ce646988ce806b00d419c42e785ce0b946784b3387a22cca62acc5506fd05d65668079009205d40174a9d8956174a495c5730d5921064208a9c856b02f415a892a998f429c23285d299870f9401745d98b1a182460b85d899832fa40ed4cbd971a39ec3034c5793aa181a40cc81918ae2a72300c5950092180403c8acc997706cc275846b0ac132b666a8a64992743242a48ad68793164c1e48c92993302b405786288c031884024860101663262655c005181932a657b8d7b084a35e2628cc5105a5106e30682fd0c0d090620d90c5171a03041204ca397d23bbc1bf4ca188c232740174c9b856630a2006c303001932662c98acd1bea18a2649c4630c191bfe37f855c991b11a47c245cd8b9a25fa233caad08ce1c9a644c3bd03b932162318f48982b364460a8b109907179460644ad895a030a61ac621186a35c2396c4150e5931e632e88db0bc12d9e2438b4f16cd2f865ec8be1161517d66cc85f51a4925ee4bd8984971f322c2128c84903320640b48167171d31de79a8ad68bbb14442ee497f997625fc0174c6fa176174a633c58d1025317e01583f498bb12cc4b64c57a2ea2aaa09bcd7f026e442a62ac7fd06bd313e40684310301119e23380c2985b30b45684c37981a1eaa61accd91495234e25988d28c1f37c47e2860e98671d8c7a44c2d99c210946724c29801a1822573cdf10b7e3f22074c0e922ad0bf617e82b2959b1824305807b0091212e6478b0b02ce30aa147c84b15ce2b341478caa9097336c4258c9a903716a440d42c5992a2d541628cd08beb17d46d449bb9c2226ea612c0ad017a088a610c2c91a61000e0198031000530562128da498231fd41684c0d95e6359c2128d5c92f725bc229897a981712cc52b4c0981823a4a17bc2f70c49073e0e7847e97ff21843e9909697fb1d5c8494bf989be2abc1e6856097ef0c7c23087d297eb402446d886e960b285428582f115f913262648f54848744cc12c82a70b8a090a3d4c54119cd13de3ab87350b3618c427b467f8f5219fa25ac4b51ccd086e10d88308cb3178c582457f8afe184c32c4bef80620ff25f6d0a51f020b6258cc5ed22650e0e0938c9f07061e32206c32d0b3d0e0e19282a7070624ac2064aaf89be43ac557426589c2190c58c82a704ca35541be4beb8b0a204a503c5e3140d235e3be81b31d81099e3b18cf48233046413388d69633138415390d2909b161442645cd8c721732570c63d15c100ee841803a869f03341a746df818e1b7a21bc0cf086d09d62f182748f43218c58c477d80561df2371c3750dc50d561aa87a081970b7c06543f787ee18223e5d1550f9518be191862e8d3707b434d461b89ca186a0adc32702b50f5e23c83d681ab03547c9486da19621b256dc0d115b521d686588748ff3432c3fc4be38c8a0f4427e83f097c305946154bdf9d7213943ac49df805610544ef4bd793e62e6e1c38a2c95d70e241c689e4931f2e6c57588e8897b12f44c7838913b512f61c684bc979f006c4bac975174d2f3600d8994961302ac5844b0584ea34dc5824bc580fa11fa4c5c2031fe1226644c8fa9112124161678ff88c6714e431948f3931624144794bc39c2224ca482c389120923ae1c788ea96730e3c7354a93871e245a2bbc20d0aed136e26d84f2940f104c89985851ab209d24fac19d01fa066a29fc53f1526) (ReplayFast.packedGroup 6 0x3647d68443110e10fc62c8c5120ba12dc14783b91e9500760a28fad01b2410c01d801d02b2110c443843f0772374c4a18c3d1e95051601d80d9003a056444381450b0e3eb463780c1185241746ad894282b3316c1cf8ff7056226820a2c01d01b20f847d68443110e10fc2c38c5b00762c243f38145012e09ec4a140978f76040c0d886fe803b036401d83e11f5a110c443843f0b0e00740cc912301d2410c18a89f5015604c4637809718b6161c3f38145193600a40dd815910e62a544544199803a03647d68443087e09920a2c39f1fee0ac4436401d8772007406c88871f5a161c0a2802904ba356c4d9401d81b200ec1b5814518b6161c1f0803b0fce04c44438fad0052007412e893f033105167d680d90886221c21f858718b600ec3dd8145131e09ee1478c17039f09ec61441998fbe263a0a2cc5b07c21f4c44385870d0e16da06cc58718b63eb401d88651c1e0d4406c8bed0bda06644c481cf05fe0fdc16583bd0b7e383c4328c5b06f605142a4814f0326107c3b18c711f922d0c5a285c119710dee707837b025a07821bdc19b0386322217fcc630c360ef42a082ff025a3b040f081ad1a210bfe0cd814d16c5073e6318c5b05b23f8c7e489d50383085c3dc419980763eb406c8bed06a2383c2c38c5b106631640e78313012606640e083bd05fe05142a4814f03250bfe0ce82fe83330c4c0498833057a06640a28549029e0ef40c94199a24612fc2f6833103320dec7008f091aa90dee10c8f8305ff2c7c28d4219897e2a5419c82ff18450666891819d0332086487889d508d2181a0e7c2d908163f8c1df8fc9072618446db40d986a2383c43285871f5a00ec2f6865f01b2448c821831506f6073c85d839f179217047e4437b86f64484857860c81b300ec7d685ed0cbe03640e7831f1ee9099669689b281b300ec7d680d90bda0d4470788650b0e0dec1328549043a1512132c0d900763eb42c383510bda0dec58481c51c1e219462d8265025a435c2a2821f03a627540c08c170de509967d6858706f611fc3cf40d986a2383c43285871f5a00ec419809704ca197c25f855906f60364890861f937e06022acce0f0b0e073c18f8e650c8a36fc0de40d98b0e3eb406c81450a9242543af862e81b33eb42c3837b0be21564033861f184a0acc0c08b510b82228c88b8bbf17a62eac5de80d90dcd187e62d87b9077e03bc70c89d5030115667d6858706f6197c62d875f0a8a08846ea89d50332181c87f86cb029e11a420c4545877e11fe70c8c3286f7197c18f839f1cca2f2432285c10ab2181a1a8ce0f18b63eb401d836b0a92019c096837b0bda197c1a88c6307720eec16c81db1fc60fc47ba8fc9079e0f2c1a2834713aa14cc14781ad1a390d4601d8fad06f617b432f836b00ce15241dc82d90cd6024c3c080ab07e23dd439a862f079e0f2c1a283470a660a3c1a8897286f7383c01d836b025a21942c382650cbe11fc86b83bb03c2025405683f118660f3c1bd447f87723eb4132803b06d6019c2a4858708fe073c4c7865f0b0e0a3c2a28345212911fe32f831f0c8a132c33587810e6a13cc48442658bda3eb20e7c5870bda219469f861d0c3e42ec159860c807700ec13283ed141a384c505403b84ca2eb41328ba1039e11fc01d8a111436283420b8a12974309940e7847f13122eb24d0c3e10fd511fe13289d7071a2682132c26508fe12da4e0c64b146d11fe0e789c108fe234e83983e7121e0a9c16983b30ff111fe1328ba1178a313a201c8d308fa11fc80f84530805313e4b9898312da105c4bc490f8fc200bc27f890e978b27045d08265039e12dc01dcc63036600ec5fc83f1079e1f2a5d0c1cf1382262413284b6947b1e0439a8d76938309944d9c82312b517167088a2e84cb2f140e789b31742270418c864f0cca1dfc37e8bcf122209941f68a3c84cb41cc63183ed07ce12fc3e88265189e168c2f686450b722a3412185c522ba1f8c3f54c4fa0e616ac8998861024a243a5e2cba1039e26cc4e083ed17f206cc51eca3d0c9e19943c48753070e3cc451149b3839e2e847d683ed189e27043278bc50cce1e043a1838d13663eb41f685ed0b0e16fc25f83e718b626245f68d4107ee13843f0802f054a318c6bc84ff21a2441406181db151a45740cf844f070e154451849b39366404c55e4bc5839e2e847d683ed189e316c4e0864f0cca0e343c48753178a26245f684bf0bda318c30d8d79194a13fc093838706da1afc6b14ca599ae07840ed8215036234444ea8aa2978b26c479889b297432e845e2864f0cca1e0439a8ca511a7234c5284ca58c9e19943c087350f121d4c3c3875d194a3b0c53c857f14ee221c7988a44994b193c33287870eba29942bf8abd14c6221c6dd4ba1978a073c5d089891382193c3328781191b1cd41c38a311d8628b25e2cba1039e32346c18ca5178a2702652c3bd043a0b641698f2318ea35e25e2c64f0cce1e1c3ae87810e520e1c5eb8a39144e329444381110d7e2f140f04d8398c641cc0d9803b10ca040c3e5461b955a186a646c1cf174232344e0461b98c6186a646c9890c9e199c3c0873520e6318c1c38bd7194a43ec7088111118a28bc10a861b991a186c3fa82a505a535e61de83bb158d2e866bc8ba1138220be1c6882e9743073c7d68c4f13822e843278665071a1e0439a89b71d86))) (q (q (ReplayFast.packedGroup 6 0x2af217fd09314010aee00e89fc855b0ab415d82ff10450ae615c8e3485770ab44cd82bb12b50bfe71a828f0f010aee71a87810eae4212156c01d05590ae68b487808543093c4cd428f849e45a213dc649170227ca0cec24f0b4105ce1dc8b4682b31d8c56a414d8cc2054c2748f7e828b054c2d240b78c221cca04bcc5b1682036201dc1b917f1007605b8887016e0fb40a283b3003a09ec01d8145073e0e941c98097016e0b641698f2320ba348421f828f12ce0e1c6b98a00828b05640b980970cd61e0439a83b9028a150c5eb84f91c2232cc19689f6828b02dc01d801d028a05cc0ce8c9d02990676335877f1b6a1e043a18bd71d7a27041c38b7682e7056404b803b077206720acc0b7028a09ec169880f05b20ae400e905d012e3c8c01d862102e6150c0ac417398c619840b985ab07c20534488842d08761f4c1b4815504a219141508523095905ce3308641166221820a6c3e10fa6278204bc097076600ec04b839f074a09ec1b580b7003a0b4c63a8d21088610fc88b84b6812f00ec13d81450f3e02dc83982bb02e6192433287810e6a00ec0a280b720e608741b583e10fa62f5c27c84f30222132c0f081db18fa0b2c0e18149029a025c430909106ba191215dcff705730a9c4d0427b84f6051601d8145073e1ef20a2c0b707da05120ddcff71cca41741bd417386d632e438085de828b02dc4438173007605141dc87bd033b0c7c7fb905d03272f243308c54828b00ec00e81730ee60b4c82e82990cd606643c08761016e064c2a18661028a18fc2bc864106d214642fe844f0ab619dc3de419994020e3c49d41938ee60b641698abf20ba0a3c5b04173816e221c0b9803b06d602dc0c9819906c60c44597814483330dac7fb905d009e05120c9c36b077e05dc21f819882e702dc443803b016e05cc3de836b1a023fdc82e8b2906be05240c982a70f75064e17890431f5e43c4097819c82e700ec1b583bf044205cc1b1809305b105ce01d836b077e02dc7fb8e6520ba0d7c0b98d0507c20a3c43a88e4828b10fc2d540d987ce2ffa05bc1bb01b2007401d82b905760c4c469806507ce02dc0c9814500ea0b2c3e982ff00521f842a3815317d617b41dc819885ff218401785ab062a17b20a2c31105ae05142f68d2083270dac093821d1c5a070c0c940b787ce1df443184df10c221bc05b42b98376036400e803b05760c4c188806510ca383c17f916100fa01d47f183f1079e107c15c8549080612fc233855b07723d0c6aa42b986d6087415c441f80fa07542b084039c6a1e04394873508050bfe0dd803b003a0c7c7328c1b033e0bfc2e184cb0cd61e0439a874309e629945278dbd14bd0aee0dd827b803a2f3a10cca93140106ee06c801d007609ec0dd8313012608640a2c2d700f2161432f83e7083e1f4c63a8144843306ec13d858501b20c4c04982d700ca0c4415e803b0cbe0074198883310ca0aec18f839f1cca11fc2a483bd077208643d790951a0911fe1b583bd057106ee13d8585003a06ec01d427b81b2007401d827b06260c442f680930b5644cc16b8639057601e41fbc33710c10dee682835e857306740c9814f0a81036600e803b01b2161432f837b05720b4c40783f711a60f9c63a87d315d211fc28d83bb172d146e32f8ae908fe2e5c32f83af17c617ec0e181da88ff0dac3af8127043a2a4488043f78cbe21941f883cf079638fc63a887f0bc10ae600e837b007603641fb801b0fee16145a982b906290fde06c801d06f600ec2c2801b07ee11fc10f821d00ca1524696894288ff197c3dc83bf08fe025480283f1079e0f2c5b2447f9c1e219432f81e103ba2f8c1f880771c8e1d8c08183530796156c42b85e087ef00741bd803b01b2383c2c2836b025a0fdc1dd81e087ef197c04a900507e23dd41e583450bc10dee01d80d90b0a00741bd82d305b2203c04983f707ce1f4c20f8c750cbe02bc80285e11026106220fc2a715c50fde43283f115ce0f3c71f437b8076007406c8585037706ec1b1c8f511e50c56190867a8573197c72a8a8905720adc6e389cf047e03046a885fb0a4a23320ddc65f063e0e7c7fb8e6515f22a2484a87f10bf5036600e803b05fe03640dd82d311a60c542f68c750b5644cc88e804e862b01e41f387d311a631d41b585ed0b5644cc31c8861223a1f841b481530a8d06ee00e8bcf01b3007401d827b05a603640dd427b803a0c5401d827b0f790d4626e853b0cc2053c7bf4315807617b41b582ff097e17441a887bd06d60c7c1cf8d011cca1a1c18a89b886a319842a380670c2e2b5a18ac1b9062a151c58a431590c23c9a134c4dd1f9e09a45a642ff8bda4502132c39f2239036613280d884f70e7c79f82658c7202da0ddc5ed22662b9a0ccc3630b5503667fb82a7066e34041cf831f165628cc33b401d803a0f9c62d803b0fa6161c0cc865f15c609f406c814587660ee41b040d9833200ec00e858707ce316c3e9909710de13ec06c90db033200ec00e83ed0b0e0f9c62d87d315c6036433d82b110de13ec13e8d4106d6019c0a241999a0600720a2c28f1285036600e83e718b600ec3e984df0b86340a00ec199003a036444381450376262432486650f02323451e41bb8b0e448c62d8c2905520b2c3dd81b11911066600e8145131203647d68443110e10fc169905d02b30a3c25b4145803a) (ReplayFast.packedGroup 6 0x27c1e085990432006c1da90cb0b820ed48658204843312b404f821f043a085c02383c10b321fdc1f483e300d2250410c827b07760dd426e8fcf056609042c680bb18ce156437b9015090a077a120c5e504823032159cf21090e3f7467e8fc70042030424f80290566182a1bac547100108661e084ad013e19ac3c087572126011c3fb8217024a074427e84ff043201243eb83bb078a35aa04fc4ad0782011c8328599013e38a41f484dd08ba14c402d83e30fa2058c633844307420e8c1ba8cbd18520f1475385351992076a1bac63900920dd468945318782011c256845d0cd61e043ab877f013e0fa42cc894109ba38a4832859b0af215ec2c9865d18ce1bdc8688465090a00842db81dd09fe07f45f485308b270f241f48e2904821794663859303c2076c36d90c9033e2fa430388190c221a0446c4593824a13fc5b38ad700d202ac7238e1c813f12b41e0804720ca32bc04f801b09c70f8c0b1409f808e12b41e0859904f6027c0f084e307d21b6c4df8f8c89c712b41e0809f03b60784023827b0cd61e043ab85990cc60fa436d8a970dee174c05f84e2813f0f0413d83c9008e12b48328599024e0494024859307d213f427f87ab0bb6119404f86f68bb701245b385b7015602fc034866e8b6f391c0ee8e1d0db6315a2c9c3c104f60f2402384ad20ca049401784fd0cc6415c4df8acc86eb04940248c2905620dd4270804a88873bbc6604047895a0f04221821d008e0ef45c885991e9e28545be851b046600ba2a2c51b11f5110e25683c1008e023c0ee84431d4e2562221c4ad0782011c2cc8442879f0f3c5434443811e3fcc0ee80ff088604b2029d15b00a633dc67a444382c23fcc04782bd038a15142f78443084610fc2c983b91e9e31ac50a459395e21de45b6454582c215146b68c7b1aa62dbc0c381e907fa00c4579454582c206140c48c8f1afe2e0c58581e917dd147e7f9808f2259011e023845d895a006c13dc27b0431011e25683c10b32147c023821d172208142c98595082b0ed43f54205843a0db410f8217036e0f142ef85e71add011e28f84ad008e32bc2e8404799f612b41e0851f036e151402380bd017e0e8c0d585db06fe3e9c22e87cd040a190c37a85670c5210543164047895a0f0428f81b7008e177c04581e1022216da2d0c6f50bfa1822023c4ad0782147c2a285a1015a022c64c8c29008e1bd42fec2b1005d168625683c10a3e26fc2d045458a3e0f04256859906da176c2a285e70bbe022c70e81e10bf706bc09645df93aa16822edc8e107460efa2a2c1b7078a35ba28fc11b0fee15141e0841f0a3d17463208c9f0b8316542c987ea8b7f11943ff45b7895a19ac3c087350e862ce41c689b70cea270a2d0c6090c0e176c69143c58ada3a8461841b788ca2a2c34281b3036e0f122acc465151601444ea83771052174c2af90b320f9151632486670f0212b41e085450c7e1f5c0d880488a3f12b4335851f0f011516256851f8a3e266c3a18735095a0e244ed867513b9147e39a8743071a0e1c4d286751345146e016825e8a1b252c3f1416382c61faa26bc26302711186232895480b7218c1f4805a82c70ac43fc405b89be016a05cc58d01721194230883b1f1a0144154802f02c6275425d8b92895b09ec2568a01071e12b449d44678fa2119a256c4ad0ee512d612285a0895b38d43bf8db50c922a843088671072645c43de40b7954202dc2a6447f952e107a05cc46500ba111431f80b888cf0aac7d58ab520061f8a0e3c91313f627cc3bb9033038e15d220fc9bf1515103e155851e878304e415cc24505710dee2c6886e868322e41c788a485770aec625431d80562c9218ac59106290c061f1895685ff103c3b442ad979e1dca0dac443164d058e05881b48153420c05440b982c602e2108c0c1156d06a605788f8833b0e3c1c388e8827304e40d482111c6a1e043ab819d096d084609c81a9003a3b2a09cc31d03520ab400e835d05fe04e43248e831c6a1e043ab819d130504e61808a5314fe0dbc71a87890ea61dfc39d86fd1b6a1924448888f11ba1e4c3568f310c9624ac2ba8e1505de291c53e862704222204354871b0e120e741988319177629b409c865b0682143426b8fa0860338d43c08743043a049c71490e706010bfe156831d06ba06a41bd8e350f02192417f83c10afa251a1e0ce350f021d5c17f819d12e10dee1ae801d06f6294c71a87890ea6298453f84170aea29d410388d686f700745298161003a071471a87890ea61924448888f0f261ab42ba8e1512560bbc0f484b486bb1b841e08c6300ea0f3c3f18ab50c8201240d78fca863b38d43c087570352007418e82bb071e0e1c0ce88e8863b06a4156835d071e316418e435d803a33ba18ec64911e2329c49d42ff8eae19fa15dc387071e246a13dc6491d0506a615d8e350f021d5c17f89ed055a0aec1ae8e350efe36d400e827b20e60dec1d983cf063a06a4201c611154106a61d983cf077a0ee41888aa303520b2c3048bfb165906a677681dd03c203fc02481750c0e070c0d443cf855611141c09171094a25121bdd0731c6a1e243a986e105a60b64154831d09c2256c79889e90a7e3c8c1bd858d07be2b8a1bdd05d14310c7671a87890ea61dfc6da895b13ca275c7988791063a27a44fb8bbb13fd0d7671a87811aea1d5c17f432d895e)) (q (ReplayFast.packedGroup 6 0xfbc0508375225e0ef410f82171e9e0a94061845f20fa19fc7e4449798b6125c7f9898d01fe16a428582a91985125e1de85a914290dd61f58c5b0b0e023c1f283ef014244bc1de821f042e3d3c0d2837504e243da050c21d0141118e8918b2087f30a9c158801a85d702246008830855f32646e98b20851712ec13342499f560aac3208c2884431df409d4205897633d20ddc3eb180d069644d89d482db16a41fc41138aae1f02074c1cb006e03d40378043092e0b8c05286a31cea1a5c0d280830a9611dc23640cb89f60fd2038c0711eb502fe50f8047142d016e2a5856680af006c00bc0170f5e015c3528ff70562304c12d40579fee0ac40748c1304b604e200bc0e91fee0ac418f87af0cca304c732839f0bce098c09c8017196a0dac02b833706d21a1c0fc80bf1a0a13947e3805b09ea14a408940bf8ba205b466540578c7618e433085310ace333200bc0e91826098c09c87af0bce3fdc158831f0cca0abc64f8e65073e015c1af83690b020dac1dc83bb0c7219842988567002e03fc05f8acf1032144c45740bf8bce019c33b85431b4d005e2988017037a02fc31485a0802f14c40d585e7005e1684231867f1932122427183dd095239b400b8cd91926233a02bc0e91826098c09c8ff705620c7c64f8e65020a015c33087fd04f6174a02bce6501d2304c13181390f5e179c23b8ff705620c7c332839f06de0cc4221836b07720eec0658cf319ba31a47c787050e061a3434b803916b63c8c5678add05d2015c36581d51771032e19881bb1a6631fc14586e1019639bc5b986891e462bdc17480570d9607545e541bb86620bac0dd839d03d2324427a8c8e8377098c19887050e061b7434b8c4d0dc22b3c1248c731e462da406480850722020a074cff705620c7c3d78665193e304c1cf80e9032606ec1dc87ad1836159c102825b1f5a26842f642058bce098c4a88d0d199a0a2c43441bb9fee0ac418f8c9f04a20c7c3d78661066e327c0244193873e0c7c0c940e99fee0abc18f8c9f18260e7c1b585cf0ba603a43cf83bf0376088423480c281d30c7c64f839f06d6304c7fb85d30f5e2d2c1588665009e03a482187b91836081463747b998261eb22e9c39f1fee0ac418f87af0cca0dac027889718260acc2e9855b20861e7c0dd47af9cca0c7c2c6865f0c8a04347fb82b1193e22723d6c90316691cee09c897a8e5b0f9400e44f9804e1cb44bf440f949a103c4f4838714462584492873b0f5a28fc4f48a4d1c6a1e0437c84f9070e288c4b089251496006c12c86310f5e2912318ce350f021d843a184530f2615342a883930c62067c83383808f5f27a412283871446258449288710366040c60d8fc30ffe20f450584a31a9a1f8c0888b3d07011eb64f48a4d09f209141c38a2312c2249432487ad00360fbc5208c4302a2133c0888fd914891eb61c38a2312c2249439dc98911ed13e64f4873b149a38d43c0873512c22494526801d13d20fbc52084f9022e3b0c08888cf148a0874873440f881e2502233c58705563214233479189aa1d0239bc58713120aac6a3805118b1103e4f4840f0e6d1cee1c38a22881f291c1c689b10c92199c3bf8db512d60e1c511840f22e51cde3248a21148d1cce1b586868e03091409c4687863e1a1c5474003884a000a37ec259005d000e00180588def2e3c56243858fa20e12379c96912b91b9e1cb88c6851b32c45778ce51aae35a414689808dc30b7c1458c4c8d97083431146a798ea2b4a2a2d06b0a890ade00d82b68c0b1eb446842119e92084481c452b89ba0f9c302452787d604e2291c5230a5637ca290c5270a4237ca12ec7810efe1d0c6da80b6839f41740e7825c8d0b203487b44c99e46132403442b5856a06f479c4681807a010c576467f893e18a233dc3ef003919de27084410a0109be31d826e8c5b12ac3534315854e0c520cbc3e10c5a1eea050c3e5014218ba0a4c5ed22660f9c3f0802f0a8e048c0a4821d0436065a337c0ad1641199682e911106f9196e1f3878c8b470f942d189928c7f18fc2c481448c5f44cc01741458cc21f4c0a2802e8c5b054c2fe881f050508e612c82388c2f2ebc590457b87d21e8426f8df30af517f633085fc822704c45ec8d8d1a16201c08944e78646139a1eacfe50ff610741ea855a8b3713942cd460b8b0e30a22cdc5870b3517ae1f287d2854317ac0328b46837706ec32f8aa684a733d422787368497092c150894e8497092c129895a8a27144c455824f116517f619191508bbf3a1c23945db8a722c5a2e0c7fd0dfd09be31f864304dd16fe1f187e08b6f24544f3838f124515a62b4899d0712279a2b4c38d0ad1166e23286f68b27302c526457ba0ae31422acc4df0dfd14c67e384650565144e12988ac89fb331450044e789d22142256c4e7005d11761538a6a84730c5419082391195086e093821a88870e7c5e4443b89c214fa1e2c51314290dd64ea800685672a74303427b88c600ba120c439087635b210cc5bf0c7e06da0c4c18f03123fca102c09f0b4102a64f880a8813f06bc09081da808f011c25683c1013e19241de8a15048a40c2023c3c1095a011c04f866b0f021d5c04790651fe60774088812507c613f4849802f040a01241548aa31e9e142c30684a51ba60ee411a87a3151a35ba102ca010732093c1c382450a160a9c4b2409f895a) (ReplayFast.packedGroup 6 0x304245849b0932127c23b8ce119c6020c1e186950e1a116467585f11a4e0adc02985ee81ab020421c8ce4813b020467284870102339425f808119ca10e46734081809a3184008816101ba02040268c6103ae2ec404e8ad102ca2fcc673804d18c20584065c1f319d23b6428c81090b82159a037cad101a601bc1da83bd19be334c62382e119a23a247598ac70b521dc204ece7d0103032c673801102c239b4257804d18c203845f981f30102108c6168ceb0796027428e841d02ba09bc2dc408181be07145aa801102c239b4568803119a6020464a8ac71e263b1c77c408181be07145aa801102c239b4568803119a6033406a8ce3079a03ac16e868b0d2e1b7c074808081d710fc2d4826307e631ac7a740d581be07145aa801102c239b4568803108f2123406a40e181be071400881611cda2b440268c6102ca2ec40e88c3903d6038467540e999a20af476740e189fe2d540708ad1007a334c0368147106e33b464a8ac71021038621f8ad116aa12bc6708c2d01c233242f483cd0b5a0f5c67140e199a62d542d48c95158e0b6448040df809a3184008816101bb373c67440d5819a351404140cb809a0ef4630404d809a2b44062c1611e82339a026c04d040e05a2008c01119d10276083851d07610216220818700cd00d60f481e719be0d545f9401195f6021467280110922123c24b8cec8023140c01a808519ca027467385150a3233845f980dd00222b4401c8c4118c237ec065401181ba338401a863d01c2031405780ad01ca038c2208cd318c2079c00882e319da035443c40dd82c23d040b0803515a205945d881011111032e3768c39043e07ea04ecce719be029c05780ad013a31843db8cd305c2032c5aa80e315a200c401e806d0a0600d407080c50a2a14646708bf303de0044355850902ca1c6c5638bb104d608d4080876319c50276103809d15a203941df409d810a027467240cb810a339406d80dd15a2318404ecce70073145423a8ce0806b339c01a80e318c20394669809d16aa01b40428ce508923384247804319d203140578441007211dc23c8ce3079a20fc08983f10a9630e427f81e5176209540748e7519da029419d890c807300d422080e519a602745aa808519ca112467080e10196325401c869f0e6216c467680d519d5032e01a8ce901c202bc05580a715f6110428b85190a1e421c1e883650e9619142d38f2d07e63324180856d03721eaa01ac09d16aa0214672844919c233a407080af015602b405380df18c21edc0758ceb006a032c6718c1f0ada140c2a588d4806b334c64a80351d8e00e2065c3cd087e16a41fa8cc901960fcc60f87a30a32421c18040eb814e02bc67480ad0892338404e80df18c21edc6698ad116aa03840428ce508ee11e467183cd01d61a3416e8415006903ae23b8ce9013a2d540428ce508f2338c1e6811318721f6427780a7015e02b42248ce101be31843db8cd3091e010c60f85170a3219145f985ff03d630fc67640df96aa2b44018808519ca081c174847508961a643678723010a339406290ad0a96037c23c8ce30aae084a06fc0c501563064041877b01d502762248ce119d203840428ce5018a036c06f80dd15a2112c04e803500b200cc6758bb1087e13fc0b6808d103502760428ce519d2112467080db15a20374630847501be334c05786910d6a1154759830f013a337a23ac5030a3210dc5f9445581c210fc207444b98c211d4568444999d2145457d8ce8882b16a421f83f2867711dc1e6885a85d3013410380e10d1a05a43b7403595a22b1c01a8c9485bb38ec3b640e181c2339a075cbb10912338a070cce917ce108c0428ce5018a30b467080e501b6038c021848f19a62d546308ceb00da038434b80d519da0b8c35181e503ce33a461c8bf302f6134a06ac0e519a6010c0428ce5091e038c63080db16aa01b4070869501aa337c3868e9d0d2e03ac67482dd19c61dec2a58b4885bb039466980e318c2036c5aa806d01aa337c06282e919a20b7435181e7089605ec5f942e98c061b8c5cf8a8d217d03ae0428ce5015e11dc23c8ce3079a216c23783f319a217c42d4900119290386075847708f2338c1e680e107e213fc5d840eb98322ec40c3844a81c3105422a85a91929021607680e101ce334c5aa8ad101d60214174881d192a0cec71d408581ce03845aa80ed19a60314345869715a2339c0188ceb089211dc01c8085192a0af416185a9095338c4668449799d6051c6704489838a072461c80ff0d9903ae0738ad101d631840b4cce70b3a05840b48bb101fa222223ac1610b3a05a428c8b991761084e61c81c903ca084a20ac3f3199211dc60c8bb086eb172c69b42fb8776076a178c465042106c60d884ed0fad06b610c801a827b0e1c4ad40a18fa61b1a029c0a10b52028417d8375011e142c50a83ef05e2014c1de8ff3131a03fc28f83eb07ca2fb401783b9054e08fc2f6813d1c8e2d9c68f8488827b06b45ef870b0a8235445ab40a185f60dd4047913307ca028409e83ef22c21fac1da851e85f701ec05380b5092d04f61f2862f027a3fcc07f898c827b04f41de8f4e827b028481b8217043e023c1f2862f22660dd4164841501820bec17c83bb1d66125c23a83ef020606c437f81df0bfa05ac1f58549027a257a24bccf507d6131a20ac4151a410dd60478c5b092e)))) (q (q (q (ReplayFast.packedGroup 6 0x32bc1df4013885e11040a587a50c8e18f45ce84e900be058421e802b000a043c0cf811305660c2c6f080131506199c3c087430066158c531903314ed00ce0fe856d0efa06e43de4013805613a43d2863d021e044c310887b00e607f407880290a06004c04987ed0ada122c55c80351b52035c01940138c422ae400980359a0e36942d98d88802721ec039808701ae004c019cd0b05da16cc56f8c1c802736446878bdd185e2e141e1809080231cf46b840098b5639b40538860800703740098c610006339c0bb80ca8007004c6308011001233a4673818d1b9e0714791801318c22d5401c8002802b0de488e400997e6338400a8ce300122ec40268ad1006600d401f806f04d500fe2118c2d007e33a201acad1006a004c630850319d201642118f21185901660048bb1006600546718ce1092601340388ce501a601643498731097101c60098c6103ee4492037c7170e3637ec3498099158100d65f9803519ca11dc6738439097d00d623b801519c6004c630847916aa102c36b81c5187207ac2578009176203cc00a8ce319c2124c021801318c2339c6ef8ad1185a00cc037401399ce33a45f38081002601c40418035185901c66748081007f00446ec4035a14a2d52009cce9010200245d8804d002202145688033019e01643458697002612742608477090e03a2009c04d00122ec4674808515a200cc06780590d261cc434486c1049a1a3400a8ce317ce3384249804300e633940418b55006a2fcc07981e702821d5400981fd040630e466f83951e3100d6674808316aa01d4672808100fa290c5f38ce1002a338c24983c3009a00245d8808515a200cc06780590d121c4420486570d261cc4346804300e60044100801303ca00d40f48c3919be04147ff89b506b633b41e885af005e089433980f701f21cfc09a401380ea00546718493008601cc008875505b6004c0618cd3095633b40388cd1007e12e2042c08100220192041c00917620734001407d97ce338400a8ce300122ec4281851904d62fcc6fe916c807f11dc8234039831a111a00acce700122ec400a8b55010a027400181cd0396318461c845b19d1005667380810022121400a84c319c900560088485012a024c1e683f10db613c40048bb101d62b4401981c519ce00e40808ce100f6013421280d300b21a2434587110d5e047c078801501e603d43b58bf3187216b40fc814902bd000e026803f01d62b4403e8cd300063acc47682bd0105000e03e8cd301d62b4401f80091762000c07a8c3901e62fcc02685a901be1de415e82c30951037e03b8423185a03841e5883719ce10743fe8fff09f61e1203ec0eb00122ec400180f317e601f415e80df084630b407083cb2086106206fc0eb15a200245d8800301ea30e46728037009a037c23b847919c60f340898ce8807f00fc075c01100ca1104673403f807e01f656880091762000c0798bf301ea30e4078807d009a1de42118c2d01c20f2c673841d1ffe0ec432f81e10fe1000e0018ce681ab1a0c1f885a90899020e1618ecf19a100fe15e807d002203f44a482c4800733940048bb1006e013401f8ad10006338c23c80df01aa30b2001c03f15a233940668009176200dc03e804d010a04046708c2d000603ac3bc403f99ca00245d8804d0882377c7a08c6102f62fcc06a8ce1091e0474671808500f633940668ce909460a7c61c803f0966103a01fc03f00122ec401b804d0022020c36c869b05b62b2466f411d891e00fc066803700da11e41e1808317121a6434a86b10d7219e4386811d22da0c6c22c85050a0e160c82f4101885637c207ecad1192a01346698ac70c6d00e66738485009a02047f1853b090600e2042c081010a2edc6744085810a339404ec4810139021607e8ad1010a14ec7a040fd819a03f46708009176200dc1e68503009a0164349873102022fcc28c8ce8820301346208dfb091e1bb461c8ce9022611dc25c40859fc62d5407e83cd19c2123c281801100d20fc423b8ce700122ec40268ddf02f631845f98c1903ce021434a40fd879a12bc28180091762108c6168ce70dde377c7a0853b07e22d54630817b08ee30645f986990d7245b2075c68b0d5e3daa074cc1916a90386616851d19cd037e3b780c71ec500260048ce6818b12ac06140858e2209342038015028500260048081887e33aa009c01100260b8467689b519bd0026673800901021502004c0dd19c2140c673808515a20024062818302e231845f98437097e3392062c08101be04b201cc33919c90026673850301ba33840408ad10012339401c8ddd18c100e62438b550902338c6758493078643f456880c7006211dc3898697010607140e48c6d18710026673800918c200e46744009809a03746708503188237ec0698425091e339c06f808103060024095871b03ae1a4c3b78b54801311dc06e8ce101020134135840719c600247f1805916aa1a2c06286971872020c37681c51bb62fca06fcce701fa2fcc07f8c39009a037c28186ed0d6e1a5c0408e0f08ee037467085491bba061c6308ad1019e10dc67284871d222d5206fc0810f51037667380d597ce33a2062c0ff03a204ba04ec01109321312040c4ff19cd0136673808119ca10e40268c61002205840408ce5013a2d3c111409d8102339404e8b55018a2b4401880c70022071406a84c7097e) (ReplayFast.packedGroup 6 0x4f44b3813312da306c4bc8631130d04ce25b8987027e25cc71a87810e6a04d4099413f930e04bc09281331fee015c153832d04cd04ce4ad8047071a25f4029894e825f050c0978987008e04fc4be412f930e04bc4bb814302662d8425b895b0fe636cc02381390f1225f43a983e7071a253c2ba86fd040e056a097c14312be04cc86c8987081e011c4be83ef025d050e3f98133096e2d840a381590286097c1198ff68287050c09c898682b30f9c4878149854e3fda0a3c4b700ae2d820a1c98716c2256c33587890ea60e344a78fed1fe504fe1f7813392b6261c4b9838f11e204cc4af866b0f021cd425b813598362e8a099c9870c9e04cc1038e028267261c198804712fa256c4c38973071e23c4099896d071a12dc4a790e7131225e420b89828267261c32786690f021d0c39a895b12e60e3c4788053129e19d40ed897903662e92097c64f0cd21e243a98f3112d904ae2188374823f06d444340cd819a409208ec49b1d55044e2c28d3881d70c94075410f802e3a2a082c59114d104061b5857081ff00fc50140078c3a001a07ec58719e103e62118c7681ef420c0ac40ed8b1a1802075c591048503a600b827281c30dac6b640df8b0a44cc422897f063e13e206ec25f0271032e060846c81430f94317409da0ae0b5a04cc017008d02561368a1c81230e5c4604087945228ea042c0b3016a18aa041cecd0f3616d2008c51300210206151828a80df3a9c16a405d93aa04fa02ccbf105223012024c6a5003900fe02e8a010092161c02c89fb007e27cc0268e3480bb017402c803f0be219ac3c087350f121d4c3a18049055a014c0e3405d807e27cc02c8db913f5016601f89f30cd61e0439a80591c2227da02cc05913ca0174024866b0efe36d43c3875d0f021d844ad8a01010227fc2c2806e81033fec2bf895280b300fc4f9805d00920164416836f0f7a1df44308af513ee01be02e866b0f121d4c3bf8db5140201644f680490c961ab479889ff0c222f94207405d8092016400e803f13e620b42c3806f00ba279457a89f70d5a312430889d700e343fc3f3406f933620b43c98aeb0ee60e4c65d816280bb161c02e825918ca11ac01740598092016403789131c6a1dfc1c88db5133601c44eb83e51c5e0e4c43a407d85460e841c04071873e0f9443a406f80a606b202cc7bd0092014c5d3404d899e0972024c03f13e627e44fe403f807e01241e089fc8093012401f8e1313d901261f6840e807f00fc02683ef13fa20b4023801713ca38d4024877f0f1236d43a98aa10aea0e24308820713360f8c4c68aa31fe603fc71040498362012420f404d905a1dcc3de803f08ce005c01a403f9c6a28043c0875707de424c4fe4035808e27f2019c3dd02c5004645b88b9048e22ba004c0110066000c198800908462bcc01f804d16de00d468d4011801200cc00680110bfa1984430813b1c92096c3e98df306ca3f5c2928edf089901360198275001a00441198196807f00fc01980091d660044330800d009a00b411b8235226637cc0508fd72086149417a8f6501da1132026c03304ea00440cb403f80660044330843506c90046019800306620024281807700f201ac03a807b16de2bcc68d8d61188a031c1728011007e303c6b881eb01f6125201acef30ed90046004803304ea00d4001803f002214746b6403f816a02cc01982750c5100d603d8c5b016a01e43f788931d660bdc59d4033801a00242818423046200cc2d684130cb20cc4340803500ee01e403a807b16de2bcc68d8d611aba3114063883909261c5c38a8dfb216a303c1ac8d53007307b47b740358066161400682310cb2386c3dd4033801a2dc482880b30462065a006c3eb003a261c443800c802721bc85b400d801a3eb41f5801d08010036004800d159e003c2e58f6c801b0fac00e8fad001a002482182f706e62a245bf8ff70ad1003e6a58b110522333a006c3eb003a002489985ab0b0a2cac0078013001a0b4a009c2cb159e261a007d1330b561614595801d05b200360b98986801300341f5801d001201e403a82d700ea01e4830800f101100260068013085e11040048179160216aa004c013088210bc006836d00720022009c00d002614f42d5842f0fca2182009c013001a16ac5d485cb0c7e0a12009c00d07d600747d682751cda2a0c05680af0c4a10bc01f400d800a09d4019853d085e003405980b520e218a440787cf00262b0c0a786d28027211c64f90cb0c860c5c31e83930a6604cc01f833f108500362d383e10066004c00282750f761bf400682330c1214f402f842f000a23f401a853502f200fa01ac233006a158c4ec8974806b08cc11a8975179e3714706400d80261eec11985a7000a09d400680130f7608d4119837d07c21bf44df85688067004c73680a710c204ec81b8f23000a09d421783ed07c21eec2208233025a01347368c990156029c791803f06da3fdc3f38e4703b20d8a009c42f088200e42d383ed07d6001413a80131c0e40dc01a8a8306da00ca026c1e11272237c1068c8e806b169c01a4039804600a421040359cda32640028e1b06da00fa009c441085e13a401180050296017c5618b9d0f4a18f4009818502fe03fc09085c70072188401a803f802203aa01ac035150500e615984a3217615943fa80c3054a2c8201ac03315ca262c5e889d28067)) (q (ReplayFast.packedGroup 6 0x4600883230642003c3b1806b00ea00bc06c83e307960f7c3b490c90a06146c09c84bf0bde01642c98347068a0d0c5838d951af636246458c271a0e033c039849302ce1e9a02cc4bf0bde303402c804a80d70c841918089005e003c18f806b0a364582044c06b001e0c7c1908323012e004442a808920ca04a486c408990c602c41a8406b81120c8c190831f001e03648b085a900d5025e44683ef20d64582044c321063e003c8b0808907de0f8c83587d281130c841918763063e1904330801109fe0784412800f22c2091404480d90f920e1c42f4089863e16dc18f82bb1b82278a02ccb6b1a521a3c570404b8bca30d2008c0110fa60ef4407401186420c7c0078027044e0ef400883e3184a1f5430b4011876a0ef41908027044e0eec18f800f09ba176c10f80110a020f8c1f383cb00961a9c1af404b80d20c8c190831f06ae146407b802115a612fc166887f027231e42c9828c80230eec1de81c106420ed418f800f0cc213740eb8f7d05aa2bf463a80c106be0f2c00885190f8e3c52008c4dd09fe14b2007c00f06420c8c3b1800f0c820c8419180110096198426e86070c1a01e401784ff07960f7c561908b0a6604a40aa83770112318c32086070c1a0ddc16484ab063e12fc78a8f7d00ce03ba025c04b0c1a01e4446404b80f609ea011c60910d61832008c00f06460c8418f864109ba004404b9073005e0f8c1ef87630796181c3068769054a132401182eb0e4e0084165804b03b6085c06283bb034a20a45708ac70bca103c62e8d6680970c8c18f829b154a391a011c00f06420c8c0089073005e0c7c1f181390b6d0046007864119f6003c190832301b2097a007d0970b0e1654633866109ba003c00883b907661514595836080231374407804a801f319c26e909702a6161c2ca8661001e0da47828b2a801f0ebc2d2400d8136139c0fe800d0ada0c8c0a98fd30cc20da41dc809b09ce06e463a83230cc20d8c7f0800f07de2c8c628400f80522b4a006c09b09ce07f40068153064619841988503015e158c25584a7093a06fc0a6836f073e2a9c08083370a9238040348beb16fa20641dc840f1162003c65486f710820bbc0f4839d0e0a1ae46018058801b004421f815d001a198427481530a6e028c0ae809b1e1e05cc27381b90ac607f4014813d109205fc01182830bf904f60a983230052198405683a506d209c413f82f3027a219c1b1417f89ce158c0fe8153064600a4330884900460a0c00f402389ce06e41b180230052023405c916082e7198427481530a6e004421f8441085614f404d84e703fa0c8c0df839f1fee0cdc00b836905f23d142b685d71c0215e440c88e30cd61e0484c834082bb00a40c6825e8023028c04d84e70cc213a40a9853703fa008c01487a520f60574214842f085a0cdc464855700220e944248173031a00a47878b9304c105ce1d2815300520a0c2fe836b07560eb45678a9b1161004604d84e70cc213a40a9853720f60cdc46485570f4a10b42178429064600a41988c8106d20a0c82e80ad184a0bcc54d88b102e62df409e87e9002208b20b9c02b004600a45bd800c8147026c273866109d2054c29b81fd0a723f840a6409b82e600a404d817f014604c20bfc17302a605fc274907b013604c41f481390cc20cdc2db417f82e6026c461417381362ac40b9809b026205fc015831d06462fac1f9417f80520fbc12f4173813600ac0b983f51992054c33087a504d205fc27483230baa0da41d681530cc20c8c3d284e904d217541b485b900ce05fc1d58acf109622c20bfc4e9064617542fe417389d2054c191802b0cc205cc40f85fd0b7a0cca0b9c09b02a60c8c330813115660fbc4268be2813700ac01180290f1a026c62f8173156605fa0b9c4e9064600a40b9409b8136060c0c6c5a71c35060e014825f013714f41b5809a82ff13a41918c5f0b860c720b9c5bd2225026e19181530bfa00ac01480230f1a19843d28cd5094e13648898413013505c62f585a704a105b61c3832f097a045c462416988ba006a0afc3e10fa6104c2f18585020a25fa0aec4110f4a12b429940c583ee03120a3c7e306fd050e1b98b7f001d04fe3108304826b04d445f413d85a619f209ac387118904ce1c7803e81f7137c36d856081eb02d446d862c80b3016455540c78b0e18243058c9908c5029e2cf8a0080d735b4281833100ee01e403a807b18a634945c1806b18560d341a58d0b1afe3d8411581ed014e2f6407a81cb06ce068c2f885f50d8a1b7404285ad167d029e6b6850300d630ac1a380791a4a0d341a582e700ee3d840a780751706008c0128331014e04b484b85a704bd029e6858ccb170e1bac114406b80ea2e0c03c8d2500ee314c0118d6d066242d407d86b70d8604cc5ec806b069235fc7ac81c5039237b4647406b80ee314c85a86bd1cb61adc34b86e903d603ec03d8d9900ea2e0c03c8d25014e01ac0128d0b05ca394c5c3825b1e520af4585829d018e1d9c2288e9482670cc403b8c53216a1af472d86b70d2e03ec03d8d9900ea2e0c03c8d251ada072c01b834f1afa36847b083491a1630ec59f83c30b5a15ac6c6412f92b62d7c0998135130e25f4097811112b638d43c08701073104d64ad8823027a259c097811112b626244c1813512be04fc1228d4d0df61e2c71a8986827f04cc00e8986826b) (ReplayFast.packedGroup 6 0x64007802b03be023c07e8cbd1c52140404881db00b20eec25f802706ba17b46818c36804f003c00c802b03be023c25f81db0776137407e8cbd1c52140404882cd0c1a1b6c2d48094803338a402c801906da021a00cc05909fe009c031812501da011432e8085102a006430d4087801e13fc4d7805909fe009c0318045172a0964681408580b2137432e8c67010a0ca2031c02709fe003c714802b00c6016404383e3102a0f9c1e5865d0f56179425f8ad6810f016427f8027008a00ac41e84dd024a38a4007802f011216ec47d9057160a241c5fc8e1722660074169811d0b260db41d98d5f1a32353c1b8808681131974015812500b213fc0138045005e003c049816b0111024e32e802b024a016427f8027008a00bc0078093042e02264c68088812700ac092805909fe009c022802f01262abc853808f0fea0182049c65d09ba049402c84ff004e0114017800f012e37342978092812f00ac092805909fe009c022802f107a003c6f78dd9012733d4044cb191e65011626e80b110c6418c423865d1efd009e26e84ff024a00ac714800f00b220f43e580270f9a004477783a32292327a013c4dd1c52018c092802707ce0f2c402863d0cba328c0a385e50a6a1274022406980b2137432e8813065208d4589406380c601a406d81dc805700ac0ea812500ee016426e80890cba236c4098093065208d404e409380ee197471487d109fe277a044c06b0056003c27f89af005613fc03b800f16322e52037c06f077d01ae714805906d9011656b840e8057137402283cb07ce0f8c015800f0a0238a402c8be900d602ec58781fd120e06cc2b680c1216e03d2035c089001e01141f184bf1c521374280809107ce00b402c8be90bca103c049821f03a60b64188806b076e0a041508c5c812712fc40c833900d502466ef806901b60782044c04507ce146a022c00f09ba1404714805917d201dc044809301220fcc25f80450dfa16a42d3810b00ce0db42888095981a103a022c2d905a6074c7538044812338a40078059062639b41f9836d097e0ef41d981e1152a0b3c4628339003a02446a740939fe60ef404780530789022603b81af0112023c7f9888d077a0182044c09313120222049c1af00ee003c1f9802f0dfa0a9c0b483b305a5022600783f2810b37cc2ca8d3c80d717bc1b68d66801f01640078bb507da003c29c805906da179c6b640619daa0b6202fc02d0b2a017a007c00f07be0fa486c812301da01843d0802f00f2008a030c00f07be38a41f482a91546183401184690af61974157405f8552008a007ce2907d2017c09c85b70a7238a41f4805f0272003c1ef83ed09ba016486587cd0ff21f4443a8d0505320a9c83d858f15062a0431084010bce17e468780951309017e00783df07da017c63587f880bf38a402c83ed010a16da008c02f0fa22dd2007ce290a720fa402c800f134e017c0308c090021018602f90d907da20d41ef8e2907d201ac3c6405f8a72003c4d383df09ba017c32e84050c6637cc0a587a11bea15b202fc05f07da179a02fd0d90a72003c4d383df07da137471483e90246151431e825f20d608cc044805f157e018429a8b5901260bd416a409380b20ea40618f85070502261f684dd0a72003c091906b0a8a18f41d783e9089a1cbc044853503362d743d8408987da097c11981230a72003c4d383e900b2148c3788b5d153d021602382ba801f003c21683ed0a7241ac04285211b4d021626e853e801f41cc02c83e91c521044007801108760fa4714806b854e3142008ce4f1fe2024c3d982d0801f0fa409c84110826443c217842d1c2e0f7c29c805903ea080c0ff8fb30f7e06541c1840102861bca006c00d003e0044007866109ba345a02cc00d003e004433084dd1be641ac5be889c801b003c00684dd029e01ac20286610022007c02c836b05fd01ae035800d003e3ccc42a822680d7003429d814f09ba0fa4044850080b334c4322400d801a43640078059003e004484b8d31001a14e41f4866109ba10cc2ed90571fee01ac55687c50d4242ac2b18c1080d71374330800f00b2007c00890971a62003421985db20ae3fdc11e8b1b0a720fa42ef806b06d214cc45a83a71716104478a406b801e198400683e90022177c26e8059003e425c69884330bb6415c7fb823d02aa070c41e80610bce01ac20887f501860e9409f406b87d204e404b4059801a14e426e907b02a600448398bf4801b021402c80670146003409c859300d612fc1a68d6680d712fc5ea8b07184e0594471400d8136028c13e80850022003c1f19073005e054c062806b0692023c00685cc818b00440078fd30766099416940a38136004433084dd20e6028c2fe87c2814741cc33083af16621f0a00ac66102a6139c00a83688137007c008800f0cc2137404d83e3212e165c82b823d05a60ee41d9804e8137007c008800f0cc2336c84b40978c422a0c200887b06e61cea02cc059011341cc008866109ba13fc29988b50796443426e909717ea1b4404d4059a0e6007c008866109ba054c1e883f3005e415c2858058810b007c2f7406b87720b6200fc08520e6007c0a980d8803f004484b808500d6162c26e85bd0cc22cac00f40858022169c84b406b87da198400884dd0b7a16940a990970b16162400785ed028a044c38c8895010a248202cc09b0251))) (q (q (ReplayFast.packedGroup 6 0x27441c78d4881cb00c407885a9097e103c0528d6d17ce35ba05ad07104b617b411a8758804700c407d83e7016a316c07885a901fa1f84011819100e5008e01880f101e602d407d80fd020216a425f840f004616a406f80e482032414776402398b60f9c3f084e1005e161c55480231ace3acc62e4023831e05f438f90d113520b3401140fd806203c42d480fb024e0f9c07984bf1c5202d42c3840f0466096481581810046183c2528fe1014a06443a68b0c81f700c405a80f301e2103c07d84bf0b52096c119823500ce0db48158181181a2e3416085c881f700c405a8c5b01e2096407bc00f0a8e2e5205ac0f100620ab400780b506da151c2d48d6c816b103c01880f1055a003c33587870e3a03cc25f821b043a049c032906507ce1bf42d4877d02b603dc1fd80b5084d03de2b38b0c81b702bc26f846f01b503ce1f7803081e303cc018801d01e2014c15640f5937a12f2079c0f3010e00c400e83e50cf6316c0788053137a12f4657816281e700c42c3867b1f5a0074078805304321194028841b047e03cc26586490cce1e047ed84bc81e72a2c546853081e303c401887730e6e1ef2078c031003a0fbc018872d01e233e433587810e6a3b0c0438e1109e6327426580ff0f7a0e3c3e885bd126503c60cc86490cce1d6c077c12f01fe0e3c6c0891681db1d841b188ff1ff623f201ac1a7010d00c6023809d006a00c40238cee806300c409c851b07e500c60e282bd011e03bc0b0821d1fe603b42f7803107720ebc0c4816f1e9e203409b403195e62dbc63d80310c4e0ff2077c5ef13d61524007854681db06142f7807281934294039803786da05e40c2818b02c22f646478c2b170600dc0e680c903ce03cc1fe838d1cb903962e5828881c711a46ac40df8256345206dcad90ab503162078079097e3cd46554087818a29ec4fd80db0132021a06dca7b018a19247418a78818b29d406289c3071a27ea065ce490b0e008c81c80cb0421034e2d480de818b031453d8053003a27ec1c38a311c6a1e243a98a511116096465787eb07c23cc420740cf842e34d2066c23315520ad2063cc5b1682229a062c935071e27ea05dc58d000e1bd4342860880bf009c02f40b58d7e0e1c4e8404b8096163455a40b39d9e0122058cf711b5a296a03ccf3500f1029e0998936814b01cc606409d938e00fa04dc0b1016a15ba03fc3e7121d01d604e8585063e34041288074807300e41ce406380fe161432f831f0c8a026c0318d0101470274270406380fe197c031409b8cbe01fc03a806380c6043a03ac65f0b0a01fc680831f013a078c01f809b00e9027612c83148137014c18f866b01360e3c4948821125d026e326831f0c8a19ac3bf8db50ce20e4c1bf810d166501d632f807f063e01d47ba407f807e19ac3c0838700fe1cd404bc5c5145901fe03f867b04b200fc1c3885f16a502561f7802280ff20bc01f407587da01d42938005007e197c03f8063863e0dac00b839f00c501fe33587810df209141c3873506d605b446286351dc612f203ac03f0cd61e041c3873507da01d468088531c22213a03ac5e30cbe047c2c283e10a4e09641f6803f070e0014437813b020637a455d810d06d63994462854317c1018e4cc8a8e80731c2401c404380c6029201cc0630d51004e031830c801316a46584005910e09042c285e3012a44dc00280131aba041404b80090899004e04a85e300263eb2004c5e3000a2bcc21c8d670012358425281ba8013034c24785e30012010c21185ad10720f0c38987170e2a1c8434b8dfb00ea0c7c21a879506a601dc68d8d530072311203ac3ed0bc6161432f85c301361eec59980750a962dbc22b855500fe033204dc33101e204240868a99181e31145e381eb02ca0502009c5e30b0a44dc0028af304fe04141f584230cbe316c25083e1086a004c3dd81e30212043454c846d0046303c6228bc720563b440b282bd129a2dba04ac5e30129025e2f18aff012b10ac6b640938a8e01642a4409189c2196c280408384da020a044cead0a99021e1c38a30810b0f4c1ed85e080e7019c6b6806501c631ec07290a502f6303c0f380731a5e2dbc15e82c721123b3c65a40798cba437a039c161214a061c5b7903507fe2f1a036c6b304a61d3c7da406b8c321ab2034c2090ae9018e44f866b0f021d84034889f1122226404c806280d31e04394882b100601cc036838f0fb6014c23e887680c721741c380fe80bf0aac23380c680af2ad4025c2ab0a1901160228139057a16641314045809638d43c087570722015c23f8e350f021d5c1c682bd0b32011202bc047071a012c71a877f1b6a0af41b180e91542005c27e404b808e0af402b8aea808b188c053402b874a2922013c07900f602cc05a8d088033017c12f400f804e1974015801903be023c0078e2909ba140404881db2102071402c806b008a161425f852b077a204c1da8069020e012c2c982771a9e1b9c460404b8a06007416685a915e62f1c15f8c452022303a022c02b0032076c10b800f004e19740ef808f1c5201641f9881701f60f2c0ab8b0f1d4217bc18440279c5201641b6802b0032077c047800f1c521374280809103b6016401384bf0bda44cc1de82851d66103c4588c5d181a147413b402780321374007802b03be023c1f983cb004e38a42808091097e320c025402789ba) (ReplayFast.packedGroup 6 0x2c0228053003a09143358781002a01645008025002a002c021804500a604440278c4280b319ac3c08649007e00a40a881110656013c6958a5511be105c10e8090809f132c2678087193a439c10e8094808b19ac3c3875d000a03bc0cc404380361dca00ac66b0f0e1d74002812f195a2844532888514c5001600580030cd61e043bf8db5000a019418f8043002a00d40764043863e16140318043212a03a200ac0651fee0c7c64f8005001641740278015008a18e41fb4015823204c43358781048a08cc02c801516f1016626681310c42150c0128bdb00b2242a027cff720ba0e7c005812f06d6013c1af804518420efc0bb8de3222d0116022813880cb1ef4002c00b000a0dac156806500a6007412281350cd61e045eb802901fd019600d8c1b063e3fdc7328c9f0086021c15381af16f2002618f866b0efe36d43c08761034e29bc4cb8a70800b001403280090016006c18f8ff702920e7c332819300a61e7c164801c80cb002c00480430035002604381c5007e0e1c0328a2c800b002c60d80750b0a018c00290950132007425f8245007e0e1c35f80091acd026664e85eb001501d660d866b0efe36d401f8ebd070e3b3451b40658cd61dfc6da87810e861cd419887770f262a844c8903280b30e3c27e404380e601d2020ccff016100ee01d83ef001500ee00583ed001600741568863081e008c00f806307aa010425f86210bda0f9c37e80db0076019459b8c150c2624ea020c8630efa00f61f386fc8003083c000400b80b201ba000ce350f0e1b94001838f07160e7438287070daa010c020803d0002002c12b829480df03fc0018cee80b3000c71a87810e8601bc02c808d1cca306c0cf8087206600d2046c0031d9603fa037c003179a000c53f80031c6a1dfc6da87870eba04bc0468087017e01bc2bf8a3514fa02641c98e36813306cc03e88bd034205a41c086430c7a190410582811f8618b44138085183e26345ac408d800600c471a87810f260e4c0378a3502d2037400186b307d22982037c0031c6a1dfc6da878f142d01660018bcc808f06cc79540458d9216aa001c66b0f021d5c25a8139000601640378047008a1664732808d015e17ec08d8ff2811b0e7c18f8c810a8217bc0704003808a01640238d01000600fc33587810eae424c1479169048a23bc28582a701030f8c48740598cd61e04001803f0eae01642068387015a45a202cc66b0f02000c01f8399070e2ff4056400385720114037803f008e16642f7800300b22852001c06f0b3217bc022803f008e000c02cc05901260ee46b6405986d632d4127812e800701bc2cc85ef008a009c02382bd05b20b4c04690a5054a0aa402c816106d61d7c65a8d2f15e6030c56d800705be2cac0014059808a02640378047012602bc23080590ace369a037c06f0102011c022836b016e009c04c80b517ee02ac65080b9014a040c58e40b5813202d205bc06f007e19ac3c0875721260a3c47740b5810e0fa4037803f0cd61e043ab819d12322ecc2bc804c80df02040228d65008a0fa401f80470cd61e041c38081022204841cc8245049e285483984f70766258c18f806e81030fa401f866b0f02011405a80b7010204441cc8245142a17ec1de898c81030fa45c8808f1fe6077c1de81ab035e023c7a78061010102de02283e9016a00fc3358781070e2e440478743118a192474180b70732044408b8ff303be28ac0cf81f1077a3d3c03082a5051608140d8844f0aa2021a05bc045016a0fa401f83870c923a0c4628b91048a093c28580ad12c634ec04383dd055206c401740b587d202be08c803f0cd61e041cc824f11d619ac7de8780815b093c4b240ab85520f1a052c6390c09014602880b7010d028e00d89aa808b0114023866b0f021d5c125859f1396005c4d68387007d02560d98fc30ffe00e403e883d0476235a048d0e7010d00e60d982ab0702252c0d487e2806b00d40488a6100b20dbc540866b0f121d4c536864d111e0cc464b86ad0aea3854177861501ae189c01c4091806a024418f8a670cd601d43c0877f0e8a298a048c0731fee0e7c7328299033e0f9c43a83ef010e024452b84010bed0246043831f0cd61dfc3c18db501223b342298a5481231e64043403594fe299400f8a71150a03fc335831f071e0e7c49d8bc1006901ce680831f0146170a037c08f019e0df41e781690101004e1cd80d10025019e766891c80ab36142a740378046281401885a901e100a608b802584f20542011c05500ce03c402a8031004601945818025032216a46d340258b5201ca011c02300aa03c401888631bae429412d88bb00ca0244055853b032201bc2ac402381e201540118031081e0094014802d0b1608cc11a825900ca02b405580af01ce00dc04a84df15d20fbc6ff846f1f662bec29d80b51f9e06140524095837a2a7c1c28362806f03c411980310b1600b40c0809500aa03c4018806501ce02bc852840f046a162c01684df15d237fc07280a5032200da072ca8d0bd9015607980e5004619ac3c4875301f60db425f840f071e23c449388a900aa44d207dc36d097e103c45f89d115de15dc02a88e681cb00c41f780e5004600c407885a9097e103c33587870e3a03ec2138da107f6063c0be83b9075e1bdc6138d43195203f45838cb71a0d03f62e5880d050219bc12d40fb881e)) (q (ReplayFast.packedGroup 6 0x12fc01185ad0bda3692004c989000a014c027800901060062027c4531cb1012600a801f1389011e1b685491ac5000e01f80470006012403d83d90021011e01f8046805700ac002404d8a9611c2025c54b08e501262ae8086808f157c04340458ac2021a021c563010d01062b28086807f06cc043403d89d6021a01dc4ed010d00e63298790806f226c025403591360172019c39f0e6500c60af8a06805f151c2df402b8afa0a6483b400180022a02014c001096100960008a82804700042c940218002100200fc001045d007600088a08037000453940198002283a00ac00114ad004e000893c801b00044e6400b8002287a004c00112dd001e0008a66800b0004542400393e2021a000c03f001a001c1c383ed0002000c004800d18b6014c002801d04b2002c07b84bf0bda1afc011836b1acd001e003800b1735001e07f80070cd61e04001800d00160024029801d048a00940888029026a0964000858718b6013404382150152038c356856f0c2201c2003c00b0006003401f80050c920024029801d048a0af4097866b20d21e1c3728387146e2164504806b04da1d44003829505c2004a006c00b0119000e001800b15d5000e001800b000a04bc4f789c91359000e0058003132a00340058009000a000462d85870092073c108801507920bc422f8aa9003204b4010808b1da21f4c0158c29017a391c17d8e7e8033173c38780c30056448c3cf40158016000400280490196002c0008005009208442c38c5b08d61f9c3fd84690012003476781810c1632641818dd30f3e2d742a18e6d01a90036006800301390036000867b1d9e187a005c00b001a0fac00a80010016003429380091312316c4cf82b115521eea00ac0010016003429380091312011a006c005002a003483090431ba6098c004800102721bd41d98162801b0014004800d0032179c00a800b000204bc13184d7004e21f41d7803280332034142828714d5005600082ab00120714002812f0bce009c01c866b0f0e1b941ae80151e9e006200ac24505560af42f8830706220b3c149829704920eac34e8d1a801b005c000400b8002002c00b80308017002400280011312002c059860b03020c0c3fc400980de00fc0008773000a017c3da400784da3afc71c4005800a00540064005800600140048007000216340db801a800f0014001800700620fa4000858d010e007c71a825d009a135452c401f800a001c01880010826197471a877f1b6a2a843088334803700540018005101500560008a25000a000c004c0071c6a1dfc6da8e37146a0e5c50b400780120c7c0028003132a000400a80070012001400d8003014e0c8c190825f04ce3d1c50a401b8b1a33ec32183dd06f500560048321000a0372004c005002a135c335877f1b6a00042c6800908062a2a004c01b07d2000400a80090b1a197c32284cb0cd61e043a1808709a215342a7844f033e399420d401b80120014000858d000e005432f81150c8a132c335877f1b6a1e043a185ef002e176408282fd00a10056000866b0b1a197c32284cb002a13b43bf8db5154218445518174802b1dfc6da87810e86021c2a6844f08063e32006c00509ad0026000858d212a021c32f86450996097433540058002316c002806302be19ac3c087431682140c32f83310b1a16b40048fad01b200341f280a102e217ac1bd87e720563b3c112827d0bba132c5658087089e30ac6928d0b0aa60b9435d400d8cbe03147ba834500f1002600485a900390026000800500c6002411c8c5b0b450026000800500c6002432f80170b3603d4043400b9c921cb2004c3e3018d0016002840f0046000406f8009001612fc03c8541019203e2005c001000a19ac3bf8db5080602ea004c5a900c900160008c5b0bc6001409d83eb18ca0fb403280430c9219a43c08735007e0e1c04b400587da019402186490cd21e0439a803f1f7e0e344dd4001800a002c000801500c6007c15640018002001400481c500750026043801500160014000867b0cd61e0400487890ea61dfc6da87430036096402980ff001a0e1c19e84d514ba081c02a86bf20ca13fc58b401b954213f41c3838d1f820112006c0ff070e28bc00f89748013002c00280010cf600547328d01003606bc01e4001802a001400580010f7a3fdc73281b90cf6218c11983e7005d00060438015000a000401b800d0011000601a80150cd61e243a9877f1b6a0cc40978363057a1e4c55085750ae601a41778000806b00d41b18037802a0014005831f1fee033433d4035802a19ac3bf8db5000a13c400186ad09fa0e1c01a8067123d0056002800b07da008a002c00b000a005415680ff1c6a1e043a18735071e01640328037140e0fac1f0804f00ea021c26d804080eb1df464e86fc809f2f0c49640378016001400a82ad01fe38d43c4838f070e01640328245006e014c3de892d0fba1ce40698932806f00dc2078e350efe36d43c086f90c92384c5138a0d149e249c18c8d4d043a0444873804f010e1dd465f85f31541019644380f080b33af4500838f0c92199c3c0873500b203c41228a6502a2044449d8053009e13ca02cca01071e192433387810e6a29941f585e3140e3b0c70880871262220c1104045940223fc1c680a2808719641188274802b0054002812f01fe0e1c504866b0f0e1d7451c40158086) (q (ReplayFast.packedGroup 4 0x24000801f00321d1c3b28ff7002e00aa00cc01f033e006400b8004803f01dc00f801507d23fdc64383f9012616fa00fc01500da001a00cc4530aa10046047898d03be322410e83b500c20dfc1938081025900260048003807e000c03e883d0032026c00f84a3008a00f401d8010803f000c01f807d107a006404d81470c860c9c1928763008900660208043109100264c4800500a6002402d8019004600542298e59004a281c68080308033014c4c480050032114c00a40198012016c007898900a6001400a80071ee21cac23d4009931200140298009001e007c019801907da12fc011801508a6364c026804b00420304016828101090086252804c803300240298989004a008431083ed003100ce7fb807320ba00cc221401f8012003c31e8c9f003e0564331401f8c7a327c075807e8013014c4c48005001218f43238c9f008e01240278a0701d6007c00a89a108a60e4c0448670809f0014012804f002901260a48050808f008c00280490cba0094010862100310026029805510ca014c02a8009004a011c18f8fd10b85011e0298055004612fc4c48005008e087404f8763002a114c6c94055801200940298989000a0f842f1804b002a114c6cd4051873e34044d040098b5a00247fb8e65063e34040a4833720ba06ac5bc900e8033) (ReplayFast.packedGroup 3 0xff00520e3c1c68013001a000c003800f000a004400380011cca002a000c01508a60024000857d0caa006c31a83170a9a0dfc3a483930f3a38ba008c007003a0042007c2ab1f96009c1c0864100ad001e0048001002e03fc00c80050afa007c0478007054e29ac1d98060800f0024000819f002e03fc00c80050afa007c03b800f0016001c32a83190041003e00783e9190e00ba010c4cf1c4a40ca00fc0050016195418c801b802a114c3a08039099e006c0078006803306ac0cf82ab003211148b8844f0c2215443a4879d0cda1944012894b0069006600b8393001200041ae8037048a1c948b48796802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30668 : (runProg 6 (evenMask 217) (s30668,get4 s30668 0) p30668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h47 h48 h52 h56 h63 h64 h66 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s30668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4242 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,Z7241,Z1770,Z1770⟩,Z2758⟩,⟨⟨Z268,Z4602,Z268,Z268⟩,⟨(R Z964 u84 84),(R (R (R Z5860 u56 56) u120 120) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1951 98),(R Z7470 u44 44),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3333⟩,⟨⟨(R u65 Z421 65),(R (R Z4934 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z6872 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7621 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3579⟩,⟨⟨Z584,(R (R Z5185 u84 84) u124 124),Z584,Z584⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7031 u44 44) u47 47),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z7821 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4297 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z801 96),Z5526,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1817,(R Z7281 u52 52),Z1817,Z1817⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4724 u56 56) u120 120) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1050,Z6751,Z1050,Z1050⟩,⟨(R u71 Z2016 71),(R Z7510 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨Z467,(R (R Z4976 u56 56) u120 120),Z467,Z467⟩,⟨(R u121 Z1276 121),(R Z6891 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R Z7669 u44 44),Z2226,Z2226⟩,Z3663⟩,⟨⟨Z609,(R (R Z5219 u56 56) u120 120),Z609,Z609⟩,⟨(R u96 Z1581 96),(R Z7080 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z7844 u44 44) u52 52),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5669 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1859 98),(R Z7355 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),(R Z4811 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1078 30),(R Z6789 u44 44),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2078 u112 112),Z7552,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3441⟩,⟨⟨Z514,(R Z5058 u84 84),Z514,Z514⟩,⟨(R Z1365 u28 28),(R Z6930 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7723 u44 44),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3733⟩,⟨⟨Z650,Z5288,Z650,Z650⟩,⟨Z1659,(R Z7130 u28 28),Z1659,Z1659⟩,Z2646,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4414 u124 124),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5776 u56 56) u120 120),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1902,(R Z7413 u28 28),Z1902,Z1902⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z364 71),(R Z4896 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z6832,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z7590 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505⟩,⟨⟨Z546,(R Z5103 u84 84),Z546,Z546⟩,⟨Z1389,(R Z6980 u52 52),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7757 u28 28) u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3803⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5335 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1741 98),(R Z7186 u52 52),(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2665,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4248 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z762 48),(R (R Z5428 u56 56) u120 120),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1788,(R Z7252 u28 28),Z1788,Z1788⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z287,(R (R Z4638 u56 56) u120 120),Z287,Z287⟩,⟨Z969,Z6716,Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7479 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R Z4942 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u32 32),(R (R Z6878 u44 44) u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z7627 u44 44) u47 47),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3611⟩,⟨⟨Z588,(R Z5193 u90 90),Z588,Z588⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7046,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2541 121),(R Z7825 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z5540 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1845 98),(R (R Z7287 u44 44) u47 47),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z4748 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,(R Z6760 u44 44),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z7517,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z5012,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1282 u90 90),Z6896,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2233,(R Z7690 u28 28),Z2233,Z2233⟩,Z3672⟩,⟨⟨Z626,Z5230,Z626,Z626⟩,⟨(R Z1605 u127 127),Z7090,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u98 Z2602 98),(R (R Z7851 u44 44) u52 52),(R u98 Z2602 98),(R u98 Z2602 98)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4362 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,(R (R Z5699 u56 56) u120 120),Z876,Z876⟩,⟨Z1863,Z7378,Z1863,Z1863⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z336 7),Z4839,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z6799,Z1103,Z1103⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7561 u44 44) u47 47),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3447⟩,⟨⟨Z522,(R Z5064 u84 84),Z522,Z522⟩,⟨Z1372,Z6941,Z1372,Z1372⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7730 u47 47) u52 52),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3739⟩,⟨⟨Z654,(R (R Z5304 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1680 u34 34),Z7138,(R Z1680 u34 34),(R Z1680 u34 34)⟩,Z2651,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4482,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z921,(R (R Z5793 u56 56) u120 120),Z921,Z921⟩,⟨Z1911,(R Z7421 u52 52),Z1911,Z1911⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4907 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z6837 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R (R Z7594 u28 28) u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3519⟩,⟨⟨Z557,(R (R Z5113 u84 84) u124 124),Z557,Z557⟩,⟨Z1393,(R Z6990 u52 52),Z1393,Z1393⟩,⟨(R Z2449 u112 112),(R Z7762 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3821⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1749 98),(R Z7198 u44 44),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2715 u84 84) u120 120),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4266 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z776 48),(R (R Z5470 u56 56) u120 120),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1796,Z7258,Z1796,Z1796⟩,Z2825⟩,⟨⟨(R Z294 u66 66),(R (R Z4683 u56 56) u120 120),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z982,Z6735,Z982,Z982⟩,⟨(R u7 Z1987 7),(R (R Z7486 u47 47) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357⟩,⟨⟨Z440,(R Z4948 u90 90),Z440,Z440⟩,⟨(R u96 Z1210 96),(R Z6883 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2217,Z7636,Z2217,Z2217⟩,Z3642⟩,⟨⟨Z592,(R Z5199 u90 90),Z592,Z592⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7058 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7832 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4308 u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R Z5563 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R Z7297 u28 28),Z1849,Z1849⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1067,Z6774,Z1067,Z1067⟩,⟨(R u48 Z2035 48),(R Z7526 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3415⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z5025,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1341,Z6900,Z1341,Z1341⟩,⟨Z2238,Z7698,Z2238,Z2238⟩,Z3696⟩,⟨⟨Z632,(R (R Z5255 u56 56) u120 120),Z632,Z632⟩,⟨(R u96 Z1640 96),(R Z7097 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2629,Z3990⟩⟩,⟨⟨⟨Z156,Z4386,Z156,Z156⟩,⟨Z880,(R (R Z5729 u56 56) u120 120),Z880,Z880⟩,⟨Z1874,(R (R Z7392 u44 44) u47 47),Z1874,Z1874⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z340 7),(R Z4847 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z6808 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2091 57),(R Z7568 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3472⟩,⟨⟨Z531,(R (R Z5071 u84 84) u124 124),Z531,Z531⟩,⟨Z1377,(R Z6955 u44 44),Z1377,Z1377⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z7737 u28 28) u44 44),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3760⟩,⟨⟨Z679,(R Z5318 u90 90),Z679,Z679⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7156 u52 52),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2657,Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4504 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z5811 u56 56) u120 120),Z935,Z935⟩,⟨Z1921,Z7439,Z1921,Z1921⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z387,(R (R (R Z4918 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z6844 u28 28) u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z7601 u44 44),Z2136,Z2136⟩,Z3545⟩,⟨⟨Z576,(R Z5153 u84 84),Z576,Z576⟩,⟨(R u30 Z1449 30),Z7002,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2453 u127 127),(R (R Z7768 u28 28) u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3830⟩,⟨⟨(R u71 Z733 71),(R Z5378 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z7213 u52 52),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,Z2719,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4282 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z790 96),(R Z5501 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1813,(R Z7274 u44 44),Z1813,Z1813⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z304 7),(R (R Z4711 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z6743,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z7496,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375⟩,⟨⟨Z459,Z4969,Z459,Z459⟩,⟨(R u57 Z1239 57),Z6887,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,(R Z7647 u28 28),Z2222,Z2222⟩,Z3649⟩,⟨⟨Z596,(R Z5204 u90 90),Z596,Z596⟩,⟨(R u63 Z1571 63),(R Z7072 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2560,(R (R Z7838 u44 44) u52 52),Z2560,Z2560⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4330,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R Z5581 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1855 98),(R Z7322 u28 28),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),(R Z4793 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,Z6782,Z1074,Z1074⟩,⟨(R Z2053 u56 56),Z7546,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3425⟩,⟨⟨Z503,(R (R Z5048 u56 56) u120 120),Z503,Z503⟩,⟨Z1359,(R Z6922 u28 28),Z1359,Z1359⟩,⟨Z2270,(R Z7715 u47 47),Z2270,Z2270⟩,Z3713⟩,⟨⟨Z644,Z5277,Z644,Z644⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7105 u52 52),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2642,Z4014⟩⟩,⟨⟨⟨Z163,(R (R Z4409 u56 56) u120 120),Z163,Z163⟩,⟨Z897,Z5755,Z897,Z897⟩,⟨Z1894,Z7404,Z1894,Z1894⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z344 7),Z4878,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6814 u44 44),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),Z7583,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3498⟩,⟨⟨Z541,(R (R Z5080 u84 84) u90 90),Z541,Z541⟩,⟨Z1384,Z6966,Z1384,Z1384⟩,⟨Z2339,(R (R Z7750 u28 28) u44 44),Z2339,Z2339⟩,Z3778⟩,⟨⟨(R Z699 u94 94),(R Z5328 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z7168 u44 44) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4566,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R (R Z5832 u56 56) u120 120),Z943,Z943⟩,⟨Z1928,(R (R Z7449 u28 28) u44 44),Z1928,Z1928⟩,Z3321⟩,⟨⟨(R u1 Z396 1),Z4927,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),Z6864,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z7614 u44 44),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3564⟩,⟨⟨Z580,(R (R (R Z5169 u56 56) u84 84) u120 120),Z580,Z580⟩,⟨Z1487,(R Z7020 u52 52),Z1487,Z1487⟩,⟨Z2507,(R Z7780 u52 52),Z2507,Z2507⟩,Z3839⟩,⟨⟨(R u71 Z742 71),(R Z5393 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R Z1764 u66 66) 98),Z7222,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,(R (R Z2741 u54 54) u61 61),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4243 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z7243,Z1773,Z1773⟩,Z2761⟩,⟨⟨Z269,Z4608,Z269,Z269⟩,⟨(R Z966 u84 84),(R (R (R Z5866 u56 56) u120 120) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z7471 u47 47),Z1954,Z1954⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R Z4935 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z6874 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R Z7623 u44 44),Z2189,Z2189⟩,Z3608⟩,⟨⟨Z585,(R (R (R Z5187 u56 56) u84 84) u120 120),Z585,Z585⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7032 u44 44) u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),Z7822,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4299 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z806 u112 112),(R (R Z5529 u56 56) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1818,(R Z7283 u44 44),Z1818,Z1818⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u7 Z316 7),Z4734,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R Z6754 u28 28),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R Z7512 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨Z470,(R Z4977 u124 124),Z470,Z470⟩,⟨(R u121 Z1277 121),Z6892,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z7671 u52 52),Z2228,Z2228⟩,Z3665⟩,⟨⟨Z620,Z5225,Z620,Z620⟩,⟨(R u96 Z1582 96),Z7082,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u98 Z2589 98),(R (R Z7846 u47 47) u52 52),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R (R Z5677 u56 56) u120 120),Z859,Z859⟩,⟨(R u98 Z1860 98),(R Z7357 u28 28),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z333 71),Z4821,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1079,(R Z6790 u47 47),Z1079,Z1079⟩,⟨(R Z2079 u120 120),(R Z7555 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3443⟩,⟨⟨Z515,(R Z5059 u84 84),Z515,Z515⟩,⟨Z1368,(R Z6936 u28 28),Z1368,Z1368⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7725 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3735⟩,⟨⟨Z651,(R (R Z5289 u56 56) u120 120),Z651,Z651⟩,⟨(R u1 Z1672 1),(R Z7132 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2647,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4416 u124 124),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5780 u56 56) u120 120),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1903,Z7416,Z1903,Z1903⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4901 u56 56) u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z6833,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z7591 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3506⟩,⟨⟨Z547,(R Z5105 u84 84),Z547,Z547⟩,⟨Z1390,(R Z6982 u28 28),Z1390,Z1390⟩,⟨Z2438,(R (R Z7759 u28 28) u44 44),Z2438,Z2438⟩,Z3805⟩,⟨⟨Z705,(R Z5336 u90 90),Z705,Z705⟩,⟨(R u98 Z1743 98),(R Z7192 u28 28),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2695,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4254 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u48 Z765 48),(R (R Z5451 u56 56) u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1790,(R (R Z7253 u28 28) u44 44),Z1790,Z1790⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z288,(R (R Z4640 u56 56) u120 120),Z288,Z288⟩,⟨Z971,Z6724,Z971,Z971⟩,⟨Z1977,(R Z7481 u52 52),Z1977,Z1977⟩,Z3352⟩,⟨⟨(R u65 Z430 65),(R Z4943 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u56 56),(R (R Z6879 u44 44) u52 52),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7628 u44 44) u52 52),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3613⟩,⟨⟨Z589,(R Z5194 u90 90),Z589,Z589⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7049 u44 44),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2542 121),(R (R Z7827 u44 44) u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z5547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1846 98),(R (R Z7288 u44 44) u52 52),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z4751 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R Z6762 u52 52),Z1058,Z1058⟩,⟨(R u71 Z2023 71),(R Z7518 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨(R Z488 u66 66),Z5016,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u30 Z1294 30),(R Z6897 u44 44),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2234,(R Z7692 u28 28),Z2234,Z2234⟩,Z3675⟩,⟨⟨Z628,Z5231,Z628,Z628⟩,⟨(R u96 Z1637 96),(R Z7091 u44 44),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7852 u47 47) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4374,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,(R (R Z5702 u56 56) u120 120),Z877,Z877⟩,⟨Z1864,(R Z7379 u44 44),Z1864,Z1864⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),Z4840,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z6800,Z1105,Z1105⟩,⟨Z2083,(R (R Z7562 u44 44) u52 52),Z2083,Z2083⟩,Z3469⟩,⟨⟨Z523,(R Z5065 u84 84),Z523,Z523⟩,⟨Z1373,(R Z6942 u44 44),Z1373,Z1373⟩,⟨Z2295,(R Z7732 u52 52),Z2295,Z2295⟩,Z3756⟩,⟨⟨Z657,(R (R Z5307 u56 56) u120 120),Z657,Z657⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z7143 u52 52),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2652,Z4062⟩⟩,⟨⟨⟨Z194,Z4490,Z194,Z194⟩,⟨Z922,(R Z5794 u124 124),Z922,Z922⟩,⟨Z1914,Z7427,Z1914,Z1914⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4911 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R Z6839 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3521⟩,⟨⟨Z573,(R (R (R Z5135 u56 56) u84 84) u120 120),Z573,Z573⟩,⟨(R u96 Z1426 96),(R Z6994 u28 28),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R (R Z7763 u28 28) u44 44) u47 47),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R (R Z5361 u90 90) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1750 98),(R Z7200 u52 52),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R (R Z2716 u84 84) u124 124),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4272 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u32 32),(R (R Z5485 u56 56) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1799,(R Z7262 u47 47),Z1799,Z1799⟩,(R u63 Z2836 63)⟩,⟨⟨(R Z295 u66 66),Z4696,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z992 u28 28) u52 52),Z6737,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z7488 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨Z452,(R (R (R Z4949 u56 56) u90 90) u120 120),Z452,Z452⟩,⟨(R u96 Z1222 96),Z6884,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2219,(R Z7639 u44 44),Z2219,Z2219⟩,Z3644⟩,⟨⟨Z593,(R Z5200 u90 90),Z593,Z593⟩,⟨Z1553,Z7061,Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z7834 u47 47),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z5564 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,Z7300,Z1850,Z1850⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z325 71),(R Z4768 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1070,(R Z6777 u52 52),Z1070,Z1070⟩,⟨(R u48 Z2041 48),(R (R Z7527 u28 28) u44 44),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3418⟩,⟨⟨Z493,(R (R Z5026 u56 56) u120 120),Z493,Z493⟩,⟨Z1352,Z6910,Z1352,Z1352⟩,⟨Z2239,(R Z7703 u52 52),Z2239,Z2239⟩,Z3707⟩,⟨⟨Z635,(R (R Z5265 u56 56) u120 120),Z635,Z635⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7100,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2632,Z3994⟩⟩,⟨⟨⟨Z158,Z4388,Z158,Z158⟩,⟨Z882,(R (R Z5740 u56 56) u120 120),Z882,Z882⟩,⟨Z1879,(R (R Z7393 u44 44) u52 52),Z1879,Z1879⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z341 7),(R (R Z4856 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6811,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z7578 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3489⟩,⟨⟨Z535,(R (R Z5073 u84 84) u90 90),Z535,Z535⟩,⟨Z1378,(R Z6957 u52 52),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7739 u28 28) u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3762⟩,⟨⟨Z680,(R Z5322 u90 90),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z7163 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4506 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R (R (R Z5814 u56 56) u120 120) u124 124),Z938,Z938⟩,⟨Z1922,(R Z7442 u52 52),Z1922,Z1922⟩,Z3317⟩,⟨⟨(R u1 Z389 1),(R Z4921 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R (R Z6846 u28 28) u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z7603 u52 52),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3546⟩,⟨⟨Z577,(R (R (R Z5154 u56 56) u84 84) u120 120),Z577,Z577⟩,⟨Z1461,(R Z7007 u52 52),Z1461,Z1461⟩,⟨(R (R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48) u64 64),Z7776,(R (R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48) u64 64)⟩,Z3833⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z7217 u28 28),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,Z2731,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4284 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z795,(R (R Z5503 u56 56) u120 120),Z795,Z795⟩,⟨Z1814,(R Z7275 u47 47),Z1814,Z1814⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z305 7),(R (R Z4712 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z6744 u44 44),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R Z7497 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3376⟩,⟨⟨Z460,Z4973,Z460,Z460⟩,⟨(R u57 Z1244 57),Z6888,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2223,(R (R Z7650 u28 28) u52 52),Z2223,Z2223⟩,Z3651⟩,⟨⟨Z597,(R (R (R Z5205 u56 56) u90 90) u120 120),Z597,Z597⟩,⟨(R u63 Z1572 63),Z7075,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R Z7840 u47 47) u52 52),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3884⟩⟩,⟨⟨⟨Z88,Z4334,Z88,Z88⟩,⟨(R u65 Z851 65),(R Z5582 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1856 98),Z7325,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),(R Z4794 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,(R Z6783 u28 28),Z1075,Z1075⟩,⟨Z2057,Z7547,Z2057,Z2057⟩,Z3427⟩,⟨⟨Z506,(R (R Z5051 u56 56) u120 120),Z506,Z506⟩,⟨Z1361,Z6925,Z1361,Z1361⟩,⟨Z2272,(R Z7716 u52 52),Z2272,Z2272⟩,Z3716⟩,⟨⟨Z646,(R (R Z5282 u56 56) u120 120),Z646,Z646⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7111,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2643,Z4018⟩⟩,⟨⟨⟨Z164,(R (R Z4410 u56 56) u120 120),Z164,Z164⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5758 u56 56) u120 120),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1897,Z7406,Z1897,Z1897⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z361 71),(R Z4881 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R Z6815 u47 47),Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R Z7584 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3500⟩,⟨⟨Z543,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z543,Z543⟩,⟨Z1386,(R Z6969 u52 52),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7751 u28 28) u47 47),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3784⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5330 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z7169 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2662,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z954,(R (R (R Z5835 u56 56) u120 120) u124 124),Z954,Z954⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z7451 u28 28) u52 52),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,Z3323⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z6865 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2164 98),(R Z7615 u47 47),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3570⟩,⟨⟨Z581,(R (R Z5170 u84 84) u124 124),Z581,Z581⟩,⟨Z1490,(R Z7027 u44 44),Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z7789 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3840⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z7224 u47 47),Z1765,Z1765⟩,(R (R Z2743 u54 54) u61 61),Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4244 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,Z5419,Z754,Z754⟩,⟨Z1779,(R Z7246 u52 52),Z1779,Z1779⟩,Z2764⟩,⟨⟨Z270,(R (R Z4610 u56 56) u120 120),Z270,Z270⟩,⟨(R Z967 u84 84),(R (R (R Z5869 u56 56) u120 120) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1957 98),(R Z7472 u52 52),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z4938 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R Z6875 u47 47),Z1177,Z1177⟩,⟨Z2204,(R Z7624 u47 47),Z2204,Z2204⟩,Z3609⟩,⟨⟨Z586,(R (R Z5188 u84 84) u124 124),Z586,Z586⟩,⟨(R Z1499 u125 125),(R Z7036 u52 52),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),(R Z7823 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z5530 u124 124),Z811,Z811⟩,⟨Z1825,(R Z7284 u47 47),Z1825,Z1825⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z317 7),Z4745,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,Z6757,Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z7515,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨Z473,(R (R Z4999 u56 56) u120 120),Z473,Z473⟩,⟨(R u121 Z1279 121),Z6894,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R (R Z7683 u44 44) u52 52),Z2230,Z2230⟩,Z3670⟩,⟨⟨Z621,Z5227,Z621,Z621⟩,⟨(R u96 Z1584 96),Z7084,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2590,(R Z7848 u52 52),Z2590,Z2590⟩,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4358 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R (R Z5684 u56 56) u120 120),Z864,Z864⟩,⟨Z1861,(R (R Z7360 u28 28) u52 52),Z1861,Z1861⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z334,(R (R Z4823 u56 56) u120 120),Z334,Z334⟩,⟨Z1082,(R Z6791 u52 52),Z1082,Z1082⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7557 u44 44),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3445⟩,⟨⟨Z518,(R Z5061 u84 84),Z518,Z518⟩,⟨Z1369,Z6939,Z1369,Z1369⟩,⟨(R Z2292 u124 124),(R (R Z7727 u44 44) u47 47),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3737⟩,⟨⟨Z652,(R Z5290 u124 124),Z652,Z652⟩,⟨(R u1 Z1674 1),(R (R Z7133 u28 28) u44 44),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2648,Z4054⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4474,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z917,(R (R Z5783 u56 56) u120 120),Z917,Z917⟩,⟨Z1905,Z7418,Z1905,Z1905⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4904 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z6834,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z7592 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3512⟩,⟨⟨Z548,(R Z5111 u84 84),Z548,Z548⟩,⟨Z1391,Z6985,Z1391,Z1391⟩,⟨Z2440,(R (R Z7760 u28 28) u47 47),Z2440,Z2440⟩,Z3806⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1744 98),Z7195,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R (R Z2713 u120 120) u124 124),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4258 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z771 48),(R (R Z5461 u56 56) u120 120),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1791,(R (R Z7254 u28 28) u47 47),Z1791,Z1791⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z289,(R Z4642 u124 124),Z289,Z289⟩,⟨Z973,Z6726,Z973,Z973⟩,⟨(R u7 Z1981 7),(R (R Z7483 u44 44) u47 47),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),(R Z4946 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z6881 u47 47) u52 52),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7630 u47 47) u52 52),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3620⟩,⟨⟨Z590,(R Z5196 u90 90),Z590,Z590⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7050 u47 47),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2544 121),(R (R Z7828 u44 44) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R (R Z5548 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1847 98),(R (R Z7290 u47 47) u52 52),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4752 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,Z6764,Z1060,Z1060⟩,⟨Z2024,(R Z7520 u52 52),Z2024,Z2024⟩,Z3412⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5018 u56 56) u120 120),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u30 Z1305 30),(R Z6898 u47 47),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2236,(R (R Z7693 u28 28) u44 44),Z2236,Z2236⟩,Z3689⟩,⟨⟨Z629,(R (R Z5232 u56 56) u120 120),Z629,Z629⟩,⟨(R u96 Z1638 96),(R Z7093 u52 52),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2613,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z141,Z4382,Z141,Z141⟩,⟨Z878,(R (R (R Z5705 u56 56) u120 120) u124 124),Z878,Z878⟩,⟨Z1869,(R Z7380 u47 47),Z1869,Z1869⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z338 7),Z4841,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z6802 u44 44),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R (R Z7564 u47 47) u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470⟩,⟨⟨Z525,(R Z5069 u84 84),Z525,Z525⟩,⟨Z1375,Z6952,Z1375,Z1375⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7734 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3758⟩,⟨⟨Z663,(R (R (R Z5310 u56 56) u120 120) u124 124),Z663,Z663⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7154 u44 44),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2655,Z4066⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,(R (R Z5804 u56 56) u120 120),Z926,Z926⟩,⟨Z1919,(R Z7434 u28 28),Z1919,Z1919⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4915 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R Z6841 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z7596 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3522⟩,⟨⟨Z574,(R (R (R Z5145 u56 56) u84 84) u120 120),Z574,Z574⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z6997 u28 28) u44 44),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R (R Z7764 u28 28) u44 44) u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1752 98),Z7208,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4274 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z785,(R Z5486 u124 124),Z785,Z785⟩,⟨Z1805,(R Z7263 u52 52),Z1805,Z1805⟩,(R u63 Z2839 63)⟩,⟨⟨(R Z296 u66 66),(R (R Z4700 u56 56) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z6738 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z7491 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨Z453,(R (R Z4950 u90 90) u124 124),Z453,Z453⟩,⟨(R (R Z1231 u84 84) u120 120),Z6885,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2220,(R Z7641 u52 52),Z2220,Z2220⟩,Z3645⟩,⟨⟨Z594,(R Z5202 u90 90),Z594,Z594⟩,⟨Z1564,Z7062,Z1564,Z1564⟩,⟨(R u121 Z2551 121),(R Z7835 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R Z5574 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,Z7301,Z1852,Z1852⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z326 71),Z4774,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1072,Z6779,Z1072,Z1072⟩,⟨(R u48 Z2045 48),(R (R Z7529 u28 28) u52 52),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3422⟩,⟨⟨Z497,(R (R Z5033 u56 56) u120 120),Z497,Z497⟩,⟨Z1355,Z6912,Z1355,Z1355⟩,⟨Z2240,Z7712,Z2240,Z2240⟩,Z3708⟩,⟨⟨Z638,Z5269,Z638,Z638⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7102,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R Z2635 u52 52),Z4003⟩⟩,⟨⟨⟨Z161,Z4398,Z161,Z161⟩,⟨Z887,(R (R Z5744 u56 56) u120 120),Z887,Z887⟩,⟨Z1883,Z7398,Z1883,Z1883⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z342 7),Z4863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6812,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z7581,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3491⟩,⟨⟨Z538,(R (R Z5074 u84 84) u90 90),Z538,Z538⟩,⟨Z1379,(R Z6961 u28 28),Z1379,Z1379⟩,⟨Z2332,(R Z7748 u28 28),Z2332,Z2332⟩,Z3763⟩,⟨⟨Z683,(R Z5323 u90 90),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z7165 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4542 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,(R (R Z5825 u56 56) u120 120),Z940,Z940⟩,⟨Z1923,(R Z7446 u28 28),Z1923,Z1923⟩,Z3318⟩,⟨⟨(R u1 Z392 1),Z4923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z6849,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7612,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3547⟩,⟨⟨Z578,(R Z5157 u84 84),Z578,Z578⟩,⟨Z1484,Z7017,Z1484,Z1484⟩,⟨(R (R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48) u64 64),Z7777,(R (R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48) u64 64)⟩,Z3835⟩,⟨⟨(R u71 Z739 71),(R Z5386 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R Z1762 u66 66) 98),Z7220,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,Z2735,(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4290 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z796 96),(R Z5504 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1815,(R Z7276 u52 52),Z1815,Z1815⟩,Z2863⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R Z6746 u52 52),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z7499 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3378⟩,⟨⟨Z461,Z4974,Z461,Z461⟩,⟨(R u57 Z1248 57),Z6889,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z7667,Z2224,Z2224⟩,Z3656⟩,⟨⟨Z598,(R (R Z5206 u90 90) u124 124),Z598,Z598⟩,⟨(R Z1574 u32 32),Z7076,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7842 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R (R (R Z5584 u56 56) u120 120) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1857 98),(R Z7341 u52 52),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),(R Z4795 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,Z6786,Z1076,Z1076⟩,⟨Z2069,(R Z7548 u44 44),Z2069,Z2069⟩,Z3428⟩,⟨⟨Z509,(R (R (R Z5054 u56 56) u120 120) u124 124),Z509,Z509⟩,⟨(R Z1363 u28 28),Z6926,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2277,Z7718,Z2277,Z2277⟩,Z3718⟩,⟨⟨Z647,(R Z5283 u124 124),Z647,Z647⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7114 u44 44),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2644,Z4030⟩⟩,⟨⟨⟨Z166,(R (R Z4411 u56 56) u120 120),Z166,Z166⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5759 u124 124),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1899,(R Z7409 u52 52),Z1899,Z1899⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4891 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z6816 u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z7586 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3501⟩,⟨⟨Z544,(R (R (R Z5086 u84 84) u90 90) u124 124),Z544,Z544⟩,⟨Z1387,Z6975,Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7752 u28 28) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3789⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5332 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1739 98),(R Z7172 u52 52),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2663,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4578 u56 56) u120 120),Z247,Z247⟩,⟨Z958,(R (R Z5854 u56 56) u120 120),Z958,Z958⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z7454,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,Z3326⟩,⟨⟨(R u65 Z415 65),Z4932,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z6866 u47 47),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),(R Z7616 u52 52),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3572⟩,⟨⟨Z582,(R (R (R Z5180 u56 56) u84 84) u120 120),Z582,Z582⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7028 u47 47),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z7791 u44 44) u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,(R Z7236 u52 52),Z1767,Z1767⟩,(R (R Z2744 u54 54) u61 61),Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4246 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z5426,Z758,Z758⟩,⟨Z1787,(R Z7250 u28 28),Z1787,Z1787⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z271,(R Z4614 u124 124),Z271,Z271⟩,⟨(R Z968 u84 84),Z6713,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1963 98),Z7474,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3341⟩,⟨⟨(R u65 Z427 65),(R Z4940 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z6876 u52 52),Z1182,Z1182⟩,⟨Z2209,(R Z7625 u52 52),Z2209,Z2209⟩,Z3610⟩,⟨⟨Z587,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z587,Z587⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7043 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2538 121),(R Z7824 u47 47),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R Z5539 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z7285 u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z318 71),Z4746,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,Z6759,Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z7516,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨Z479,(R (R Z5009 u56 56) u120 120),Z479,Z479⟩,⟨(R u121 Z1280 121),Z6895,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R Z7688 u28 28),Z2232,Z2232⟩,Z3671⟩,⟨⟨Z625,Z5229,Z625,Z625⟩,⟨(R u96 Z1585 96),Z7088,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u98 Z2596 98),(R (R (R Z7849 u44 44) u47 47) u52 52),(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R (R Z3963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4360 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,(R (R Z5695 u56 56) u120 120),Z875,Z875⟩,⟨Z1862,Z7377,Z1862,Z1862⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R Z4824 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R Z6796 u28 28),Z1088,Z1088⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7559 u52 52),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3446⟩,⟨⟨Z519,(R Z5063 u84 84),Z519,Z519⟩,⟨Z1370,Z6940,Z1370,Z1370⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z7728 u44 44) u52 52),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3738⟩,⟨⟨Z653,(R (R Z5300 u56 56) u120 120),Z653,Z653⟩,⟨(R u1 Z1675 1),(R (R Z7135 u28 28) u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2649,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4478,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z919,(R (R (R Z5786 u56 56) u120 120) u124 124),Z919,Z919⟩,⟨Z1908,(R Z7420 u47 47),Z1908,Z1908⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z4905 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R Z6835 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R (R Z7593 u28 28) u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3517⟩,⟨⟨Z551,(R (R (R Z5112 u56 56) u84 84) u120 120),Z551,Z551⟩,⟨Z1392,(R Z6988 u44 44),Z1392,Z1392⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z7761 u28 28) u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3818⟩,⟨⟨(R u7 Z710 7),(R (R Z5338 u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1746 98),Z7197,(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4260 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z773 48),(R Z5462 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1793,(R (R Z7255 u28 28) u52 52),Z1793,Z1793⟩,(R Z2771 u125 125)⟩,⟨⟨Z293,(R (R Z4681 u56 56) u120 120),Z293,Z293⟩,⟨Z976,Z6734,Z976,Z976⟩,⟨(R u7 Z1984 7),(R (R Z7484 u44 44) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3355⟩,⟨⟨Z436,(R Z4947 u90 90),Z436,Z436⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z6882 u47 47),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2216,(R Z7632 u52 52),Z2216,Z2216⟩,Z3627⟩,⟨⟨Z591,(R Z5198 u90 90),Z591,Z591⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7051 u52 52),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2547 121),(R (R Z7830 u47 47) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4306 u90 90) u124 124),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u1 Z827 1),(R (R Z5556 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1848 98),(R Z7292 u52 52),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z322 71),(R Z4762 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,Z6772,Z1064,Z1064⟩,⟨Z2030,(R Z7524 u28 28),Z2030,Z2030⟩,Z3413⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z5021,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6899 u52 52),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2237,(R (R Z7695 u28 28) u52 52),Z2237,Z2237⟩,Z3691⟩,⟨⟨Z631,(R Z5233 u124 124),Z631,Z631⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7096,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2625,(R Z3986 u90 90)⟩⟩,⟨⟨⟨Z155,Z4384,Z155,Z155⟩,⟨Z879,(R (R Z5714 u56 56) u120 120),Z879,Z879⟩,⟨Z1871,(R Z7381 u52 52),Z1871,Z1871⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4846 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z6804 u52 52),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z7566 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471⟩,⟨⟨Z529,(R (R (R Z5070 u56 56) u84 84) u120 120),Z529,Z529⟩,⟨Z1376,Z6954,Z1376,Z1376⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7736 u28 28),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3759⟩,⟨⟨(R u30 Z666 30),(R Z5315 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z7155 u47 47),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2656,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4502 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,(R (R Z5808 u56 56) u120 120),Z928,Z928⟩,⟨Z1920,Z7437,Z1920,Z1920⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z386,(R Z4917 u84 84),Z386,Z386⟩,⟨(R u7 Z1149 7),(R Z6843 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,Z7598,Z2131,Z2131⟩,Z3524⟩,⟨⟨Z575,(R (R Z5146 u84 84) u124 124),Z575,Z575⟩,⟨Z1447,(R (R Z6999 u28 28) u52 52),Z1447,Z1447⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R (R Z7766 u28 28) u47 47) u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3825⟩,⟨⟨(R u7 Z722 7),(R Z5377 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1755 98),Z7210,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4278 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z787 96),(R (R Z5496 u56 56) u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1808,Z7273,Z1808,Z1808⟩,(R u63 Z2840 63)⟩,⟨⟨(R Z298 u66 66),(R Z4702 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z996 u28 28) u52 52),Z6741,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z7494,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373⟩,⟨⟨Z456,(R (R Z4963 u56 56) u120 120),Z456,Z456⟩,⟨Z1235,Z6886,Z1235,Z1235⟩,⟨Z2221,(R Z7645 u28 28),Z2221,Z2221⟩,Z3647⟩,⟨⟨Z595,(R Z5203 u90 90),Z595,Z595⟩,⟨(R u63 Z1566 63),(R Z7064 u44 44),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2556,(R (R Z7837 u44 44) u47 47),Z2556,Z2556⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z5578 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,(R Z7303 u44 44),Z1854,Z1854⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z327 71),Z4778,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1073,Z6780,Z1073,Z1073⟩,⟨(R u48 Z2048 48),Z7532,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3424⟩,⟨⟨Z499,(R (R Z5044 u56 56) u120 120),Z499,Z499⟩,⟨Z1358,(R Z6915 u52 52),Z1358,Z1358⟩,⟨Z2241,Z7713,Z2241,Z2241⟩,Z3710⟩,⟨⟨Z641,(R (R Z5274 u56 56) u120 120),Z641,Z641⟩,⟨(R u96 Z1649 96),(R Z7104 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2640,Z4010⟩⟩,⟨⟨⟨Z162,Z4402,Z162,Z162⟩,⟨Z889,(R (R (R Z5750 u56 56) u120 120) u124 124),Z889,Z889⟩,⟨Z1893,Z7400,Z1893,Z1893⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z4865 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6813,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),Z7582,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3495⟩,⟨⟨Z540,(R (R Z5078 u84 84) u90 90),Z540,Z540⟩,⟨Z1381,Z6964,Z1381,Z1381⟩,⟨Z2336,(R Z7749 u28 28),Z2336,Z2336⟩,Z3776⟩,⟨⟨Z689,(R (R (R Z5324 u56 56) u90 90) u120 120),Z689,Z689⟩,⟨(R u65 Z1701 65),(R (R Z7167 u44 44) u47 47),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4543 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z942,(R (R Z5829 u56 56) u120 120),Z942,Z942⟩,⟨Z1924,(R Z7448 u28 28),Z1924,Z1924⟩,Z3319⟩,⟨⟨(R u1 Z395 1),Z4925,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),(R Z6854 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z7613,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3550⟩,⟨⟨Z579,(R (R (R Z5162 u56 56) u84 84) u120 120),Z579,Z579⟩,⟨Z1485,(R Z7019 u47 47),Z1485,Z1485⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z7778 u44 44),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,Z3837⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5387 u56 56) u90 90) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 (R Z1763 u66 66) 98),Z7221,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,(R (R Z2740 u54 54) u61 61),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4294 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z798 96),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1816,Z7278,Z1816,Z1816⟩,Z2864⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z6749,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z7508 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3380⟩,⟨⟨Z462,Z4975,Z462,Z462⟩,⟨(R u121 Z1274 121),Z6890,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z7668,Z2225,Z2225⟩,Z3661⟩,⟨⟨Z599,Z5214,Z599,Z599⟩,⟨(R u96 Z1580 96),(R Z7078 u44 44),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z7843 u44 44) u47 47),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4346,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5660 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1858 98),Z7346,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z6788,Z1077,Z1077⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7550 u52 52),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3430⟩,⟨⟨Z512,(R (R Z5057 u84 84) u90 90),Z512,Z512⟩,⟨(R Z1364 u28 28),(R Z6928 u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2283,(R Z7721 u52 52),Z2283,Z2283⟩,Z3722⟩,⟨⟨Z649,Z5287,Z649,Z649⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7124 u44 44),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2645,Z4034⟩⟩,⟨⟨⟨Z185,(R (R Z4412 u56 56) u120 120),Z185,Z185⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5765 u56 56) u120 120),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1900,Z7412,Z1900,Z1900⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4895 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z6829 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z7588 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503⟩,⟨⟨Z545,(R (R (R Z5099 u56 56) u84 84) u120 120),Z545,Z545⟩,⟨Z1388,(R Z6978 u44 44),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7754 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3801⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5334 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1740 98),Z7181,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2664,(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z4582 u124 124),Z267,Z267⟩,⟨Z961,(R (R Z5857 u56 56) u120 120),Z961,Z961⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z7459 u52 52),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,Z3328⟩,⟨⟨(R u65 Z418 65),Z4933,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z6869,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2177 98),Z7618,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3575⟩,⟨⟨Z583,(R (R Z5181 u84 84) u124 124),Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7029 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z7792 u44 44) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z7238 u28 28),Z1768,Z1768⟩,Z2757,(R (R Z4241 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30668 ok30668)
