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
private def s39766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 127557846040656) (lf 90117)) (node (lf 10805829783) (lf 8486457120597125791768) (lf 10805829783) (lf 10805829783)) (node (lf 15369576643) (lf 128650914381876) (lf 15369576643) (lf 15369576643)) (node (lf 131407143526599) (lf 6494001592850987663380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 9060679720) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811084653856798556166) (lf 900805695434719260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 963880279473832008) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 127557845565462) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 100064887242806) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 981896874993221672) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 828747002958528520) (lf 5704933395) (lf 5704933395)) (node (lf 3227925) (lf 7305703376888051138596) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007063) (lf 1053968765970890854) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 8043744281021662281772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221619118106) (lf 999880490532110348) (lf 190221619118106) (lf 190221619118106)) (node (lf 3244363) (lf 1044943976610185258) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 837753102634795032) (lf 1335435) (lf 1335435)) (node (lf 10625473221738958618640) (lf 1026906483658653724) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 47834058006599) (lf 918834387595395126) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 999907978860085268) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723245044590002182) (lf 94567060668460) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1333091880732508168) (lf 8486484144393913319452) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 182524299550794) (lf 8634058123372137234508) (lf 182524299550794) (lf 182524299550794)) (node (lf 974935) (lf 7453376403172240179226) (lf 974935) (lf 974935))) (node (node (lf 117108525670547) (lf 1053944576715079738) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 819749693805723692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 3244321) (lf 122060287541284) (lf 3244321) (lf 3244321))) (node (node (lf 7969822190145161560200) (lf 702645112806801432) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155389082) (lf 954863182198259764) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177917086) (lf 972865489837752332) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359067) (lf 972891880533131312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 85765396856843) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 819740897712701468) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 7822338323837052616762) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857656139978) (lf 828752501456273430) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1187857) (lf 117656804573236) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 1035922479140667432) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 1026938370838528086) (lf 7449731143) (lf 7449731143)) (node (lf 25636487230) (lf 1044926383752790048) (lf 25636487230) (lf 25636487230))) (node (node (lf 84023517438318590189256710) (lf 1035940071326973963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 8486322023603420708908) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 936849886690279432) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867))) (node (node (lf 6862900449933387776138) (lf 774702706844860440) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 954873077803057204) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 972874285930905612) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 118761215950928) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576454) (lf 3489988615) (lf 109960827576454) (lf 109960827576454)) (node (lf 55528894341157) (lf 8486322014807327686684) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399305) (lf 8486529196882861523002) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994831) (lf 118759605059606) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 837769595309211702) (lf 11879456905) (lf 11879456905)) (node (lf 3020201997) (lf 1026920777309929512) (lf 3020201997) (lf 3020201997)) (node (lf 5436448841) (lf 828739306377019400) (lf 5436448841) (lf 5436448841)) (node (lf 3260681) (lf 1044943975939096608) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551422750854) (lf 117656804851798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 8412616112101741101100) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 127558248103944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211583) (lf 1044949473899970598) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397517) (lf 8486340027006813945880) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465954111648) (lf 1035944469373550644) (lf 104465954111648) (lf 104465954111648)) (node (lf 127558718603428) (lf 828744804740546580) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359091) (lf 1044946177512521798) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 15571075288) (lf 155659)) (node (lf 12819095707) (lf 8486484142194890063896) (lf 12819095707) (lf 12819095707)) (node (lf 14295867593) (lf 8633913996089433210934) (lf 14295867593) (lf 14295867593)) (node (lf 135805726941351) (lf 1044926382947483668) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 94567328546860) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875298467) (lf 8633995046589074866204) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 8634103157169387765832) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 7305631313796454940698) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 112158239719464) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 6493974564656153624584) (lf 6107586627) (lf 6107586627)) (node (lf 3227927) (lf 999895885305741348) (lf 3227927) (lf 3227927))) (node (node (lf 101715094446217) (lf 128650914381831) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416630936) (lf 8486484153190006341676) (lf 12416630936) (lf 12416630936)) (node (lf 122610245066907) (lf 7674521151578461880332) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457357) (lf 118759605272624) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 954846692946640920) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 774704901304713244) (lf 88521223381137) (lf 88521223381137)) (node (lf 98530627489893313900199942) (lf 963870383869182006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 122060287410196) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 100059182432267) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8634103132980131954716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 182524299550732) (lf 1035940072535146572) (lf 182524299550732) (lf 182524299550732)) (node (lf 7986667575) (lf 127557845598234) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558434312338) (lf 918844284206678088) (lf 116558434312338) (lf 116558434312338)) (node (lf 3288670225) (lf 954857684640104492) (lf 3288670225) (lf 3288670225)) (node (lf 22817710100) (lf 999890385868472328) (lf 22817710100) (lf 22817710100)) (node (lf 3162407) (lf 1071978768111616036) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 837753097467265048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483373) (lf 1053942375476805684) (lf 483373) (lf 483373)) (node (lf 2883616) (lf 1044925282898968588) (lf 2883616) (lf 2883616)) (node (lf 3490139) (lf 127558248431664) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 837755296490422283) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 954848888547082268) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8486421110491804434490) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 7305658333195195957270) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 119856096297012) (lf 5435957261) (lf 5435957261)) (node (lf 8633913990596238000266) (lf 102258474123304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 8486529214475047567450) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 7305703374689027883040) (lf 3227907) (lf 3227907))) (node (node (lf 100615582834835) (lf 112158239719435) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557072917) (lf 7527109346167288709164) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 1071957875511640072) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539877081226) (lf 981868287690702872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 1035937872303685684) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 127555697999884) (lf 15772442819) (lf 15772442819)) (node (lf 3359083) (lf 14899937464) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106507) (lf 100064618266664) (lf 106507) (lf 106507)) (node (lf 125355869642914) (lf 7822257242551085383708) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668971721) (lf 1035930176930496570) (lf 128107668971721) (lf 128107668971721)) (node (lf 1076488969238724782) (lf 999903580947726358) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027202705) (lf 954863185621057590) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 954865381221548072) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 6493920521460625080328) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 122060287508512) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 1035947767908483083) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 5682263784414951669772) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 127558248349734) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575444) (lf 7822320290746845429784) (lf 87971467575444) (lf 87971467575444)) (node (lf 11880144581317376917571) (lf 1035945568885194804) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 122060287819846) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 1053925883742339096) (lf 14966841503) (lf 14966841503)) (node (lf 116561924391106) (lf 8486403093894271664182) (lf 116561924391106) (lf 116561924391106)) (node (lf 9076870068535266394278) (lf 972874286467776532) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891648401546) (lf 963864887317676076) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1035927981061849222) (lf 8486457122796149047324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 1053952272021405768) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 7305658335394219212826) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 963872583899070522) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 1035945568885194792) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 999887087333539848) (lf 14295916739) (lf 14295916739)) (node (lf 3490073) (lf 127555698196516) (lf 3490073) (lf 3490073))) (node (node (lf 119307817394313) (lf 702645108243398680) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 8634103141776224976940) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 7453178237092054122508) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424597) (lf 7305766433879904206896) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 1053925884748972056) (lf 2483101701) (lf 2483101701)) (node (lf 725166411895472272) (lf 7527046286976412385308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 118210990497987) (lf 1035927977907241014) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630363545429098570) (lf 1071978767037874196) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 102263909990452) (lf 1695883) (lf 1695883)) (node (lf 102816082665643) (lf 1053928082765594652) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432077) (lf 8634103163766457532500) (lf 14027432077) (lf 14027432077)) (node (lf 135805122822326) (lf 7305649331493499338784) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830433718291) (lf 1026930675263766600) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318457409680) (lf 1035922479140732972) (lf 97318457409680) (lf 97318457409680)) (node (lf 118761551708308) (lf 828759097586614280) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309863) (lf 7305703377987562766374) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 1026904284635398168) (lf 120407194837147) (lf 120407194837147)) (node (lf 368669) (lf 954865381221548084) (lf 368669) (lf 368669)) (node (lf 6913040483) (lf 1044926382410612748) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 122058542874686) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 963856091224653852) (lf 40134926082057) (lf 40134926082057)) (node (lf 8338730055520019054755) (lf 1035913683047710748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 8634031091878768312378) (lf 15638012103) (lf 15638012103)) (node (lf 7449960527) (lf 1044926383081701398) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288604689) (lf 126453166161972) (lf 3288604689) (lf 3288604689)) (node (lf 3288703019) (lf 117653515960360) (lf 3288703019) (lf 3288703019)) (node (lf 14966972615) (lf 1035947769116541018) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 1035944469373550603) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 8412553061706957799468) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 1044943974328483848) (lf 122609976631447) (lf 122609976631447)) (node (lf 3473717) (lf 7453376409769309945894) (lf 3473717) (lf 3473717))) (node (node (lf 2214830107) (lf 83570937200664) (lf 2214830107) (lf 2214830107)) (node (lf 1564857) (lf 963882476215304244) (lf 1564857) (lf 1564857)) (node (lf 23891583074) (lf 1044943974596919308) (lf 23891583074) (lf 23891583074)) (node (lf 3506539) (lf 130857454469230) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155211) (lf 109960223064104) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 8486340029205837201436) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 8486421118188385828936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449747505) (lf 1044943975268007958) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 1812111379) (lf 1812111379)) (node (lf 96768634470540) (lf 1053944574500093992) (lf 96768634470540) (lf 96768634470540)) (node (lf 941365585509941392) (lf 1044916486537379848) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 119854821228555) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 8486421102795223040044) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311374647496) (lf 6272559594774731063308) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211591) (lf 7305703380186586021930) (lf 3211591) (lf 3211591))) (node (node (lf 1302559) (lf 8486403077401597247512) (lf 1302559) (lf 1302559)) (node (lf 1859779) (lf 1035947767908483124) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 7453205263087864905748) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 1071984267951456326) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 702645113813434392) (lf 1204359) (lf 1204359)) (node (lf 2214846489) (lf 900805692213231644) (lf 2214846489) (lf 2214846489)) (node (lf 125358554317000) (lf 7896125297933001785398) (lf 125358554317000) (lf 125358554317000)) (node (lf 9076870067985174806694) (lf 127555698065428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 8486466129995403804700) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 8486466156383682871372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 936849887898239002) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 981886982677020730) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 1053967664244621352) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 7453223270889304653832) (lf 14430134419) (lf 14430134419)) (node (lf 3277083) (lf 1044946175230820388) (lf 3277083) (lf 3277083))) (node (node (lf 7969714099905612644488) (lf 7822122132363240767512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 1053936878858616876) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 828750301761896460) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359063) (lf 999907980739133488) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 85764591550471) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 7896107285733515526202) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962059) (lf 7305631311597431685142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 112155286732811) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 918828887084204072) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 1053958869091172436) (lf 5436465223) (lf 5436465223)) (node (lf 3080313) (lf 828753601639006240) (lf 3080313) (lf 3080313))) (node (node (lf 47830836371475) (lf 109960223457352) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959873587) (lf 7379517379178834346028) (lf 3959873587) (lf 3959873587)) (node (lf 1540295949585891398) (lf 972874285662470152) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3162411) (lf 1044931881713664038) (lf 3162411) (lf 3162411))) (node (node (lf 102815008776339) (lf 7379472332187444281368) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 1035930175722176564) (lf 4228309039) (lf 4228309039)) (node (lf 7181459491) (lf 999892585160196108) (lf 7181459491) (lf 7181459491)) (node (lf 3375461) (lf 122059079745606) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014209030) (lf 1053928081825431563) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 55528357437477) (lf 7379517370382741323804) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906183) (lf 963872582892437562) (lf 128107668906183) (lf 128107668906183)) (node (lf 909391) (lf 7674638250666331865110) (lf 909391) (lf 909391))) (node (node (lf 10805715085) (lf 128652189450292) (lf 10805715085) (lf 10805715085)) (node (lf 3020251149) (lf 128649974415400) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 1053967665184194660) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 1071957877122252832) (lf 3383707) (lf 3383707))) (node (node (lf 6715326495144419672198) (lf 1035945571099918422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068439) (lf 1044949471886704648) (lf 135804653068439) (lf 135804653068439)) (node (lf 3424567) (lf 7674755353052736733222) (lf 3424567) (lf 3424567))) (node (node (lf 2214830101) (lf 7822257240352062128152) (lf 2214830101) (lf 2214830101)) (node (lf 12416589985) (lf 1053954470104891444) (lf 12416589985) (lf 12416589985)) (node (lf 15638241507) (lf 122060287344652) (lf 15638241507) (lf 15638241507)) (node (lf 3441009) (lf 1044949475510583358) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155085) (lf 125353654517800) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 7822320292945868685340) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829174300739) (lf 8634031099575349706824) (lf 58829174300739) (lf 58829174300739)) (node (lf 24696717360) (lf 999913476552523798) (lf 24696717360) (lf 24696717360))) (node (node (lf 10134659219) (lf 1053942375476805643) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 981894675969933352) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7674521149379438624776) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349911) (lf 1053967664244621323) (lf 101715631349911) (lf 101715631349911)) (node (lf 135801968320663) (lf 8412670155297269645356) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311240331416) (lf 7305577262904345001996) (lf 119311240331416) (lf 119311240331416)) (node (lf 3342663) (lf 118759605223466) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 8412634115505134338072) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1053967664244621364) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 6493992585651732906004) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539321) (lf 127557845991498) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1071975472529522768) (lf 155653)) (node (lf 12819112095) (lf 8634031073187070640152) (lf 12819112095) (lf 12819112095)) (node (lf 14295867587) (lf 7379535399074901999670) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526567) (lf 828753600833699860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 9329115176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811120685952419553286) (lf 8043699236229295472668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 8634058121173113978952) (lf 129206509478091) (lf 129206509478091)) (node (lf 679987) (lf 127558248218646) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 900822189115768890) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1026932871938015272) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 7674539163777948139528) (lf 6107619411) (lf 6107619411)) (node (lf 3293461) (lf 7453277329477995986980) (lf 3293461) (lf 3293461))) (node (node (lf 88520954912905) (lf 126452897874022) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 8486466138791496826924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 1044916486805815308) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342667) (lf 127557845729322) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 837753102903230488) (lf 1597579) (lf 1597579)) (node (lf 88521357631641) (lf 1035913683047612444) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687899719) (lf 8634031089679745056822) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542600) (lf 1044943975133790228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187979) (lf 94566053412875) (lf 1187979) (lf 1187979)) (node (lf 1333091880732491784) (lf 8634058096983858167836) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1495239061920104460) (lf 981896877006602316) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974903) (lf 7674737332057157451802) (lf 974903) (lf 974903))) (node (node (lf 117108525703317) (lf 102263642062906) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 837764092583641132) (lf 1450033) (lf 1450033)) (node (lf 22817710162) (lf 7453232278088559411208) (lf 22817710162) (lf 22817710162)) (node (lf 3277089) (lf 127557845680164) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 774702701744554008) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 981884780365135924) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609909481630) (lf 828752500785184780) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391835) (lf 1044949474571059248) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 85771235524636) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 837755296490618908) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 7896125300132025040954) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130857656139946) (lf 7674584207470803320854) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1140957193) (lf 117653515960331) (lf 1140957193) (lf 1140957193)) (node (lf 6862972516324592599178) (lf 1053936877918584872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 8634112172065223917654) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 8781397864592202580000) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279848181766) (lf 1035940073810214988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 8633895976193365557292) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 118759604944904) (lf 122610110881991) (lf 122610110881991)) (node (lf 3391789) (lf 118759605190694) (lf 3391789) (lf 3391789))) (node (node (lf 8043492070650799079562) (lf 837753097467363352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 963880277192015924) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 1044931879968833548) (lf 15772475619) (lf 15772475619)) (node (lf 3359079) (lf 122059750834256) (lf 3359079) (lf 3359079)))) (node (node (node (lf 109961364447366) (lf 9060122664) (lf 109961364447366) (lf 109961364447366)) (node (lf 88255274378863047984037892) (lf 819740902141902876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 8634103149472806371386) (lf 15638143177) (lf 15638143177)) (node (lf 131407411994799) (lf 122058139942934) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 837769595577647158) (lf 14026940553) (lf 14026940553)) (node (lf 11068262641749675245580) (lf 100063611633704) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 663629) (lf 7674476113383164837896) (lf 663629) (lf 663629)) (node (lf 3293449) (lf 7674755349754201849888) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 117655797940235) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 8486403088396713525292) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1071978766232567816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244351) (lf 8781587019075087368230) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 8633913979596758794264) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1053958868151468084) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 972859992816402452) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 972891882009526342) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 130857454731374) (lf 286731)) (node (lf 14966579355) (lf 981868289704280088) (lf 14966579355) (lf 14966579355)) (node (lf 15369609417) (lf 837769594302578742) (lf 15369609417) (lf 15369609417)) (node (lf 131407143297191) (lf 8781397857995132813332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 837764092583575563) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875364007) (lf 918820093944234012) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439491) (lf 1026930674257133640) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 7453205266386399789082) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 954865384644313146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 1026937269984591912) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 828750301493461000) (lf 6107586579) (lf 6107586579)) (node (lf 3277079) (lf 1044931881579446308) (lf 3277079) (lf 3277079))) (node (node (lf 119307280490633) (lf 128650914381835) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 8634058105779951190060) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1044917586317459468) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490125) (lf 122058140155952) (lf 3490125) (lf 3490125)))) (node (node (node (lf 873787397950750854) (lf 963853892201398296) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 10805813401) (lf 6715389547731715719196) (lf 10805813401) (lf 10805813401)) (node (lf 98531217785703672605851654) (lf 981884782378696758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 127557845549076) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 100064886702132) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 1026906485001322524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432139) (lf 1053954471044661324) (lf 14027432139) (lf 14027432139)) (node (lf 16577781975) (lf 6125057710773940551712) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 954873081225707592) (lf 116558702747794) (lf 116558702747794)) (node (lf 11215841098488869093392) (lf 963864884029063212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368595) (lf 1044926382142177288) (lf 14564368595) (lf 14564368595)) (node (lf 3211559) (lf 1071984265669754916) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 900803493189976088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483357) (lf 100063611633716) (lf 483357) (lf 483357)) (node (lf 23622975520) (lf 828753600296828940) (lf 23622975520) (lf 23622975520)) (node (lf 3318163) (lf 1071984266475061296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666164741) (lf 837755301926486044) (lf 22541666164741) (lf 22541666164741)) (node (lf 15235080355) (lf 963856087936040988) (lf 15235080355) (lf 15235080355)) (node (lf 180325276262408) (lf 8633995063081749282874) (lf 180325276262408) (lf 180325276262408)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 125353386082356) (lf 2214731785) (lf 2214731785)) (node (lf 8633913991695749628042) (lf 109955995041832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 8634103167064992415834) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 7674638256163890004000) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 112159515148364) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 7822257251347178405932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 1044939576281907208) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 1026904284635496472) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 1053952271081603124) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 7305766414088694906892) (lf 15772442787) (lf 15772442787)) (node (lf 3391851) (lf 15571026104) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 100059182333963) (lf 221195) (lf 221195)) (node (lf 15302172834) (lf 7896044218846057807900) (lf 15302172834) (lf 15302172834)) (node (lf 119311039013001) (lf 1053944575440011322) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407344681134) (lf 1044939577221431318) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7674638256168252833928) (lf 963870384875814966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 981886979388424232) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 828743704423596040) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244301) (lf 127557845647392) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 1035947770391609434) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 7896125292435443646508) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 5903624713299868942348) (lf 119311441764505) (lf 119311441764505)) (node (lf 3547567) (lf 1071978768245833766) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575436) (lf 7896107267041817853976) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630403) (lf 1053959967663112244) (lf 1630403) (lf 1630403)) (node (lf 13208400242012121219142) (lf 972862191839690772) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 127557845958726) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 109960223064075) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 774704900767809564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358017413314) (lf 8633977046484216512566) (lf 125358017413314) (lf 125358017413314)) (node (lf 8781695141208057757862) (lf 1044931880505704468) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828892453707914) (lf 981879285827190828) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1035927981531652230) (lf 8634031075386093895708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 8486457149184428113996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135255098540210) (lf 1044928582373425178) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801155093) (lf 963872580610506763) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 117655797940264) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1044923083607244808) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395))) (node (node (lf 119309428072601) (lf 6862891440528599253016) (lf 119309428072601) (lf 119309428072601)) (node (lf 11584834533905444192282) (lf 1026915281094344748) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122060489179290) (lf 972862191302819852) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473749) (lf 1044939578966261808) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 83571944390680) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 1053942376416755766) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545429098538) (lf 7305604289999667413014) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 109960223064116) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 94561490010152) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 1026937271326900308) (lf 114362968260748) (lf 114362968260748)) (node (lf 25233924214) (lf 7674584212968361459744) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238650343447) (lf 1026930675532202056) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 1053936877918650412) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7305703361494888349704) (lf 1761367) (lf 1761367)) (node (lf 3326247) (lf 7453277330577507614758) (lf 3326247) (lf 3326247))) (node (node (lf 102814874558611) (lf 1053925882802274328) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 963872580610506804) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (node (lf 3473761) (lf 127556101013566) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79790579942186610048679940) (lf 981870490002604060) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 1053928081825628188) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 954865383637680186) (lf 13490512009) (lf 13490512009)) (node (lf 7449960495) (lf 1044928582104989718) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436088337) (lf 128649974415367) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 119852807651368) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1053962167626055770) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 118759605141536) (lf 3482023) (lf 3482023))) (node (node (lf 100615985488019) (lf 1053958868151468043) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 8486340038001930223660) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 7674755336560062316552) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506485) (lf 7674737338654227218470) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 819738703118647320) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819243169) (lf 981896874993221684) (lf 12819243169) (lf 12819243169)) (node (lf 195719848542244) (lf 972891878117212172) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 7453376422963449479230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 116553870016519) (lf 1269899) (lf 1269899)) (node (lf 30239321546787) (lf 8633913981795782049820) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 8633995070778330677320) (lf 1663051) (lf 1663051)) (node (lf 24696963152) (lf 7674755344256643710998) (lf 24696963152) (lf 24696963152))) (node (node (lf 3422724115) (lf 1035927978913873974) (lf 3422724115) (lf 3422724115)) (node (lf 95119165653132) (lf 102262634922024) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912791199888) (lf 5903633718300100444168) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462613) (lf 119856096542810) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 8633995055385167888428) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647448) (lf 6493920523659648335884) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227975) (lf 972874287944171562) (lf 3227975) (lf 3227975))) (node (node (lf 2214846491) (lf 8633977029991542095896) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1053962166686400564) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 972865490374623252) (lf 128108608643239) (lf 128108608643239)) (node (lf 3449251) (lf 999913480042184778) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 83571943735320) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 918820090991149084) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 8043699250522946633782) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 1071957876316946452) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385055) (lf 1035922481355735084) (lf 385055) (lf 385055)) (node (lf 26940786663433) (lf 8634040082585348653084) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 8634040108973627719756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 118759605092378) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 125352379449384) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 972867688592605192) (lf 14698569923) (lf 14698569923)) (node (lf 3293467) (lf 972891879727824932) (lf 3293467) (lf 3293467))) (node (node (lf 7969822190145161576596) (lf 8412417942723020161048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 837769590141796404) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177982670) (lf 7305631306099873546252) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408215) (lf 1044943977012838448) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 774704906874748956) (lf 188423) (lf 188423)) (node (lf 3422871587) (lf 8486276978811053899804) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 8412616119798322495546) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962027) (lf 7674566193072293806102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 112159514787892) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 954857684640038952) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 981902374564741206) (lf 7449747535) (lf 7449747535)) (node (lf 25636552814) (lf 7305658338692754096160) (lf 25636552814) (lf 25636552814))) (node (node (lf 47832446984211) (lf 109960491892808) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 7527091331768779194412) (lf 12550856883) (lf 12550856883)) (node (lf 1540295949585891350) (lf 1044931879700398088) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 120407194820755) (lf 7822194189957278826520) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 1053944574500094004) (lf 4228309023) (lf 4228309023)) (node (lf 15504023779) (lf 1044928581433901068) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 127556637884486) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187435657) (lf 85770967646236) (lf 110511187435657) (lf 110511187435657)) (node (lf 29139809902597) (lf 7527091322972686172188) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 8412697184591615311930) (lf 128106595147913) (lf 128106595147913)) (node (lf 909359) (lf 1044931880639922198) (lf 909359) (lf 909359))) (node (node (lf 11879456909) (lf 9060679732) (lf 11879456909) (lf 11879456909)) (node (lf 3288703013) (lf 8053489704) (lf 3288703013) (lf 3288703013)) (node (lf 5436465225) (lf 1053968764695822438) (lf 5436465225) (lf 5436465225)) (node (lf 3178761) (lf 7305766425083811184672) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 1053959969609433174) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578646) (lf 7822320301741961707564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 122060287311880) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522871) (lf 1044946175365038118) (lf 3522871) (lf 3522871))) (node (node (lf 2214830093) (lf 7896044216647034552344) (lf 2214830093) (lf 2214830093)) (node (lf 1515697) (lf 112158239719476) (lf 1515697) (lf 1515697)) (node (lf 128108474425509) (lf 127557845483532) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457393) (lf 8781587032269226901566) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217805837) (lf 126453166161960) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540153895) (lf 8412616103305648078876) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 954873080219074632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 1044949472826228758) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1053942377691824182) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 1053952271081603112) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 972859992011096072) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 972870989006585892) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394327) (lf 125353386246244) (lf 119307817394327) (lf 119307817394327)) (node (lf 7010591510958326464662) (lf 8486457131592242069548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (node (lf 3457353) (lf 127555698245674) (lf 3457353) (lf 3457353))) (node (node (lf 4228112411) (lf 8633995044390051610648) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 125352379449396) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7674584206371291693076) (lf 135805324288199) (lf 135805324288199)) (node (lf 3187075) (lf 127558248644682) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 1071978771064406096) (lf 286725)) (node (lf 14966595743) (lf 954846691940007960) (lf 14966595743) (lf 14966595743)) (node (lf 15369609411) (lf 7527109351664846848054) (lf 15369609411) (lf 15369609411)) (node (lf 127008828350631) (lf 7674593213570546450452) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 94567060111404) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 981894677983346760) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 1071978767172091926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 900822189384204346) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 1035940071326973992) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 6051252706886319079432) (lf 5839151171) (lf 5839151171)) (node (lf 3162391) (lf 7674638258362913259556) (lf 3162391) (lf 3162391))) (node (node (lf 101715631349909) (lf 126451891093515) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 963864886311043116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 8781316788803793485836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375437) (lf 855785096081817648) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 900803497418096664) (lf 1335443) (lf 1335443)) (node (lf 10805829789) (lf 1053928081825529884) (lf 10805829789) (lf 10805829789)) (node (lf 56630687883331) (lf 8412679167994082541622) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638249672) (lf 972891878654083092) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187975) (lf 94567329103916) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 981870488727535644) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 8634103159368411021388) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798679) (lf 1044943975536443418) (lf 7986798679) (lf 7986798679))) (node (node (lf 85772108734610) (lf 102262634921995) (lf 85772108734610) (lf 85772108734610)) (node (lf 3288719401) (lf 900814488306352172) (lf 3288719401) (lf 3288719401)) (node (lf 186922681647124) (lf 7674593206973476683784) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195173) (lf 1071975469576732708) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 83566373699608) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1026920777309929524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1004422578034032798) (lf 7674584201973245181964) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440987) (lf 122060287639600) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 819740903148535836) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 900805692213329948) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 8043699252721969889338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857655943338) (lf 1044925283570057238) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214731789) (lf 119855827861556) (lf 2214731789) (lf 2214731789)) (node (lf 8633859947400709554314) (lf 94566053412904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 1035945570093285462) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 7305676353091263610912) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 1053954470104891403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 837769598262853778) (lf 819749698234925100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804653084887) (lf 122058139828232) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178801) (lf 122058140074022) (lf 3178801) (lf 3178801))) (node (node (lf 8043618172539944263818) (lf 900803493190074392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 981894675969933364) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 891813890684928012) (lf 15504007363) (lf 15504007363)) (node (lf 3424615) (lf 127557308973136) (lf 3424615) (lf 3424615)))) (node (node (node (lf 900803498022609030) (lf 3489988619) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 125905692565667) (lf 7379535384781250838556) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 1026922977675739194) (lf 14564270217) (lf 14564270217)) (node (lf 131407344877774) (lf 127555698081814) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 900822184887795752) (lf 97318390292645) (lf 97318390292645)) (node (lf 663625) (lf 6051198663690790535176) (lf 663625) (lf 663625)) (node (lf 3326217) (lf 972891879459389472) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 1026940571136852058) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 8633977040986658373676) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 1071984263790706696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277119) (lf 122060287557670) (lf 3277119) (lf 3277119))) (node (node (lf 88521223348365) (lf 837753101628162072) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 116556286296116) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 1044917586854330388) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424627) (lf 999913479773749318) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 130857454780526) (lf 548875)) (node (lf 12819095703) (lf 1026904285978066968) (lf 12819095703) (lf 12819095703)) (node (lf 15369674953) (lf 7527172402059630149686) (lf 15369674953) (lf 15369674953)) (node (lf 135805189808295) (lf 972870987932844052) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907479523466) (lf 837764098019508268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 819750800901554310) (lf 7896161312436369653788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 8634112164368642523208) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859795) (lf 972865490777276442) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 954865381221548043) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 1053958868151468072) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 7674566185375712411656) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 936849888569327652) (lf 3293463) (lf 3293463))) (node (node (lf 119309428007061) (lf 128652189565034) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228341803) (lf 981879284820557868) (lf 4228341803) (lf 4228341803)) (node (lf 120410684874907) (lf 828747003226963980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375445) (lf 127555698294832) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 981868290710913048) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 6862963500321660567580) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848774) (lf 8634103147273783115830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1071975468502990868) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 102263641554996) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 8634112140179386712092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8412679184486756958292) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 6493992592248802672672) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702772373) (lf 963880280480464968) (lf 116558702772373) (lf 116558702772373)) (node (lf 11879702701) (lf 981879282806980652) (lf 11879702701) (lf 11879702701)) (node (lf 14295916693) (lf 8781397851398063046664) (lf 14295916693) (lf 14295916693)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943))) (node (node (lf 87421711769747) (lf 918817891967893528) (lf 87421711769747) (lf 87421711769747)) (node (lf 434221) (lf 900822184887795764) (lf 434221) (lf 434221)) (node (lf 23622975520) (lf 7305658327697637818380) (lf 23622975520) (lf 23622975520)) (node (lf 3375457) (lf 936853188446388286) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852209157) (lf 900805696441352220) (lf 40133852209157) (lf 40133852209157)) (node (lf 12013887651) (lf 981870486713958428) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 918836586618650682) (lf 14027399367) (lf 14027399367)) (node (lf 7449960551) (lf 7674593214670058078230) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473609) (lf 125351036878859) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 112155286732840) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1026940569861783642) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 1044931881311010848) (lf 3318163) (lf 3318163))) (node (node (lf 100615985504407) (lf 1026937272333533268) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 7896044227642150830124) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 7674737322161552801800) (lf 135804250415255) (lf 135804250415255)) (node (lf 3375413) (lf 972881984257245222) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 1035911484024455192) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 109959216431156) (lf 12819308721) (lf 12819308721)) (node (lf 8634112179769926238370) (lf 1044939576550342668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3441003) (lf 15571075256) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 102263641554984) (lf 352267) (lf 352267)) (node (lf 125355869642914) (lf 8043618171436002656284) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035209) (lf 7822338331533634011208) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 7674737329858134196246) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 981884783385329718) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 1026922976333217832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199944) (lf 7674512142180183867400) (lf 114912791199944) (lf 114912791199944)) (node (lf 3260685) (lf 127558248300576) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527668744) (lf 1053962166686400523) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135802102669463) (lf 8043699245025388494892) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 6051198665889813790732) (lf 119311441666201) (lf 119311441666201)) (node (lf 3457347) (lf 1071984265803972646) (lf 3457347) (lf 3457347))) (node (node (lf 86321998758028) (lf 8043681219631762702360) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663171) (lf 117655797940276) (lf 1663171) (lf 1663171)) (node (lf 13208400242012121219110) (lf 828750302298767380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375481) (lf 127558248611910) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573195) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 85765396955164) (lf 1318945) (lf 1318945)) (node (lf 125358554284226) (lf 900819989085880374) (lf 125358554284226) (lf 125358554284226)) (node (lf 9076843046387410583718) (lf 936849887495585812) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 981879282806915083) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 954848890963263516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 8634031101774372962380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 7305703371390492999706) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 963872584167505978) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 1053962166686400552) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 828752500516749320) (lf 14698602707) (lf 14698602707)) (node (lf 3195163) (lf 7674755351953225105444) (lf 3195163) (lf 3195163))) (node (node (lf 119309428007049) (lf 7379400274593406222360) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 8634112148975479734316) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410617757850) (lf 1044919785340747788) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490133) (lf 7453376415266868084784) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 83570936971275) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 7895981168451274506268) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 7527172404258653405242) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545428901930) (lf 1044919786011836438) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 109955995041803) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 837764092583575592) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8634112170965712289876) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 1044925284241145888) (lf 25233924214) (lf 25233924214))) (node (node (lf 47830836387863) (lf 1035937874518523976) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 94566053478444) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 7453277314084833198088) (lf 47834326425623) (lf 47834326425623)) (node (lf 3424553) (lf 7674638259462424887334) (lf 3424553) (lf 3424553))) (node (node (lf 120407060603027) (lf 83570937102360) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 981886979388424244) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 7305676342096147333132) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 936857586492899398) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 1026906483658555403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078370853) (lf 85769960456220) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013063) (lf 8412679170193105797178) (lf 119311039013063) (lf 119311039013063)) (node (lf 909415) (lf 828759098526138390) (lf 909415) (lf 909415))) (node (node (lf 5436219409) (lf 128651921014836) (lf 5436219409) (lf 5436219409)) (node (lf 3020251173) (lf 125351036878888) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 8634112179761805312100) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 122058140024864) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 116557293224020) (lf 118209782145171) (lf 118209782145171)) (node (lf 65425170161703) (lf 8633913990591875072044) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 972891877848776712) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522869) (lf 999907980068044838) (lf 3522869) (lf 3522869))) (node (node (lf 1946378253) (lf 7379535382582227583000) (lf 1946378253) (lf 1946378253)) (node (lf 1564849) (lf 1026932871938015284) (lf 1564849) (lf 1564849)) (node (lf 195719848542244) (lf 999913475881435148) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375473) (lf 7674737351848366751806) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1400971) (lf 116557292929064) (lf 1400971) (lf 1400971)) (node (lf 56627600613411) (lf 837755300651417628) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829174317131) (lf 918844283200045128) (lf 58829174317131) (lf 58829174317131)) (node (lf 24696963120) (lf 1044946174291296278) (lf 24696963120) (lf 24696963120))) (node (node (lf 5570207763) (lf 1035927979182309430) (lf 5570207763) (lf 5570207763)) (node (lf 96768634421388) (lf 918844280247222312) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791167120) (lf 6493929528659879837704) (lf 114912791167120) (lf 114912791167120)) (node (lf 3244303) (lf 972868789983297572) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507029) (lf 1035953265466703883) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 918828890037256236) (lf 105015642742935) (lf 105015642742935)) (node (lf 977398781112287384) (lf 828743704692031500) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260743) (lf 1044931881982099498) (lf 3260743) (lf 3260743))) (node (node (lf 2214846487) (lf 900803496411463704) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 119854821228596) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 1044923084412551188) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473785) (lf 1044949476315889738) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597575) (lf 83571943833624) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 954848888546983964) (lf 2214830097) (lf 2214830097)) (node (lf 47833655337027) (lf 8412634131997808754742) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108541542600) (lf 1044939577087213588) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 647199) (lf 1053936879865249836) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 963856090218020892) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 963882478497087564) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 122058139975706) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 1035930177937129530) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 126451891093544) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1044925282630533128) (lf 14698569875) (lf 14698569875)) (node (lf 3178785) (lf 999913477492047908) (lf 3178785) (lf 3178785))) (node (node (lf 7969822186296669536392) (lf 8486204919017992585240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104466155454634) (lf 900819985864507444) (lf 104466155454634) (lf 104466155454634)) (node (lf 1004422578034032798) (lf 7453205258689818394636) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424599) (lf 7674755358550294872112) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 319495) (lf 319495)) (node (lf 6644097059) (lf 8633850931400998748188) (lf 6644097059) (lf 6644097059)) (node (lf 7896134315035445444742) (lf 8633977048683239768122) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411765419) (lf 972865490508840982) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 116557292929076) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 981879282806915112) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 8486529212276024311894) (lf 5302214727) (lf 5302214727)) (node (lf 210014640652350) (lf 7674593220167616217120) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47832447049751) (lf 981896878281670732) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 8043600165833586163756) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 855785093397463048) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 120409073901723) (lf 8043555118842196099096) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 102262634922036) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 828759097855049740) (lf 15772459235) (lf 15772459235)) (node (lf 3424613) (lf 936859785516154954) (lf 3424613) (lf 3424613)))) (node (node (node (lf 83572548509830) (lf 85769960259595) (lf 83572548509830) (lf 83572548509830)) (node (lf 55528894308389) (lf 7822239228152575868956) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 8486484160886587736122) (lf 14564335817) (lf 14564335817)) (node (lf 7449960551) (lf 891813891356016662) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 8053489675) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 918834384642424872) (lf 26941055082509) (lf 26941055082509)) (node (lf 663631) (lf 5460866824533992112136) (lf 663631) (lf 663631)) (node (lf 3211529) (lf 1044939577892519968) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 1053959967663112203) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512780695877238806) (lf 7896107278036934131756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 127557845450760) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391803) (lf 972891879862042662) (lf 3391803) (lf 3391803))) (node (node (lf 1946329101) (lf 8043618169236979400728) (lf 1946329101) (lf 1946329101)) (node (lf 1515681) (lf 981901273039798324) (lf 1515681) (lf 1515681)) (node (lf 15369789605) (lf 1071984264059142156) (lf 15369789605) (lf 15369789605)) (node (lf 3482023) (lf 122060287754302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 128649974317067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 8486403079600620503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 8486466154184659615816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 8781587010278994346006) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 100064618807350) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 109959216431144) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1044917586049024008) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 1044928583044513828) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462601) (lf 125353654681700) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 8634031084182186917932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 190221619183690) (lf 7674512144379207122956) (lf 190221619183690) (lf 190221619183690)) (node (lf 3162443) (lf 7453376411968333201450) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 918817894920978456) (lf 4228112407) (lf 4228112407)) (node (lf 13758963907) (lf 1053968763756265524) (lf 13758963907) (lf 13758963907)) (node (lf 135805324288167) (lf 972867689397911572) (lf 135805324288167) (lf 135805324288167)) (node (lf 3219847) (lf 1071984268219891786) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 1071984268622544976) (lf 548869)) (node (lf 10671579287) (lf 963853891194765336) (lf 10671579287) (lf 10671579287)) (node (lf 15369674947) (lf 8486340043499488362550) (lf 15369674947) (lf 15369674947)) (node (lf 135805726941383) (lf 999890386673778708) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479126669) (lf 94561490010123) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617059360931) (lf 8486421093999130017820) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206375243971) (lf 8486529204579442917448) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 828750302701420570) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1053954470104891432) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 6125039683181291503624) (lf 5839151123) (lf 5839151123)) (node (lf 3211543) (lf 972874287541518372) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394325) (lf 126453166309478) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416639129) (lf 8412697176895033917484) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391821) (lf 936849889374634032) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 900803493189845003) (lf 1597587) (lf 1597587)) (node (lf 10805829785) (lf 85769960357916) (lf 10805829785) (lf 10805829785)) (node (lf 56630687948871) (lf 8486466144289054965814) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638233288) (lf 1044949472692011028) (lf 15638233288) (lf 15638233288))) (node (node (lf 1302673) (lf 100064618266676) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8486529180390187106332) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098199564) (lf 1026932873280389196) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986798647) (lf 122060287459354) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848893111279762) (lf 102263910498362) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288703017) (lf 918828887084269612) (lf 3288703017) (lf 3288703017)) (node (lf 186922681647124) (lf 972868788104249352) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309861) (lf 127558248333348) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 819738698689347608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483381) (lf 1035927976698888244) (lf 483381) (lf 483381)) (node (lf 2883664) (lf 972867688861040652) (lf 2883664) (lf 2883664)) (node (lf 3473755) (lf 127557845778480) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 837755301658050588) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 918820090991247388) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8412634134196832010298) (lf 1646665) (lf 1646665)) (node (lf 129207784521898) (lf 828753600967917590) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288473613) (lf 119852807651339) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695816810634) (lf 100059182432296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 1053959968602800214) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 828759099197227040) (lf 3195139) (lf 3195139))) (node (node (lf 87421443301523) (lf 112159246712908) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187605) (lf 7379535393577343860780) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 127555697967112) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211569) (lf 127555698212902) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 918817891967991832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 1026930672914726964) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 118759604977676) (lf 15504007331) (lf 15504007331)) (node (lf 3457383) (lf 1071971072872398928) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 9328558120) (lf 1138699) (lf 1138699)) (node (lf 11544076450) (lf 7527109337371195686940) (lf 11544076450) (lf 11544076450)) (node (lf 15638012041) (lf 8634112156672061128762) (lf 15638012041) (lf 15638012041)) (node (lf 131407344877742) (lf 1071957876451164182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027071633) (lf 918834388602028086) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 918836583665713192) (lf 97318390292621) (lf 97318390292621)) (node (lf 663569) (lf 6124985639985762959368) (lf 663569) (lf 663569)) (node (lf 3178765) (lf 1044949473497317408) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 1035947770123173978) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 900814491527741484) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 5534689831825006821388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309887) (lf 127557845696550) (lf 3309887) (lf 3309887))) (node (node (lf 720662262378037388) (lf 7527172385566955733016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 981902372551442484) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 828747003763834900) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473779) (lf 1044949476047454278) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 83571943604235) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 1035911485232824344) (lf 14966579351) (lf 14966579351)) (node (lf 15369674957) (lf 8412616117599299239990) (lf 15369674957) (lf 15369674957)) (node (lf 9076870068535266394310) (lf 828759098391920660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918820095555379338) (lf 918828887084204043) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1035923583015338118) (lf 8412670146501176623132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1035937873511891016) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 954865384912748602) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 116556286296104) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 972865489569316872) (lf 14698586323) (lf 14698586323)) (node (lf 3326231) (lf 118759605174308) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349897) (lf 6346382606463792283672) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341787) (lf 8486529189186280128556) (lf 4228341787) (lf 4228341787)) (node (lf 122060489244874) (lf 7305604284502109274124) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391829) (lf 1071957878195994672) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 1035911486239457304) (lf 1409359877) (lf 1409359877)) (node (lf 10805780625) (lf 7379472334386467536924) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768159698950) (lf 1026920778652483638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 127558248202260) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 102258474123275) (lf 1433739) (lf 1433739)) (node (lf 96218878664867) (lf 1035913684256079900) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980237) (lf 963886876543598676) (lf 13758980237) (lf 13758980237)) (node (lf 16577650871) (lf 828752502127362080) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 981894678989979720) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 1026915279751774252) (lf 11879686289) (lf 11879686289)) (node (lf 14564368533) (lf 828755799051681800) (lf 14564368533) (lf 14564368533)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 102815008792731) (lf 954846689523728408) (lf 102815008792731) (lf 102815008792731)) (node (lf 434205) (lf 918836583665713204) (lf 434205) (lf 434205)) (node (lf 1859683) (lf 7674593209172499939340) (lf 1859683) (lf 1859683)) (node (lf 3408225) (lf 118760007991358) (lf 3408225) (lf 3408225)))) (node (node (node (lf 22541666230281) (lf 954848891969896476) (lf 22541666230281) (lf 22541666230281)) (node (lf 15235113123) (lf 1026906483658752028) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 8486457139288823463994) (lf 14564270279) (lf 14564270279)) (node (lf 909419) (lf 999890386807996438) (lf 909419) (lf 909419))) (node (node (lf 5435957257) (lf 126452897726516) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 116553870114856) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 8634112174264247173210) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935))) (node (node (lf 118208171548823) (lf 1035944471588290644) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307680295) (lf 8043618180232095678508) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 999907978054778888) (lf 122609976631495) (lf 122609976631495)) (node (lf 3391797) (lf 1044939578295173158) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 1053925882802372632) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308705) (lf 954875276826345524) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 130856783380590) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 102258474024971) (lf 614411) (lf 614411)) (node (lf 15302230181) (lf 8412553052910864777244) (lf 15302230181) (lf 15302230181)) (node (lf 128107668906121) (lf 8043699260418551283784) (lf 128107668906121) (lf 128107668906121)) (node (lf 1076488969238724782) (lf 999907978994302998) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 1026920777309929483) (lf 1543675923) (lf 1543675923)) (node (lf 96768634470564) (lf 1035930175722176552) (lf 96768634470564) (lf 96768634470564)) (node (lf 941365585509941392) (lf 972858892499451912) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929301) (lf 119855828107354) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 8412634126500250615852) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307448473) (lf 6124985642184786214924) (lf 119311307448473) (lf 119311307448473)) (node (lf 3162439) (lf 828759099868315690) (lf 3162439) (lf 3162439))) (node (node (lf 87971467526284) (lf 8412616101106624823320) (lf 87971467526284) (lf 87971467526284)) (node (lf 1728707) (lf 1026940568519524404) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 7305631310497920057364) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408249) (lf 1071978770393317446) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 9060679691) (lf 1138823) (lf 1138823)) (node (lf 2214846493) (lf 837755296490520604) (lf 2214846493) (lf 2214846493)) (node (lf 125358554316994) (lf 7822338321638029361206) (lf 125358554316994) (lf 125358554316994)) (node (lf 9076870068535266164902) (lf 118759605043220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385041) (lf 981879286095626284) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 8043744272225569259548) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 954875279242330188) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991351) (lf 891813891624452122) (lf 991351) (lf 991351))) (node (node (lf 46732801122309) (lf 981886979388424203) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226795) (lf 119854821228584) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 7305649318299359805448) (lf 14430134467) (lf 14430134467)) (node (lf 3244315) (lf 999910178957115428) (lf 3244315) (lf 3244315))) (node (node (lf 6789122479188201341064) (lf 7526974227183351070744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276699) (lf 1035922480349102124) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099727) (lf 8781343810401557757964) (lf 122610245099727) (lf 122610245099727)) (node (lf 3539285) (lf 7674737344151785357360) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 83572212826136) (lf 1105927) (lf 1105927)) (node (lf 2885984291) (lf 8043555121041219354652) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 7822320309438543102010) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630361895557480490) (lf 828750302432985110) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 109960491499572) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 900814488306286632) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1035944470581657684) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 6494001599448057430048) (lf 25233924214) (lf 25233924214))) (node (node (lf 47832447000599) (lf 1035937872303685643) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 6863008545114027376684) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 7674638242969750470664) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457321) (lf 972874287675736102) (lf 3457321) (lf 3457321))) (node (node (lf 120409073885339) (lf 774702702281457688) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 1026922976333217844) (lf 4228341815) (lf 4228341815)) (node (lf 7181459523) (lf 972870987395973132) (lf 7181459523) (lf 7181459523)) (node (lf 3514795) (lf 118760544862278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 1035913685262712860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741763391493) (lf 6863008536317934354460) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035271) (lf 8486466146488078221370) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927727) (lf 7305703369191469744150) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 128649974415371) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 126450682724392) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1035953266674679908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3547567) (lf 127555698163744) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 116556286296075) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 837764096744439852) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 999913475612999688) (lf 122609976533143) (lf 122609976533143)) (node (lf 3359031) (lf 1044943976341749798) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 7527109335172172431384) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564833) (lf 1035940071326974004) (lf 1564833) (lf 1564833)) (node (lf 23891583012) (lf 1044949472155140108) (lf 23891583012) (lf 23891583012)) (node (lf 3408241) (lf 1044943977952362558) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1663115) (lf 117656804573224) (lf 1663115) (lf 1663115)) (node (lf 30239724216359) (lf 7527172387765978988572) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 8486457146985404858440) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317522141232) (lf 972891878788300822) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1812127763) (lf 1053942377423388726) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 828744803935240200) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260687) (lf 1044926384021225508) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929289) (lf 1035953267949748324) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 8043735273822407524396) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311374549144) (lf 7010429357724455305228) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293511) (lf 936849888971980842) (lf 3293511) (lf 3293511))) (node (node (lf 4228128799) (lf 7896125281440327368728) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1035953265466703924) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 6125057704176870785044) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506553) (lf 122060287852618) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204363) (lf 819738704125280280) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 981870486713860124) (lf 2214797329) (lf 2214797329)) (node (lf 56629748359235) (lf 8633995060882726027318) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638249700) (lf 8781505944386189901844) (lf 15638249700) (lf 15638249700))) (node (node (lf 647215) (lf 1053936877918584843) (lf 647215) (lf 647215)) (node (lf 1333091880732508196) (lf 8412697168098940895260) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921869) (lf 8486484170782192386124) (lf 44535388921869) (lf 44535388921869)) (node (lf 974951) (lf 127555698114586) (lf 974951) (lf 974951))) (node (node (lf 117108257235091) (lf 1053944574500093963) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 128650914381864) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 828753600028393480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211553) (lf 1044949473765752868) (lf 3211553) (lf 3211553))) (node (node (lf 7969822190145161576584) (lf 8633778871607937433624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 918834384642424884) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177982622) (lf 7674566187574735667212) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490135) (lf 1044946176036126768) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 85770967089180) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 774704905868115996) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 900822188109135930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207851638955) (lf 1044923084546768918) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 116553870114827) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 1026915279751708712) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 8634103164865969160278) (lf 7449731147) (lf 7449731147)) (node (lf 25636552766) (lf 999890387479085088) (lf 25636552766) (lf 25636552766))) (node (node (lf 84022336846697872777953286) (lf 1026932871938015243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 891813890416492552) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715))) (node (node (lf 120409073868947) (lf 8412490000317058220056) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 918844280247222324) (lf 12819325111) (lf 12819325111)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 127556906319946) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900803498022609030) (lf 85771236081692) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 55528088969221) (lf 8043600157037493141532) (lf 55528088969221) (lf 55528088969221)) (node (lf 15638077641) (lf 981886981401952314) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 936849887629803542) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715081) (lf 9329115188) (lf 10805715081) (lf 10805715081)) (node (lf 3288702989) (lf 981884780365135912) (lf 3288702989) (lf 3288702989)) (node (lf 5436448841) (lf 5903588682303826657288) (lf 5436448841) (lf 5436448841)) (node (lf 3227913) (lf 999907979665391648) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551489900678) (lf 1053959969877868630) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091763) (lf 8043681230626878980140) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 1071975467697684488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3473723) (lf 999913477626265638) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397525) (lf 8412553050711841521688) (lf 88521223397525) (lf 88521223397525)) (node (lf 1450145) (lf 1026937269984591924) (lf 1450145) (lf 1450145)) (node (lf 15638241445) (lf 6493929535256949604372) (lf 15638241445) (lf 15638241445)) (node (lf 3506545) (lf 127557845893182) (lf 3506545) (lf 3506545)))) (node (node (node (lf 81000833945388945089052676) (lf 128652189450280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88858040197222780681601030) (lf 8633977032190565351452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 8634040106774604464200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 122060287426582) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 100063611633675) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 954875276826345512) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 5903651732698609958920) (lf 5704933443) (lf 5704933443)) (node (lf 3195157) (lf 828759099465662500) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 1053968763756265483) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 954857687056285740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221619183642) (lf 972858892767887372) (lf 190221619183642) (lf 190221619183642)) (node (lf 3195211) (lf 7674737340853250474026) (lf 3195211) (lf 3195211))) (node (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 14295834819) (lf 126451891093556) (lf 14295834819) (lf 14295834819)) (node (lf 128108608413863) (lf 1044925283435839508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3416479) (lf 122060287901776) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p39766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148b550ff814243fc0a0449b80ee126a8bfc045061e02fa8bec1fb00d645f2398c3530e6145f607b917b86a6446a8bcc02d010145de36f873ca2e712dc01c83e322e545d601c9173889210aa37ac0a10dea1b7c02b46fb8df602828b8c03902d205028b7c62d08fd45b637880a0a2d7435414047e38ffe1f8c342516984820bd28b3c039053200c402951078dbe1d22871c16901960a6c17d87318072441c3d5873104fe003c00290e2a20f00e4371870d220d43f687e82828ecb1f4c3b2516581ee07e4036839106a6069c8a791638e121c5a873c0150142439c36347418f561d028b0c043041e151c0ad515b83f601ac8ad515f84d6457612082f08ef31da43bc515b877a069c3b387ab0e3529961d38a648e531ca4050515985d2455e12082668de71bcc05050e98722028487481a6a2ab447c11050f5847e43d28a9c039018601f402a91518dbe1baa8a7c0f7027d0aa61c882a8a1930114864514d89fa148a8a5c06d055145268579147853e1cdc3fa5145874e2d523aec7ff0eb9450e3e9873e8ddf1d043d586ee94e70e9c53951418d2e1d6a046c07101b60bac0464a03845607a24cfc99f139e2f8c0888a52933f267c08781131525267e5018115133d44fe187828c8e6f1f7439b513d8f4615fa85fc4fd217d1b5636a8794a1930c3c864513b89ee16a289cc3a7175144de40287a38ffe1e8a89ac45709e144ce2d484f70d6d1fc63f987f08df31be4050478f8ffe1e3a835caf1074e2b6239cc73920d60caa898c6a10d7d44be10483ca9003200c40090b2a25b037c0bb805ca257132405f512989aa1682893c3a71565449611f8266945b0e9c51651238ff61ce2890c2390bd20a12396c7eb0e59447e39086df8fd61b7a88bc03d0536445a88ec1690441446e01d80a121fe051288cc0bb0795445e01780528dd31ff43745115a03e1ee286dc68521b61ee2889c7fd0e7543f687e872ca21700f4885511183e6073c050807f0e531bc43fd86e68d9f01c404646cd947629441308aa68d8b1de405086cf0df5097e39487310d8a1b3436d877704bd443e37a80a084bf097c02b47738fd61dca886c4cd0b49442e11c8280a21303dc3a5510780a6000c09f510580fa0cac37487478ffa1d1a881c077098602fa880d0ff01411d2e3a580a08e131fac38450ff8e1243f63f586f48e971bdc831813e8e0b1b343a5425f800e10aa12dc7fb0e09095e12b825f04b62cba87dc16300b943e601d8031019605a487bc053219f028486786daa1eb0c6c0228365051943ce3e98718a1bf437c39450f183f204fa877c31b070143b63fd8728a1d7010402e47158ffa1c523b7c7fb0edd43a638a90e78ffa1bca0e2c0730389439607c81588e171c2c3e9872ea1c704fc02990e18e0a437e3fd86daa1bb088408c871f0dff1ff437f50db90061f82869c07521a5416603b9058a1b31b3439850d7900a1f2e3ff87caa1ab1cc405086cd0df1434e18b82c6839301cc0e450d1847209fa0e4c10103911d1619580a10e8a433e3fd86f0a19b029c05483caa197011418d90c9847e0a32031c04100c51f6e40486750da71b4c3ed50c78052099a862c0730391408634b9020a1871abc1c38151067a0dfa3adc4e520fd1b5e36b875aa18309241258692a17f149485ec7950d6e1b5636a87f6a177429c36cc6d9100142e610d85a8a16f05441c050b58d321aca859c6970d7d1d3e3ff874e8db31b643f686b6a163193c80150af8d2e1ada856d05d005542ae3c88524a153090413450a78d461afa3abc8030ead42962d390a38f1e1ffc3d750a1824607a284fc5030afd4276286856b2137048c298509989fa14923f2c7e50d091e463f987908e231b5438850978f1a1e8640187a08da31b443ac835aa12b1e343ccc8030f31424e1cf83a106820b12848c025004e1732847c24f06320b12846c22d010e07aa845c6a9211304dc29d5087862e0b0a842c3150589420e35d86732103200440187d4a0ff1acc83ec5a709ef1fc43f987b089db13b405584f6a0f713ec2915079804e104283bc24304820e8a83ac39f074601d41208317058941ce2ab854f021541c602080e100b911be020846f00c541be07e8124a0770fcc81d506d80ee132c1f9849aa0d71fec3a25069815602ec1185067808e10fc355843c80bf010406f818300bd41963ba90638fa61c2a830c43f0be317c42fd8692a0bf02c405b802aa0bb090c12286928abf1aac2af8047099610fa82dc047099610f282cc4cd0935415e0c28124a0ab135405f505381fe147a828c6870d1a1582827c2050b39413606f820102ee08c2825c0df0082063c02e504981be01040c8846500bd411e0c38578a08b05bc07c812688db01042368060a087131c27a504180820384030503f8082119c030503d862619b281dc0770996124a2b2c5650d12157a81cc205046140de2b0855f0d56167a819c07707da40ca2cfc4c5008e11341f5843e8b37167c05d859aa06b0104071846100c140ce25584c3092540c618c82c6a05f091c161502d88ee18d2815c6b50ba640a63f787bb8ffe1eea813c6910d12081c104837ea04b03fc08481e8a0471a5c30c864b20431ad435e87ed203f200c400501d8d361ada80dc1090385406634686890c2a183c18e828ca02f1a7435b50158a22144c0155013848e0c5414a50118a0615f2807c27b053d) (ReplayFast.packedGroup 6 0x13f42c15239862e0e648975237807a1ddc3b990d9246b443c0058280a467423405f807103d548c61f5844f08791c7e110871f00f939a60fc81fb1cd148be3748770a30710ac8c18056a45b08140739186a45300cc01d80c524521fa4915c25b0dcd48a60eb807ca44f0bf41de52258b861902911c2fd24431be43b383bca43f460c02a521d8b2e486e28a858ea433081c08081c0a42f162480d5215815602a48de85c30cd5484e070903ea34707dc8d1521183fa0d4c09f51c1860208e48e0520f81f607fc0ef81c0a41b0fac2ab91d48ddf0c0411c86eea41707040e281090b1d11ae2358064a22f00b40e7807e8c03172c88b43f78c02181c34943f587ee0fd434952098ef210a2874c06d060643a2903c35301de4344385813ea40b45bc2085203898a10fa900c7c50f4a15f28ffc4fd0af947f61d381a6a3f708d48b390dfa1be09fa8fcc3ad023147de2688444a3eb114421f51f38086083405f51f1a2a201fa8f7c20f02b147b607091b8a3d70c4c19851938086464a8f4c39103f6069a8f3c33b074547961e180bea3c70c441089188a0ab084482a51e18cda19ac8efc5c30c8d477607c81608e3f1ba438f476d89aa46f21f4c3e90ed9415618f9054a3b716f432351d98e021baa8ebc5c30c294756268843c8bb7176c34951d181a2075c01991d0a3a7119403151d185a61bba8e7c4b308214736262843ca3971c2c1424015a0c600528e4c0d909e9471e2ca85a4a38b0fac20851c38052104a8dfc77d0df61b6c3bc91bea38337c436d912305a20aaa8dfc057000e10a28dec31f0cd946ee83b8266a373062487551b78a6616728dac3eb088946ce1668090a363437c86851af89a60fac21f5111a2221cf28d6c20d233b03e40ac518b87d6114420a517d8bbe10523cfc79f0d0945e60f986ed8dda1c8c110517581ba12c4048517187d61052377c07d0dde0aaa39cc06d059e08dc39c516f87e20fbc349516d80a64384878516b81be060c875438383a60e0a8a9c7b50b4d43f617d8297018e00d416e90fca2431c640ad44598a96116422151118e5a4342882c16921e11c66357837c870703c438c437b86f61a2c1c1473985f21ce287ec06922091ca60348728a1f300f48b550e3807a43f2830c0c52221200e02390608d8b12f4362425f807e097a3ffc1f521f1157e2af85608e330c0c38c42a980da0aa23fec06f22dd1fee183917c8fe700fc89047eb80d2454a3f4c1f523391f9e023918a8fcb07d48b847e183ea438a3eec4b922e91f4e034917880af00e402b40538072014a02ac03900a9016601c8058834f01ac0d3427f807a09fa040c06901010aae03682aa835301ac0d441ab80d606aa215c03f085501f6034807c88fb01bc23e4429807e10a2217c03f085d10b601f842c850b00f41424281807a0a02141c03d0505051601d8144828300ec0a041438076050a09fc03b027d11ee037847a80ff01a403f408380d2020a3e7c4e309410ab603682ac88ff01bc23f405d808601723e2c7f30fc91ef63f987c48f3b1fcc3ce47598fe61d6239ac7f30e691ede3f987bc8f0f1ffc3c347438ffe1d0a364c7eb0d911c063f587008efb1fec8b646c38ff61b0a3b5c7fb0ef91d563b587548f6b1edc3da47a98f6e1ea23cfc7b70f3d1e563db87948f171edc3c543e98fba0fa23e4c7dd0f9d1f1e3ee87c68f131f743c4477b8fba1dea3dfc7dd0f7d1b2e40186ca8f87200c3e447ab90061f0a393c7ab0e4d1c8e3e987228d8f1ff436347258ffa1c92342c7e90d091db63f386848d971f8434243e98eda0fa200ac6cb00291b2636480148d8f1b1c00a46c38d8600528d1c0cb0072468a8d5c39103f60c0c1de50d1807a4342878c0f7007643c28d0c1f3234146a606b90eaa27f011489f508f80ea423a842c0752109421e03a9086a34f039c821449380ee124a049c071012502460388090851b0114146449580ee125224cc07709310a56022829485230114148428f808a0a3a149c04505250b2e03a82ca858701d416142c580ea0b12163c075058d40be03a902e859301d4164443f808e10fa0acc04302b1057e021815e82c3010c0b0406580820192047c071011d0576021815c82b7010c0ad501b80e6406a0e1c0730385070603981c0838f01cc0e34441808e1102221c047088510f6023843ca0b70fcc82d446d81c611b2809c04520251ce639c82aaa25b010c89651a5808608040bc8158a347455402950e5859a099a0b7c201008605bc87251a180d603c40e681a6a22f17240154df1819a445a6cecd9d039e07346bd4d9d9b3a074c6f8474785fa0344195471980da07ec1c88719034d1cee3a3873aa1f7035c02090faa29f07ec01e8353229d111602384448e331c6415651438b42168c3c1c5150b291c668a187188ecf1eac3b347698ed21e0a389c7fb0e25467e03480c705ba00d403e519d81de059409f519b804e105a8ccc073041646228cbc0fb0055465612e902aa327080405f51918052105a8c7c23f04d5463621b8562a06301d481840618082018237bc4d10c31028637b80a0a2cb00f48b2518b81d2131405f518981d2461e26380be8e531ca4040405d82e201728c2c06d2235460e3b786da8d8b00e403786c522e545be1f1916ea1fb43f405050d1860243428c0c7710eff1ff43bf449780ee125a378c03901421bc43fd86db00ae)) (q (ReplayFast.packedGroup 6 0x213a9c7c111021e22f29c6c045051e008405f538b8fde4e263dd85d0a70f14349c2c6af0d254e0e340834aa70316cc2e8537f84064b8a9bed3790cfe19f49bdc63121ae1aea9bcd2bb0af94d8e33f85d4a6bb02440f551df8f161f02807c5bd0566190a4c2c6af0ab925de24184b29203193c2d989850c6123ee2d987b90f8618c2478c64d0b6a18c2468c08b05e122ae200802a90f301dc03a91de90cf0c8c33a47f9815e1fe444688b1016201dc038807510f2187c8ed866905e20bcc191825310cd220e7968f3f0c5a3d22433c0af00420a3443389871202220c4c6827b0c9a3d22433d35d0d6a1fd439b83a711562344807886690f32234458807700e201d49b188f111f6476c323887905e20bcc32285af0646094c325867526ee174a47dc87b016202bc43f86690c9a3f42478d35d111a22c405880af00ee01d44788f7b1f7e1ad43f787bb11f619a44c0862d1fa123ee03b807100ea476c323897705e616bc12985d291e302bc010828d111a22c4058933511f623c433448fb815e0084146933511f63f42478c8fb00ee01c403a91db11e20bc4179832304a619d495293778f6e1f6247dc07700ea192c326864511f54d8e0578021051a22c44c3890111064cd613d8f469f0b1d3c1a54e559caa3cbc1a98f84911b4cd49b1888ca6eb4d6448c53739ef637241698f8ca6e31e6429d4db385ba36ca9b7c2590bad4db62708672a6d701dc0398592a6d304dc7314f09864e3c2299ac3a926694d9680f86bc8d0b1a143ca8522a68301c400f8073025207b26f3cded1bce073c6ba48b1a6ca1fe44589335874e2222471c07100ea008413582f291630f6c425c07100ea0bc23fcd34111c64d9444687f9266a212a3fcd35304a64d9c08688b1066a0d2c3aa87f9202d4d9e038807303d94d961d49363875a22c29b0c6ab23194d7e1db9020a6bb1a7434c88f4a6b711dc2be535980ee01cc9aa5341a682249a9abc4770c6d4d562878594a6a701c403a82f2a6a30084133435b825e0d6a9a7c02d00a54d362f78692a6971b4c3395349804209aa368c6d1100d4d1e36b87f8a68713d4259533ba6864cec1d583a710854d1603b80730f054d0e0388073267e05bc0f65341874e237a99dd33510964cec0b7933f80e24cf603981eaa677007c0568159266a212c03880730456079a99cc7c5100d4cde05780a306614cd61d788b0a667074c6d05331862a091c147532fa1c204fa996c30f26454cae126824f0d254ca6349824f07454c9e80893258f461ebc2d45323847e0a3a990c5a3014e13ca98fc4bd07c610bc8c0847ea63b03a4279531b807a08d436151f587d647d298cc4bf07c617a421753178bd210b298ac20907320702989c69f0d794c460728203017d4c3e072930d840a02fa985c30d05ca4c2612082c2a60f037c87553059b9200cc70c480190021fb2981c4fd0afd4c062eb92ffa0521ad2977c04325dd4bf628a926ca5f716cc2ea52f9a49218ca97bc67525eb1b4c3fa52f38f221f3290fd21f08514bc689b857ea5df011c2b252ed81ce03646be52eb805a4ba624f807ea5af03c40b392d6a5cf07e407b81a6a5cb454403e52e380ea0c5c05f52e1a06635ea96fc31b05194b7607780f71ad14b6e08390c4a5b31b1c36e50ff807643fa96bc1f9034e458c0a05177a2ee452a96ac2d325a708e48a552d18bbe09aa967c23705ae452a966c5c525971ab434952c9815602a433552c7865e0224178473b85f20cac39d914aa58b0be411b82cf05554b0e103810102c149c62659270a20307d48808142a5830e6484352bf8c664af61d982a507394aee3d4880b0f4e1f2432786310cf61aea95cc0db01214ade1df833b073942ee1db90baa56b022c0f752b386220f2a958d2a30f1a4abe80f86baa55b139484152ab89c6420a954c27b1e754a9e10a85a8a54b16c42e952a389f614927b5c6551ed54a862f687ab0f714a6627d9298a53f1eec2e9529da2624a6e2d487b510154a668988525252f1e4440352958a2a1642949c0fb03814a4632786bca4e30fcc21f49858ba225fe3db87cc926f24dc4c24975a4e2129a4b4c4af12a30fb420849418a1e14c249bc9370fde42ba49bc96912ea1f2c49b924b12fd24de4b489750f0e1eec34b806f00d24a444a887cf0ba21acc4a085af0fea102436989370c3a1394339864b0c8212bc2558dd6a52325a44ba928f8f1e1eec2e8867f0a454a3627d92638f1e148a4b4c06f215e1fbc3d1806b0f0e4a344a8923b12d21fb480f87cb0f1e01b4291867f251e250493192818d2e16f424492810c814a3e85787ef0f0e4932946c06f00d2103420789371282128e26f84a2a5171e1c3d7528982a24a1e3578566a50b1abc1bf5283a4e249da940c64b0d7549fe1f78410a4fb1434298527b8d5e05441bf527985720e8a93bc64f0c6949d62de8640a4e712242c752718f861e12937c7af0b4d49b60db8590a4d70fb401552698b8200aa933c78f0a514996035806f247642ae27e90ab0f49498e31b897ea4c31fbc35b525f8f5e1ec43c787f10a4a19f435b525d8b8216fc015525b89b2169a92cc50f0b1d495e15c8642a4ab06340f452538b7a1782928c2b90739493e3c487a6a49b01bc0349246a49701bc036923ea4931fc43e6524789c61292922d09f24871e94920c7f10d6d48fe2d98636a47b0ce41db8392a477) (q (ReplayFast.packedGroup 6 0x14842b8408da84a353430b816b019602cc0528047008a010c00c81cb03ae07341a88f531cda373c75181f50d9e0704166838b08f202341738f131efe459c11a830122ed11e600c80b303820e2c02180471cda01147a98f971d2a37c414d87310db63f54891931525a63dfa1a8c61703ae072c6a6816b0196011c0528045008638cc1a88e5d1c92361c36782cd07b6395c74a8df105360fa6371870506550d4600c81cb0166185c6a68e330382075c0238447014a01141a88f3d1b5a3d5c04786cf07b612bc7988f5100de12dc1f49455073250c47788f4b05fa1ffa1f4c3db05de0d5e2ef862686a307d430b80ef039600646a68e3303ae05ac065802f008e00dc26d8dc507b636fc74a8df105361f8439886db0dba0d5c1a88dcb04b64c543f28db500da4704a29877d0a0a11e42db83e889b7353430b84db1d230f6ca2d44db89b60294a1f44db9d2a02cc00c81f503820e2c0b580cb008e3a5c26d8e909d2f01b40378f7d1f2a0e6414d87311fa53a56023801905f60c1c1808f91262a3dc2748c0a50d9e0b340fa80ef02d6032c0178047006e1df4379874b0db6444c0298df1286209cca2a914b1ee138ce0e681cb02d6032c02380a5008a010c01b8d8f1d223a5c719808f03ea12bc75083db00de12dc74a8df105f6433aa2dd425008e13947da54598dd201f2a2bd1511be150c6a1880471a423c0614c8f009a9b0104023844727a213946a6544f83ae513aa2ac0a505d21b3aa29c06d04721b1aa28c033289f031403f51d9806603148ec544d808e01143558614a8974bd4339544986a61f82a23c2dd0101511605b80a509dd510e16685df04d1510611a827ea87f12bc04745eb8caa17aa36ac6d50d7150f602380430d1a1a1c2b3543b8d221a2c2b354398daa148aa1bc0cd05360bec3be90ff0db6000c0294851875e2142a1ac449200150ce11c90f8a2170c0488551fb853247eaa18c32305363482400c801215d45960e79164a85f1dec225540f874e248a11eced108923b3a11dc23d04761b2a676c6cb0fd9185e22380b7014a01042728617281e13d4676542d8eea1dcc831910f00120502a07c61709ca50b422380b7014a010427a940f1aa950b605b80a5088e010430b84e509ea3502a15c6b9106550a62dd85e0a7cf1a3434385629d334f9c6954dfb8b16168230bc4471d32185ca078dfaa0c301ac8304dfb89ca50346fd54278efe1caa78dc3070e6137ee6fd84e5088e02dc0528045003613d47ae92d11e360a6444053d791b638161d7885a9bf7111c74c8617281e02dc05284e509ea400230bc4e5088e02dc0528dfb09ea389a309c6170d0e184a6fdc4e5088e4f44a148e0527ae37ea702c045284e3812a14c0451c0a177c6fd942785322204a06d07d0d713a662728447016e029474c84f51c293a6674c9427030e5032a13c4e5088e02dc0529426a81b111ca064e99888e010c74c8163281a39840b48ed29d33139422380b7014a3a64a13c4f51f813a6622394271d325032a13c4470a5e15c274cc4e5088e0114021801d0032006c299856b284a3f0c7a08e5f1da23f142a2853d019607d420a917d0bb23c3434991670db6096c3f2814301ee0d341a98e99068a0e5c7d65425888e4f428bec01d22f9508e2ef93d6a843163c0e151d983ae4762744c0b70166168a6c7cd8f1d12074c6cd4d8f83ae07346c7541f8d72507636a907aa837096c09f4def808e010c71c81671bdd506634b86baa82f16bc2e8541589121902880c353060e4402a09c5330b45504621785e30c49503e0c6940d8a5e15e289dd13b0d71502e2958570a8130f8c23d54078fee08543da85a8a3b301fc8ec811aa307004c0029182a80b010468954038b6217429f6d3ed125537b602180411bd9500645993ff874e240a917d22f00fd4ff602590e6a7f7044c2944d21808e01140208d2127f33bc414e8f309e6b01140208d251de60a7479a4d39852e0a6469c53f3816e02cc02380430b464fcc2d053f7808e010c2868562a7eb01046ad53f38a2a158a6f6cde11bda33ac02180411c6f059467b4ded808637840208d0a9bc337b40b4816b1bc137b66f681671c6d4fc6142870b028940360b38e5e9dab05a476a4fed9fda17a480653efa55e1eb29f6c84d022a22ca9f5c0471f714fa635f9153a2a6202a9f3c2971a754f960db81e8a7a74f4c8455391874e20829c7d38f27214f8e48588ad022620829f0c33b07094f7e0b48ecea7bb0a6c14c8efea7b7011c02293d98b7618529ebc01b04d54f56947926ea7a71e643d653d1816e029427a509589f64f4484a908aa7a3044c95153cf8dc21dd42248429000e01529e6c63d0c7e183a913c1f7244d4f2e17d90f884bf097c14053c98d1a1a4412853c7820e03f40f453c585964f0e19d839ea7830c2414053bf81ae01929ded05f087d4eee269843ea77317fc99153b79d9a0a6c76053b58cc2170c30753b3815602a433753b1895e4ebe1f68492a75b0bfc063910ea757162486253a9a1820a329d3c1f901ee05129d2c0d903c21b3a9d1c3fb0d254e8605280a324d54e7e1808284a73b104c20b852f08e14e6e0f19292a73307f40a25397890248729cac0d700c14e4e0f581ef01f64312547c7c90f4d27fe9c989ff1336044c54749ff821e04544ff53939396293c0888bdea7232064414811510394e3e9c7883f0226) (ReplayFast.packedGroup 6 0xebc1d88b349b27364c9998e8c9bf737846a14df18caa193c6464def8d5a16ec3074dd787460b9483a4dd59aba50d47f54dcf822a4a62692c02d1a49372e9bb86749b8b04249d54dbf846a0c1c13f4dbd81ae023a6dac2e50bbe42a26d7c50f0b21369610592928e53032425d87289b3f1a4c8b78d8f8b8e00aa6c4cbfb074e3192671c69719c5361e1f591cc9aaf0e8c1e54d538bee4eea69bc2472109349606192e500a534469fc829b1e0134362668dfa9a07172424386408ccf199c6818a2904ba28e2681c25504b2293a333ca131442098450a46658cca02f43334cf385720bba3acc6550d7a201c3ac87bd06b21a042f64ced8b624a9432a92a08e631a1c34690c10e4b0c3c1474617a2c606aa1a8c6990b624e2c35a426399da1ad211ec5e927810236021804106a208f404682630c2e0f746794617888e02dc05284f50892010c1ee8e3a84c7010c1a8823d011a185c22380450e6200bc224816b04c6127439293d11c9a36241ed944f28ae3962392c263088e02dc05284f5093a05ac2248043016e02cc0228e4d095e0f6c7398e59097a0f8c6f886db0ed611ec2bd85a11cf1098e223816b019611240178043016e0294022801d09de393473d84130b9e177c1ed8e431cb20a6411a91670dba1ba4392847904c646cc6c4473180820d44021942509ca33e223cc1d708f116de0f0808e86a30d4430b873102ca13942db47318c2e0d4427287311a06111c020816727a23432681d42b1b1e1fda67fc4fd24c5338e36c86ba99bf1d2419546fd803a473a210d2f70d650d4630b808d047a361c1a8842109ca509437e47038af6167237ec1930082343437e83db1a6d1bf60208d53097a01bc0228d2502c603bc17d84db0a663a246ab442186a2361c11e819302c6185c0868447016e0294020801d0e06108420884930a42139437e8ce3011e07a42c58d568dfb00cc2bd80ef1a1a07d40eb811b0dfa1c4c0d48d570b16340a210c23d07b612bc223870306a2010421080691b3d1086257849d088e361c3818351047a064c0468617021a02cc0208019084234346848cdf0972501406a8da503f2344467f858b03de070a6d2c0330082011468382fb006e1ca416e94231a091086257849d088e1c0c1a880410842367e2728ce28e3f162c0e1442183ea0d440b1861701de02340228041006e075c06294510dd213942108d2505f634da381c4ab2889136e0fa80d121fd108638386f30842050220fc1d7083b031438f4351a84a02342248617005e361c11e819302c6011438180cb06a2107c7b0841d00a60f6ca118f34883b1124022802f01de111c05b80b30db61b7412d876b0dfe1f9426d8f5f0a661074210849d095e16747ac857b08f5107e0658449006e107c6cf8da522ce36d26d2c037083e111c224802f01de1b6c36e825b0dfe1f9426d841d095e0f6c7ce8f0500de4c6a6cfc037083e1124a1183db1f45107e0fa80cb01de37c414d82fb0db61b7c12d90ed0fca108c210923486a311241a8841f2846375a20fc449008a107ca118f60883f075c03480cb005e00dc00d8d9f00a6107c38386e921ca01f220fc1f5019600bc07787e90fca09dc139841d0842439a1a8c0ef06a2032c22480b7016601146d78da522ce1b6c12d87e5282637521a8c0cb088e112401780ef03ae107c6de835100a536f61ed8f34883f032c224802f01de00dc20f8d9f1be236d61ed8f049b3f075c0fa80cb22a9107e034841e8e07111c224802f01de011401b8ebd1dce1c0c6cf80690186508c759841f846a107c8b3841d25b11c0e38194231d651c0e0228ebd005e00dc14c82350e0612bc1ed8ee31d9601bc1f192d91be1107e11a829900d2030c8b386db04b643b498d8141083e026c1404d9b8a3e1a4a6c9c1d7039a364a6c3c08d1b36361c30b8167089208f40868043008220cc0cc9425008a3d741ec8fa11b5b0a6c4404d9b9b0e0234224940c9b1f1ed42d64d87888e4f4402084e51aa91cc61ee823c8e4f1a24282c691070908f630b823d0082023422380430a0a33dc22493d120191416020823d0c2e059c282423d847a0104282d42509ca350211ec73101960334061808d0892111c11e8f871b7a1414763423d888e02dc05284f5008e1cc406583df04791c0e052801d0826024426d85cf059a1c0c39382628e63023422480450e6250947a08fc522ce508c7864d4d895613ba398c6db04b602342248617008a010c39894251cbe3d04077921107ae3eb2398c0410c2e04340218197011a11242dbd07d28550236a2d83dd0119136e052801d011e10440e584da8a0b02dc8e4447985ba01f2046c047011a3b3c23c83db1d9111e630b80470086023471c80ef008a3aec0868d4d1bde02cc00c8df105f61b6c891825b24223b6c23c81cb0a0a366c6c7931503823b141c592d48a0b185c6a6808d008e11e40e5810d1bde011475d8df10dc61c1417d829b019a029436782cd065511e602380431c7203bc0868def008a3aec6f886db04b6484476d86dd0e4a1bfc374802f0236148402280471d760a6c0668447014a007400d8ee122fa104420a8eb1093a173c11a807f04c6366c16682cf0d9e3b1496081e8811b50940468e911a9a185c0b58447008e011402184e51ea639b47cb8df108f23f8a26dc521023511e6077816b005e0d4636d86dd04b61bfc3f2811b0a66)))) (q (q (ReplayFast.packedGroup 6 0x48ca6a551d877e0cec1c28ec9070e056aa8dc5c10b764ef297bd2f7215d54661a18692aa27195433950938172084484955079e9611cca839513075a3e545bb551789ca5456a2590aeaa0f3b3ca83550ba0ba099aa6bc46909e93d2e7a594d6aa0308540f44f4baa02542c1f68f4aaa1754041d6889d2a1606dc78984810b224234348839f07864b8aa85c3ad08e6542c5cc4f4b89323d2c78955139e264dfc7a5550b875a2df49218b8aaa035404a85551180560d046cf54b1a56e0efca58550f89c63c72a85d50b299d54361d68b8a8f3b1e743d2550b87da12642049503875a540aa84c1a32951541e207950587da1262a81d14116c9529ea6b94a714a5540676794d6a9ff1ab42e38692a9fb098412e8ac4a9f70ebc55754f9a9762cc2a7bcd37073953a6346868929d153d61d1839f062e0b12a79c25d158153c626f85a6a9df3d0414d8d40a9db098455e54eb86764e1aa74c2890c31539e347839c9c6738cc52a4a3f875e28faa72c6ab0d25538e2b78530a9c31ab46cf54df8f4a201c2c09431a86242ca5bdc3ad16f553761d68b7ea5ff4bfc9c054db83460e8aa6cc8f121ae532a51cc3af1471535e1d683af1479535611581eea9a7044c29254d197160eb45f954cf875a2e6251bc3ad146d533640594cb8cba1a7c35d54c9875a2e32a63c3ad1725098e19a8262970f0eb45c354c584b240aaa61c1a30741530619983a2a97f2ca41d88a48a97b0ec452054bb87622942a5cc3b1149d1eae3d587eca93f16c434c902aa4d349a42f054718f2a41ea9bfd49f090206dc78985910d220e7c18b84af058a07aca38801b26fd52de2c68692a96b0eb460054b382262652a38c08703d651c40f654b19a6e3b22a57c65d17fd477e25391df0ba928fe1d68a3ea7470fe49d14f4b9e963c0c0db81eb03da08ac09454ad875a2df2a55c3ad14650b863e687d10f6e1e2c97d82e1094d28e61d68a38a9530cec1df839ea94f0ec459954a58d1216427a5c025004e3d2aa51c32305dd485e90b8be2a9432f841d78a90a93f14740df8590a93b1aac307549b86764b32a4cc3f309961252a4bc691073d52561d19493873a08240e14841908252461d783a71091210642083ab115d523e76d88d6a91b02ac24d548b8d561862532d0cf075e2992a44c077202a14c41f68121005549ae03b926aa32f01dc29883ed232d521e3e687b7270152160468938a90708ac95a5463817202eca31526f8f4649baa40c027025150e6a1c86b8a8ff0e9c629547d87660d62a3dc335069551e627580bea8db0074a3654778a2e00aa85fc113217d51d61cd8692a8e7088c05f5471845204a2a37c1af03d551b605b849aa8d747fc3d4880b0d7551a61d58a4c8f831e543e05467951e160aa32c24f04821782a31c2cb0052126aa30cbdd1f2a2f8aa2fd41328bb4ac4403545b8d1a1a1c2ae54578caa4082a2ac37f28a7081c08081c2a8a31d6c5e5544f8d061492a23c0e709e95116267866aa87f0ebc55854359f2a2fd2979d2f30a4950c61d981a3073d42ae85591fea8571f2ca12c7d70ce5508e2728672a8271a7c32a86baa80b16cc76353f9a54a19d49e8c2970bd90f261e4837ea79f386c3388e14996b195465a53c18f4615f2921c4fd0afa1a5c92153ad80560d0c9d5c5190d25425e27e923b212e148a9cfc39f27170ecc400537d8a3205549435335a51e1fba56ccad917fa4cd45d453338f421eb2990d0bd0a514c6e736819ea62f006c05a82caa6230cbc17a44f789ee1ae2972c64f19c5438653990e0a5b3193c81052d5a4ee193c969c7c910121af2958c7f1215d4a8632a9312a52707fc05f5235870e0dea459c08d1165485e1d78a92a42325fc2e952078d2e40aa8eed2610f1e1f2c291867f0c6d47460cd8465032d2136046884ca39f492493b492b811a24aa8e4c247062a0b2a8e0c0fb025546ce1d38992a34709041355183875e213a8bed16722ef0e9c1d78a68a2cf29241d58bb094e70ebc5395155863219aa8a5c3af109943a65db83ab149d43963da87d0a1c32eec1d58a52a19f29141d58baca1771a8c85d508f83f643a223cc0d108f117ae34f85eaa10b033c9e7502f80d24eb2806c6a125613f8e26393209fab07f49034fd385f24742362c0cf0d893e8e01a94469f2f00f4a294f958c9e4df27c8c4c1262d3e1e18893109eff08142d145858a061612154c30305511ff625e87fc8fe70c143f947eb805a1faa750c2491d4134361058d0c9efb00cca2747e980761fa23e9c0c30fa537161058dc48e6317cc3984f718416485a7afc63b211d3d4e18a902e9e073c0c0484f5187da12527a5c2c5017a125279ac5e904bd3cc60db85929e2706dc782c5910d220e8a781c0a901560b1401484949e03135469ac319017d346669a8d1905363c0a69ac297053234d2739c29d1ce53bc6268854324613b8e27185a692bb01bc4ae901112d93b6e1d788589d9f06dc6d74ecb847e0a32764c33b06f93b1e12e85d29d8b407c3c24ebd8f161f7a75dc56d0ac93ace12c92a49d630c3c1494ea3804a09aa750c36105213a5e11f82909d2b1a3c30a4e918cf24bd435c4e8d819a097a744c691070139e687080549ce705ac01791a29cdb057c8ee81a08e8f0b3c3a34e59899e0c6431e866884bf460c12f4e5789aa392610885a09c7708e49cf4e399f7e3f443168f7a9c67) (q (ReplayFast.packedGroup 6 0x493c2504c2ba4d22f4c5e28c2b09be1a5c1c386b713922b4c3fa8051285d49a695887a52a124c0a919d521179e2f745f18f4b88ee51823c9c0170f2652a40d183ad171a2e645ba933316cd1e4e00b87932952068c7a54c2ba56e34dca5481b3035e0efc764837b0d5e056c11583e1061a30aa7a5c3ad0d721fbc3fa87a30da64c0c5c58b6d18f7138c84b4c2b858a2b6601484108f27548400b94a903460eb45be8b7716d24ccc5ad46fd8b764b2a2fdc477248510ee97c86b4802f102c56c85fb2a4210ec28a8595090a005c1eb896903d510ee65d8ad9295242347a585fb2a4246ec2f084050c4a005c35583b307820f0c1eb81e903d6043463d84f90d220e8ca7a8d3700360aeca36843b0dfa192c61590230a4e1e4c369926923bb508c5e650958d461af2811d4dd17c930ae56c8f4b197646ec20285e10c4a17ec3558c7b09f250e456c8f4b237610142f08625185617ea63dd519212930ae00b83d707860f041d986ab19763d2ca90892b246654f421d83a31a6e408a56cc1b72a6201cc2fd91dd080a30ac95b840b0bc25484a1e90cb07660f041e883d52ac6199463d8ad926862b6c59a94af064e3eaa9a1d553268531ee2fd81b723ba54c4039840518564adc2f0943d21960f04ab1840b03465484a468c7b299213f4aa2548d836e102ca8b948caac71aac30a861120da558aa8bc6970d6e1fbc3c7914d2a2d5236a90948caac710ec8f05553a15e1fbc3fa878f0da645345e28bf109ca544a63dccb7197231ec34f865d2559545e1d68b8b2a2e2d7aa98c0730bf64774202840b0366548431286ab212a13e4a9895530a461e4c3ca86d30fee1ae45e68c012ac3193ca11555397c64b945f255318bf606dc8ee8073080a1aac0d9909509f2068ca9095312a8a5372aa7c3ad16cd5516291878d075a1e842bf8b8caa6317ec8ee8073080a1aac0d990950816548427c94392919541e19392f6a91b1a5c1d6875b16b551b635585a10a9e135430c543da2ae099c9bfc34107391d663518758a6872f8c96c8be4a4d3148c3c683ad203e2e645a286a3252147760d981af036e01cc2e085bf20be50f4aa24f4b8d1e1704a7a4017873e0e8400b83412a9d17ee2fd81b72a423d2c81285a3016202dc24084d109aa1654202840b0d121a34348851d00560e8c69b94650c321892849d131214e30a2812c0ad21253d2e9bf8f309ce713342d14cbb80e201dc05180b12685209604688248dfb021c4b484b109ae02fa2fdd521081615c465d85fb0dfa0efc1e88e728dfb102c2029521002e30ac1ce83a106820d0ca9e81e320be0294a3684f50df939ce20291dd1ce600640208043204939ce20291dd1ce601cc05680af016248ca739c40b080a30aca9e954507460094961812924d2067caa9948d00c117ee65d9521081615c420293670bf630aca9783d1116637ea65dc59b2a42102c2b884050396177c7908e731f920f441ed80171e963e9465d8f6521fa1a2ca988dd89ce7166c0e58e292a5e0f741e883db03de3f749ca8e729977176465d401780e6005caa451dd84560f5c0ef81290032552284bc64f0ce540960cf81288bf717ec2cd9521081615c48044c2ba8ca553a2fdd3672ac2166c20584052a4217642ef8c2b07ba0f440f481ef1e9606bc04389690962409434586b10bea17ec1ce84d70576553a812c5d92a4232ee8128624985717649b395612a42102c2b884052ac632ec10a83d70c4a40943458695073e0e740d181b303c20a946155025a04a551400c851f21294096012851f2a553d2e0228d371bf754f41ce4cbbaa42102c2ef85d926ce166c2b8840503d240940f781af03664b0c043896909624efc6fd8f4b212a1a2c2fa85fb0bfa135c65d82bb8036094415d80bea12b54aca88905f008a011c05a866b0c313d2e358952b19775514a4288312a2e2092615c40b2a4215c4ab0956326ce30ac25984d90b5a1ebc3d887a30fe21accaaf4c2baa42101428f95610b3611cca838f4b212e477465d8a0b212a30aaab1c22b03d24b0c0cd55618816101419d94a9256e556c0d781b31a6e5474356954f0c4a5192aa7d54f2a89557e1d6953eaabb10f4309555b80e60084a7a5553a0ea078c81a84b2aa5f166c7e45025a04a147aa90d52f2a42103420795532869556627184e5177d555e937909ea66711dc26f933297532fac4e78ba90a06422aaaac5b50c9a18ca999c5a726661602aa9d2e52aa141f683e90aeaaa31a5ca28544b89c2512aa1ec5a12879553e05a82c4aa9b07a40f6822d0121552e06d8330a86b30045fa8bdb08ee50d2aa4c39f074201d4a9e554780e601d41d05545aa7a00acaa1c1b329e95506055859caa7f2e3484f8b84aa7b0d041a1802aaa7717041284e739e42356c7748e731f4954e605e80ab066154de27184772a4954d618682c4aa670a941d0553183c60e7a7afc39d1ebe1a4aa90d5212a5f143c0db85951d9e1334a97507d89be41f2a97c40f1ea154b63279418aa570d042e08692aa4b49bc808510980764422a90d5212a4a54aca644cbb92de32ec3559510aa57103c1d6951eaa4b533ca90c40d081e540ca9095252a53193ca93c4e32a29549663795178c9e545aa90c697075a5484a91c4771f2954863ad8b58a57f16d432e92bf26254a2e250928b0b4d547e7ca847716e9530e33e83b30c6615fc15294c2a9ab) (ReplayFast.packedGroup 6 0x2d142d986a321ae0a941ce83b30d7e201440487a30da6160423b862d16ea1024a118b66a4230e7c1d1932907660a9434a86ab0d7e20141d687cb17322e5c32e9580a3bb14346008bab0d4648440d1929d054a0e741d986bf100a20243d186d30b0211dc3168bdb08124772908cc01073e0e8c99483b3054a1aaca579582a12741d42bd954321264adca548d37034606bca8e86ad242250f43d4955ea87b202c1d68b9929962e5a908cc0117da2ffca1e909ea12741d484981a324222fb4ac583b3073a0a9494e5093873e0e8c1d982a52126201c94e83ad17322d145c285b30a06540294ecc01175616cc86b5211ab1e15ec281958ca0eb484416c82bbaab606dc83a94f5074634dc15d521185aa409416cc2d917194096287957ea04715a493e44a789c611f216ad59120460b5459a8b990b664a74348833b168a129c5c684fd2a024842253cb990b6606dcabf926d0b2a40942cb84732a66229445083b30782429c05f8805211a08b43c38b7503d601e4253529d97324a745c684fd296a068c98187a50f4e1ea43c887c9101610ec95f89c1172e54045a283bf070e1ab4a7b5501866a1a8c3e254b5a9520e7c5a283b3066a1a8c99c90a6a53b22940db839f074641d4a7a83b31a6e4a7415dc1b70746093c014839f07864bf428a85970b2a0aec8468494a53b554c5c2810d2a024a7216ad023296a0cec1998691075a30045d585b30d460b545fa84fd0f8a48463d287cd100e484216acc010b6606dcabf926d0b2a40942cb84732b320b545ed559991b6237c84680bf078254cea9990d6a96b408cacd94b50b6656641d694a903464adc1528bf526061e9c3e486338c9e18caaccc3ad17562fd4acc81a326061ea4405942eab3316ccacc559ba96a16cc1d681b729522eacaccc3a3054a435aacbc26117e9565628b85c529c90b4632782d0ab274c0c89b90a6a1af193ca1790d70c652de65bc83ad17bd564600b82e197260eb45fd42d9875a2fd216ac2e10c6e0b5416c5487a90e5602814d0290d71098e34e8262ab1f0eb45c2558dab1a16cca67558d875a54fc5a295890f494d961d68be4a05340a497d479d8a061e742bf51dfa6ca1f5216cc2d923bd53de19d94f71d91562e350850325e21afaaa1c0252a8553b612e94ecab130cd435487c4ab0f068c0f442d184b24bec9bb82d0970f2e1c5f7529ba5361afaac2d11525f5560eac090d70d81530e33e857ea42316cc32786c129861aea168c5b30cea0b4416d92112b014fbe9f785a8a5a74b4cac0c5b30c654ca699494f4aaff06dc9368595204a39caabec4852a7955ee12c89a4a7ab13949ea5579a51e5092abbc5b50d4e1934abac27b0bd905ce0b9817903d11e763ce853aa8f3133c9d1849a89d313a4a3c5573951e18c2ab8c0290a3d4d560db9354894311dc250556f81be0192ab6c3f5088955ae2b0856309a21682ab4c4e10941559e09481e8aacb0c749d455638156168aaa9d2991709491634d9244aa8b13542ce5535820a0572a46d48d0b4d4f4e9e985a6aa6313940288d54aa4302ec27955198caa541aa8bc3270ce9537628b8692a99b138c1938e90a993193c97b54c18f96407c95f54ad8f4a1e448a652ad8c9e4ab2a46c7b50fbd51b669b946186ca0e72a1ec7a9299949560c992549f0b3e14402533387664a821a3c23f0c29005e1a381b7002e4ccca1e8bdb09c6300459a864f29522eaca1788090da619dc1938adaa87b005c99992e517b24be634b92f8a667005c1a381b729524ccc1d68b9916ea2d142719435a2a650be32786a30d754cce1a381b72952005c1d68b7326664d0e34e86b70fda407ca965333aa522cea5b9c69716e64be6271907ea597133424a4897854a18ca1a3c017068e225c931cbd317ea54a45f949bdaa264bd485a4897868e225c00b94348f6316ec3d84897802e0d1ca908897137a13f432794191e97498c40249bdaa423d2c5e7489797c62f64449c4fd09c6169c93187ae8877044c84c4347802e0d1c21d94c88c575274252c31d051910ee1d68b752a462e621a3d521094a18ac1d68b7717160d1c59e869d0d6e1fb480f87ef0f961e3c931852909f62e0433f84f9112e224c08989bd0ada10ec5c485bb0c3610dc355949d0ac615740a791288877197431986bd054a0ecc1d0839d03660d044554347aa420eb45bb8b8b06764adc1528d370d2e0d1c27c867f0dfa2e2432e843a868f1a5c35b83ad077e1fbc3f6878f0a4a044c1a389bd0d960e1c2da8ec90d5a2e22958c2412a6918ae00b862b24d31a5c83e50bd870e49ea3d8c43729391e4e15294c08c5718aca909523295918aea9083ad16d1129600b862b2a4212945ed8bcd25622f92252c62b002e1e4c25290bd17462f4c3d88bc4a17b42f492095231795490626f90a5229942f65df8b9f0d3a1d6a252c62b002e54843c98bcf17822f745f18b2909be11dc920867f217a1fbc3c387cb094a0b6431b524197c648ce23b8c2aa17b405c5d04c2ba4de15f2315c793002e548461583ad0c562e345cc8b7524d22d9a315c3ad0c562cf45af8b6d0f631a7426f907e8c5718ac1d686972486490423b87b129e22d92315c4fd075a2cec5b983350d3a490c92086b7100e1fbc35d862b0fc541f685e914c98570eb45b48b7f20fa2d6a3c9d5210f26005c9198c2b17b62f34958cbf5180249a623b84df23fe))) (q (ReplayFast.packedGroup 6 0x52b2afec0d7012157ee9358594abf3029c1148dc0abef17842df841099eb05ac0b28cf4abeb1abc2b155f38d1e1a1c1bf55f18e2a1b72af7c6090d2557b62c78595243a082c05f55eb8d5a1852acec6ad202a5672af4c50f0a264312af3c5c104ca1782a32d465059557960ff90c4abc707bcaf0c1eb01f604a2aefc33f218957761d38c3eab5b4d14ad654dd805606ccaa454ad8296042a9d5c1b302153dce35794dc9edf3c8c6ae82991ecd38dea5691fe9bc30db43494ceb9bc2342c71b8cea9df71aac9d54ef980e601d41d14db39ede36cc77c4dc1a18a07aa6dbc211073d369e6d38f731b820b5c7834da79b4e0b3c16e8db69b4f369c1698efaabb755f49c255d98f06164caebc4c70b455756309902520b54a760da929ca70b14549c2555da04a5572ae9c30d0626190aae8c30d0585573e103815aab9b090c1334f85866a3e12ae5c20702020562ae4c2092189571e01282669c7b356c7b2829b1f49378e1d48b2c99f72fd41d38c5e99df33ec6f98cef02d2378a687c0ef028133ee6878cfb02d638f2687c16502ce343aae2c3170595570e1fc8492ab830e041be820d02b5517635f90a728b956fe6a18f8905363d0aaa0c0a72a8156f69f992eeab77054485b92852b730c6c14755b79ce61652adac31f0cdd56ce268843eab6343140f455af892249d2890d12106f556b601595ab8a3a06d4ad395a9a5961652ad3c58f0b2212540da905eab4b02fcad1c599036216422fdcafb0bf62bd2ad0c5e91639567e356959daafa1a4a9eec3a915e534c66988d1527ba3bbaacdc3812b330414349453d8a7a151482e55918d5e4eaaac7c5bd0c8e455c2f0557d867a55f2ac6c3630d2555fe2a695338a821a4a698d5331a6155f619f802aaabf3e4c6a5829b1e9d556e0468870aaa70c7414755519f063f7c1c88ea8a86f00f4a1b554389be16b2a9fcf431e1e0a646a15533853a0a5c68f551f89be112aa84cd471f1a540e14d8f46a9eb1abc28c833f0d25534680a802b024214c2a67cc3f298b0e9c5e6547fa8fe2f92111c223042542de35790b6a96b022c25954af82a20deaa39c69106f94a262bc92890ae1517634f8c309a633cbc9ee8d30a87b0d148b7543183621652a12c157250d4f6e07e80ff0d25227634b889ca6e308a4a395335874e2472994c08503d54a7628e8590a3bb0e9c57945e78bce1b2a637c4e509c631ba7c2cf850d793c162de82b90c86191c03b864b256e42248ee929d036e3c141d0905525e2251c47e86a325554a7694e91dd857216f43238643099e42248ee868b00ee022c468848705e654f481e85df27b54bc63258ce2a3cb0f048f2529d85724a2e2de86470c86484626793aea3df06bc1d051dd80ee0e8c1ce81af036e0f0405f801d0926424e1ea88d0a113021419782f0a0fb193c8415075861a0cc25bbcb772521409635586109ebf158c8f7855c974706dc5d14f03a1d611c26c7c6271f9532be0db859497530b746924ba38d224d64abe859497230fac2204b8b8b6618c25bec3ad15a52dde95e958096e7140c8444b678f76509244ec6a10d4630a216ac3ad17850b46350850325e21aea131c4fd0a0632ba00bc01704c60b445c883ad17f10b46972801705c2098e168826305aa22741d6950308122dca44ec2d505a2533a16ac26305a2300485787f70f6a55442d3840909c62f62131c2d505a21a5c5b38263075a2e2c83e8b7c84c7098c16882d516ce1a44abf93450d2206dc2ca8697075a227435b87ed0fee407c3da90b30b520ecc10a83a103d655f47814b6785a22f8c5c082d4951f100c01542d1a5ca0b423e2c631151e1602168c2d10f8a0b54131833b075a2d145c686a32a3e10249568b668f8b1f1416a826306760d0c1a086911d9e06dc2ca85990b2e2e8c2399359075a2284a44802b0ad212145b38b7716e92e8e23985b311b62eaca4495990ad22f6c5e68b7789be4a2a3e2c2d50b66098c19d83330d2255fc5bb8b45170a2e3435485030fc61f143cd87a5211654fc50189c096ef098c199833b0b660b54348957f075a2eac5f686a917ea140c3f187c50f361e94845909f13a2280e0d1812314051b662e28d8e894f06dc1cf42c58d56367a131c4a704c60b1436c83ad0d2e1adc5c4867f232a2b0a253c263058a1b645bb84a7139e42745f190af0a1313f45c444a78d2e234c46b90af0fda1fdc3f88b89203e1ed4a6f850921661aec2d485a7096e0c2c10f82190df61da42534b898fde1fb43d1901f286215fa5bbcbeb16ee08ac8578b810fde2f8c3d181232b0e427a5c0d335215d2dde5f5869b0d6e2fac3f787ed0f461e6484f950917511b6697282c4857716cca62426384c60aeca6886d904c60aec5bb82c48db3098c15d82c5165a2fcc56982592051098e1628263204a1b64a688b778d2e16cc8ca83ad15791b665f9952d17ce1a6c36c4263858a550c7af8ba304c64adca548d37035e547435694d1075a41d45c44263a9a216cc1d68b77167a2e0427d82629747550c5f98ba3256e52a469b81af2a3a1ab45f890758cba338a5d1cbf30d2e2e8c36c942e9ebf0b140db939e9e5351748984b99a6e21fb2162c01705aa41d42bd90930a1a47741df92b729521abc13781af26563d7c16280bd0b4248441d68b99158a09743278f28a4233004168cb3505a22b6a8eec50d23ba48440d183ad1732) (q (ReplayFast.packedGroup 6 0x48c67c48e78d1249b47cc88e50812239a7cccf6b0ade452a7b5c04500863d941a98e7e91c304d41ae883b0d62242c40088e107663daa470c35d016e02cc2d1804311c20edc48888211e970e249b448e19e9623827b5c0b706ba02cc2d186890b1e1a2c0238045003a00641ce926d024a14c42bb84630812184c48ec63d092920ee05b835d0166168c344890b0b1e390c49c81350d2a1a1c00e80190d5a3b0c35b8ce30fda192c80f891d24da049429885770812125492b883a923b3d2ca09891c9e970e9c49c4ec38166010c0208019070e38141df81c10456048c0cb490b9c8602dc1ae80b30b4624e409a80430082006476186ad1e960e1c70283b3077e07041158197074e0434488929912153d2e02380450086010400c81290ae63d9473f8d5b1fd238a40b388cb105d3b0e3448ec311d220041db890b24da460a761c6891c9a23ac40083b710a321444884e4d8d2a507435b4e43816e0d7405985a3294938160228043246920ee1d683af1075239e77188e6908f0e9c1d788469a5b011c0208d4f0bd2358a67cc1990ade4ffa5ccc12329c525ee1d3891090a349b4428435986720d6249cc13506ba02dc0598047008a010c02085a3127239bc6a78f5512f620749f581691dbe218c1ec829b1f3125ee02280471eaa010c73788011f720d4c1c388a692730d7446080b70166168c09a804512723d947b484631165251e0b485a892731a5446588cf0d5a229c45084fb0a6a22f40218e7f114e200442b88b30ade0e22465c5e919c52286400835311372e6480e485780860d4c7314135826a236a406c0430082043408a81970456216a36bc115022e179e0658221223e015209ac35d026a25844aa84fb016e02cc2d1880d0bce13ec023804500863d9473f8fe91e961b5a406c0b70166168c4aa8019106604a42b981131c511b5e34a86bf0d760d4c2f488fd0d5a260a2f3c57108c63d2c213c695008e011402186bf0d760ecc3258613246a1ac209ac35d016e02cc2f381350b4658ba09ac5e71102023449c8043008204d4419856f033a09e60918e04826b023449c835d008604d473084631cc904d64b08817016e02cc0238041006e04dc098813511fa1ab44c185a304ea09e46a284271f71179e1ae808d127202dc05a80b3008e1b5c2f3880d0ade0e2435689830b4619b47f6480d816e02940238041081213cc23846d7816e029402286d7071215bc204894709e6138c7ae46d7816e02d405980450d5a260c2d1866d1ed5179e1ae808d127222042f38961102e02dc05a80b3008e010401b86d711fa1ab41c389831066168c336865504ea09e409881351fde358c213c425084e013c9fe46d7816e02cc052801b04f6260c30d84090b4625ec135894709e60974a8745e7816e029402280430082006c204894709e6138c67c8e4d081a0a641358e4286bb0d742f388db0d161a2405b80b3003a52142b4840925de16841d688a1074e0ebc49186d710b5179e1ae86ab0d161a2405b80b3003a179c046945f126a15a420492ef0b420eb444d83a7075e247442b86d7836e32bc1d182b90929179e46788b3081a0d44465435d8d5e1a5405b80b30086010400c85e725de16841ae88a711b6203436b881c901b1a543458043008200648998801042a0ecc1db81991a5a22b21aec0b70166179c97785a10d561abc34a868b0086010400c835d101a517c479882f2266200410a83b3076e066448e8d2d894e04aa406c35d0bce1a5402180410032058c36bc1290d6e501c677435d816e02cc2f392ef0b421a2c0528043008225541ae86d71066044c677940f1c2e0f3c25382308daf010c0208199045638121aec6af11fa0cd435589830a661a5400c812b0252072c1158163110209ec6968ec306ba1b5c40694129a5b260c05b80b5008a010433686551a593b0e0468983016e02d402292a90cda195476152a9819607d411087210dbe1c2402a80030281179e35586af0d2a1514954898311b623f419a8955008e011400c94850ada20cc094940f0bce25bc97e8e048bcf044c21d84fd1c0e38842f3878ca553151435586af0d2a1a2c05a80b3008a58ec45388bd119e1adc45987ef0ada1e3cb1e963f079622b41db886307124aa2b1fd2fd0a122312b1ec8bd271e14a2b1dc6950a8a1aacb1d808d129e24d42b6882f217e259c1d383af123a4bf442b563b8d2a1adcb1cc7ed2c6f407ca095635833e0674115812aac6715a49fb5631a5ea1ad2b17c0451e8905960b381651a2558b668f85e91a7d58ae19d9250ac53560412982a505dd4fe62d88805100e20243dd87bd0da64fe2b13d2570572539ab12c60b2aa533b634f8cec88f300cc23c508589724212b11c1652c453e8e0638fa286af117c1ab5101807a44023a5c03b0e95488e0fb9222a85b00eca16562383ea343a397c72f0dc2014c0028280a43f05a4842844920c61f940088003243d44e6197832d017d302689c8c08ac431eec2eb561f8c9619cab0ec0e72255586e189930eac33385c6a181671cc1585e17a82f3065a0b2ab0ac2e5079a0e82988c0852621584e26b948b0b35584605c80bb0cd5583e3218f530c3143f67c48f0f1b8e43f47a1560daba60cc2b05c07300ee1652b04c1550ac656cc2b0560782aa0e02b02d57d2b21580e0a48380ac031a24345810aabff1a2cab554adaa7a00ac08e81b30a32) (ReplayFast.packedGroup 6 0x9de00e8015022e08ec13e8277203a0234671864b04f109de13e801d022e08ec13b901d0fda407c0598047008a010c00c83892a3a44c467183b30c960e143478619266909f61ae801d002a045c11d8277016e02cc2d1853b0aee0e2480e87f70f6a1fb43cc901f0d36011c02280432262338c1d9864b0616197c1c2833304fa17a47f68d2d1cde14e423481fd0a0e3f940678947101e1d2a29dc277016e02cc2d18163031a064c978808d008a010c0208ce30bce393c75f8d290a76381a2f3c047008617a46968edf1cde388429dc0cb0fd200bc73c435d803a005408b823b04ee40743f6901f011a1a6c05b80b30b46011c02183352262338c325813d04f209f41a985e91cdd09f6023804500863d5472785e50a6a1b2a13cc69b008e0114a0e827910e224d430c85bb0b5e46544984279808e01142b78875129e18642dd85af232a253213bd01d0fda407c05b80b30b4609cc05b80b30b4640743f6901f008e0114021913119c63ee47a283b30c96232c1bd88f30c32170c32788f684e7011413e91308477045c46090af074e1fb4488901f075a2244671864b2a5a504c4ad8959030b170c92b413ba80e42ba08bc961022e02dc05985a3003a236c09d818511fa503c0598045003254720c2c163027b0d341c4413b808604ec9b488fc8277236c02280430279045e00a80b70166168c00e8045008620cc08b818d11b604ec47e813d87020ceca07413b831a043411d929904ee0d4cb1741179066005405b80b30b46061446d94850ade255413c8277102e02340238045008200dc1c388fd110204f408b83531a521b5c703411782760cd427d8dcf2532045c139427789f61a8429d928d0f3509ce09e85e71a9e34a409e86a106a609dc139913127d2201406984b90fc60f9c8734185906600540218041032e085446d818504770d744aa41858b521ebc3c7880d254500560c280b70166168c02380450086005434b90af0fda407c3b2913127ea3fa47b28e7f1c523dac1838535119603bc0fe8167027e08ec8e54765802a061405b80b30b4602340238045008601047f48f651cfe356c7148ce31002232c260842d01de07f40b3877520c6050200ac185016e02cc2d18961008e01140218041006e1a849fa8fe91eca39fc7148817005e14d40b380ef1066066410a827912aa25044b785a90f5e1eb43d1901f0476404484f913107c600548a742798b524a343d741a5836e525a0c2c10d016e02cc2d180450086006400d81a5025604a40e5816304f24fd47b28e7f1f9206140468ee901961d947b58307289247ec7d28f2104ce0b3417587eb1bb11d96400929912a909e600c81a5025204ac05b80b30b46010c020896111c208ac4758387033d069605b80b30b4600740d288c112c209e4400427d90ae3d1213cc2791ed623aa13cc045008620041d98385067625ea0d2c765016e02cc2d181a504fa02dc05985a327ea01140218fc904f220cc7b28e7f02d23ba41ec8dad1f4909f60d283af0d4201147b280431cfe011c7f4853511420694059801904fa04940e181631d4e07e407b90f10e0e1c548fe427d8d4201147b280431cfe011c7f4853511424fd4091881502d2032c0fa882d0d422004183827c902b1a8489941a5a7ea1a84022804311b623142818f651cfe228445381a5107e048c40e81692265069646280b30032072c0e18ea7034a52a44564765816e02cc2d18047008a010c00c850f0b221d9435093f5102a236c7f48f651cfe14d445088a710563b0c092482b808639fc84d81df1056207240ad3f50a1e164400e8043102a0ebc42d909b03be39fc419882b82d23ba240ad3f50d42011c02280431fd23d9473f853511420ebc022850f0b2202cc0218019102a426c0e0884506764e2c1c24815808639fc00c812524da077c774816927211d9628788c1074e21421aec56f290909f635b87f70f6a1fb43cc87ef0f46140c92290110b4e14ec03584b7221104d607785070a7504c67318ed51a89007600e883b016e0d7405985a3127204d434a803702622054473882b0aee1adc4008ce30fee0c2c3da85a90b4e086410f84bb01421bec3b2877904fa0d341d383bc84fb111c35885e3085a0e249f541318d2a09f480e880119c61fb41858799105e1ab44188b73026120c60218f4b11d920be4008ce306161a54358834d026219544b34131a03a1fdc3da90b90fda1e6428192450a7604c41d3915a84fb1a2c416827d0d5a20bc34a86870d6e338c3f7864b0cba1e8c4189011084f11cc320427d903e200492283b3076e068c1cf8820803b20ec05b835d0166168c09a8695003a09f42b886b70fda407c231842684fb010c020801911c209f41c3963484fb23a472688ea803b058c05b80b30b461a240528047008a010c0208037003a006467c8e43088e15bc2048f651cfe356c7f4909b0926023c0e18ff71bb23a9c03783e3097a00b406181f900aa1b6c3b7825b0efa10ac13e90f09c8702dc05985a30d2a01140218041011a1adc6718801125e1fbc3f687f706160ecc28192450f461e643da8e051cd2404429d85390b4e1ac447285e306a61b146944cf991ce15bc485c08d1259239e02380451eca3fa446589590d5a23ac470cf6b100120ee4858e43016e0d7405985a3127204d441d88e10d2a02cc02180410032023435b88010fee1ed447381c10456))))) (q (q (q (ReplayFast.packedGroup 6 0x1e366c68de68a931e843c6453f8a9214fc34956618a9e1554860511d81964472b2fc3a7169128ceabe928493771abc2b0498f931e26ec5198113145126ee08781111651263e4dd898f022a26da0a1c1690285589626996250c1600a4222565d81de1d2ab26c06d2c99596e56b83a715dd5966998932d05e5595e87f942d002210a2b2acf111e8e0a646a35653874608241ce4a91933a2a440898a50a76f4edc68956518a46407c33e86baac9f1a3c31d8d56ac2b094c6794fd5876e4fa2745c1671fa9384e2d0963b017d37a67098cf1053638226cec107038122c620a802904d9222628694e4908701cc1c39615116120f642183af1079210e44488429b33138c2d64889876222226c8c8c9108622ec46c84771b21364e6c98d989b2301dc03880731b3a37a474581d71b2137a603b807100e636746f4483d875a20f211bc0d5046d55ce23b95730af95936181874aac97212c13356498d161a3c307564780f612a2b22d1e10c893a562058cba92d71a2c74a4943930225aca918942a3cf01d403991e6ac8701dc03a8646ac7701dc039963b0b2559060569641268a168ab20c0b1015a1682b1fc52f082958f63bc8f5aac7701dc05880ad00e6450ab1ac64f2a0d4b7e2dd92deab13140c23b95890f9a18c2b18c11f029615ac0ce4d2d804e146c2ca8d2d0b1d24062598473120158761158123256945a604581b5036200acb0e916911a158beb1482b51bf558a601581bf2a91587619691390902163c8c484b2974706dc5d181eb07ae0e7ab0dc5bd004e0ae41a1925723b60e8c26781bf0925581603a807723b557c615c8cf32b9f0bccac2c0db011d55e699887310c8555d618f8642aadb133c8de550f89c627f2a71d1510fa553862418640a98713945e154b792f64092827c58b209d529612e8a26a94706dca54549789c612a2256c4ad01ba51ce26184f0a8cf0354195543d8692527aa15c2b9256d436e86d85d0a83b004c140540783fa343a9ffc0e505e94ff64e8826114194fd654a811314a940b635683848f8b1f1423b902d0cfe519a3e2c4770f894096812948b086e189a9f5d58525214e462e18642a6d30ae41608268a6b71a9caba53479e8e39941a98fb2a6730a94a51533588e64892417c323105d4bbe32192df92f61862954c54320b54a661fc8587093549861be8381041a566c9c3815a9b4b16546d2858ea46b4a3c930520d8d261864860920ca4570ad41d1520d86360dbc14651fd81be08c28ebd6050055472e26a961aa32312247984359876e1a741ac9347215d461e26a84cd244936de1058db6a30755f4a704e998a2a570a1acc27b06b134768c18e991a39460e8c1829b05323c2a8c1cef7053a3ce28a7c1f91d05452e2a093a8a23f376414e83e8a22b1434873c6af02a2158a84dc69b20fd3ff65a88b2304ba2ad27fbc61f1f513fbe281935a9f4b52dc1d14e8789aa3afa6c6cfa51d0e363266fc72d19bd3fb607d80ff0b213f9632a869f21053ee603a83192c393e960eb8d8c9f331a24a394e9380da01ac7494f6b847e0dd496f4f3589823cd27b2c0c300ad3d6e0fb80d30df53d5618c82ca9e973c447c682971e8d1e8680f87a129861aea6f9cf5b1fc217a47fe4deb8cd6475c3364d999afe37ac0e78df29b1b36640e68d8c9d0f074c7434ee996362b6c1308ac49dbf095412c8bfa9dab58c433c4b3f9daa2e9412a8b3e9dab097412c8b209bb300c46ec4ec38062015275fc31f0cd53a9e6a181691cc11cbe14d872e9d43008c2094e8d805a01f273cc0f7028139be9ed81249cd3417413542bd8cc60af43214e4fa6560b0a726c4cd0b164eba721c2090732482a711ce270892388a710c4cd275d381e2bd81c29bbf17cc3494dd9853a014a6e7c3e3097a10aa6d6c02d00a9353e2618f509a5b082c0e04cf5841e057a13bc27719ea33a240ccded10311cee1ba836907c108de11b82cf0e7534a66b98d6d0e7235c267cc02708252dce0148027287911ae071846a92f7091c18a828c92cf3b2c05490ea92c308040f4495b8202573a4acc4cb07e611124a7c00d002643e24a6c4630c49251e2ca859112730fb496549118976169a47bc4890b2923ce07c815c91db0c7414948eb8b22165426683ed23ca5522474d19104d9239e2e284390c291b5627d86d50a49238634685910b2a0fec96548c5a6721afa460c4cd092522f6348868b0ac122b632a935e914f193c5b392fa914319cc9bb85d091231ab42e1861090e3089c42dc3c707c1215e3e3880890a312442c748458a32158a41dd2a1222a4a92418c38704560f82417c5b30f7e1f24b1485d2905750ac318481780865524080802a901f17a47dd480d85f63a323cdc7bb0f1e175c1a485268da31a8c36890a68ecb0afc15880168deb078c0e146d780721bd232fc5ff23e906a601780f1039a032c0d495f100a9179e75084452ada00a41b582908a77038c0208211230d14e603a8315017d141e25e83e308510d76226920c849f0b1c161824f0c8109f67be922b0fd109e631e915484ef05ac0b48dde84e716f4321423b89ca55e209ecf4306a63eba08bc0cd00ad005600e8047008a010c08b823b203a1fb480f82772262338c1d9864b002a229c1c2868f0c32504c467401584ee02dc05985a3002a045c11d8279203a1fb480f813d04e509e680e88b30fde1e3c2b7907b1179) (q (ReplayFast.packedGroup 6 0x96c0a1813f0a66002400896df1b0a58946bc84b90fba5abc2f196788e630c148b78055088e11246bc8d831afe1cc42ff853f08815bb60fe803b060a00040038003006204fc6b6870f0e124cb43bc85e30fba35e43058d852dbf12ec185910e822f0a6c08b4de1867e04146f0512b862644aaa16d42d08515a5e6bb83d11ae9535e86c8e3a832b06546bc8d7f1de236022f3c4bb096e36146bd83f31aa6360a182c0cf01a6179a0cad6f329ae35f425c81951ade07c46bf83051ad6034c6c08211041635dc6b492dd060e0d4c035874b02c605a466e8465014e0192a6bcd830176029ca6b8d7ea3d702ec05384f4a2974cac165474781a203342f3d6971ad511660668dd8832b0654b7b8cdc832b065405c85e702c611646bf8d851aea0da414996df0c12452a2f3d1eb032a08046b580cb040e35a41068d770bce029c05c80530db61b8c89187052dda0a344bd8233047e35c46b68747055235cc1668330addb5a4c0ca51eb832a02e405980ad006235b411f828f051a1ab41b981532d550656b7b81948fff5a3c6bb41959ace1ffc0ca8d7e9d8735c46b68d7305da0b3c55a419599ba179c0658169032a3614b78823f048e35b46b8803100a61b6c371825b0e0a3b0c8f58d769d8707c41048ec325ba05020caccdd2dde0654018932fadda35b20cac1690bce065406581f12df2014c004932eadf3116401c85e703e2032c0ca916d21ee35a418582091aed50761c3819a8bcf029cb7c8d67283a179cb7ed34d21d550760538163283a5bee8758cdca83b5be46b380b908b236146ba941d06d23b2ab7cd6f719ba179c0b487feadef360c053903eadeb13046c245e78bce5bce6b3820f1b01179e6c08211040a179c6b556f181725b0eb61828ea3d71d1c8f5541d9ada0a748f5cd8323d635ca22ccd7f0ffe360c0b180b902d2359c6ba84591ade0da414996df051a17f42a090c088b302ec0b196f11b0605a46b396f31af2032c0f88039041a35dc18582071ad201ac887872d0ee61164a0e853308c615daa0ecf91085e0144a0e56f38a9648c222cc5e30bd211646bc56f19afe5bbe26084bb097e35e46c08d7d1af6115495447ff9ad60c161028d80832b0d344bd8d71060a01b405c828d047e35b414980a71aea1ffc87581951afd1ffe66e87ff1b0613042ff8d788bcf337405c85e7069a3b2c6ba8d6d053a0f6c6b945e79b0633740658d77017602e4b768d6d053a35cc6ba91eb1b0a5bbc6bc85ff051e179cb308d80a3d7029c2fc91eb26620bcab77c1f1061613046c0820b1ad24b74035874aaddb360cb75c23f25a15ab64bd806d1ae15a161a6828c8d8b033c36b4139848e35c4036823f1ada359cb75831b1b02084429982330bc601247618d8509821b14b428d7b027235f497680e91ad635cc14e87fead0b0a24123824906360844aa0858b1aad1b166b68d671afe36041198021003602fc26384cd1afa35ec09c8cdd2d0a43aa09cc3e3007e00c48b986c50ee204e43634ec3ad86091c6b8823f1ada14cc010801b1b02135482a82111d863dfcb5680eaadd7091c6b8823f1ada008400d83051b0a5b9c82a8d80add3134c22256e7860a361417c8d732d863b0ab72c20d02c15b8e4bd8d70adc35a5407090eb00c24744070838721d55b7e146802502b95b760729192adb701141b9869322de041480a851eadb30f8c2154d4d888e3532b66c0bd01725b32b6bcd810a8635fa9f8c1fd00760d4c9f8910f22361cb40078284a7e3002400593f0adab0c6cb438d6eada30bdc18783111ade35dc11c83530e170a1438593a6ad9f12ac24a56cd8b463602accc1032b313b0e0708cdd01ca35ac0748d7d018202a4b668d6f1d865b3c1474ec38182038466e80e51ad65b346b780a91d8635e4b68828e9d8703946b580e119ba05a40fa806d007203a46be80c108923b0c6c086db0dbe1df4b5783051aee5b4e3b68d84ada303040708cdd01ca35acb668d6f0492092c01480ab088a14fc6bf56cf896e12e46bd8d791b0259844ac56cd82d207d414c8f1b2d9759a46ba56c982c605a40ac8d66ad8f0be4167911ead8b5a3c80996c38bf2360ab60c4571b05471e108863d238d5afeb4e8d72ad7b35d487a8d6cad773bc46bf56b989863532b5bc00f05015ad602080e1017d5ace1c581cb03815ac60fb82fd0ef95abe0368303221d5ab626485a2a2c305ec8b056aba2de00aab54c4d50cd55a9e107815aad4b5a148e956a38ce235cab50c2cf1ae15a7e06f92ed19ba5a6414e80312d355a761e68d748a7714ec6c0569b819e015ab4cc4492d2f3374b4ad0491afd5a4e1b48d74ad233b2c6b65299899a4a62b47c3651ae95a366bc845300c150ce0369432ad1707c40fa8d811ace131c2a385a2ad130a6c6c18cdd2d0e11b62368d7cad0f360cb418cdd1aea4b9c6bf5685832a35d2b41c0d506120a6c2248f349a9f12ac6a7453b897a12e46bd8d7d00ee14eab40c1052b3d59fe1e78d74acfb1db46bb81fb1a1a35a2b3dd1a51ae959e69988d70acef0a746b65675841a59ceb37815f2ce3151c6bf566facd635d2b36c31f2c9e56d28d2d66d1ad646940808d6903f60f3c6bb566d83e635a4ae5966b830235fab34c3cd1aed599e1ec8d6aaccb484c6c156638a9635fa9a6c17d1ae94b9e0ca846ea2c74e9c8b192e69bcf17d49a64d5388a2354a6c6c08503dd) (ReplayFast.packedGroup 6 0x6541a6834f1ae61d1c146897b0de61bec05e8d710e2a1de41c881ab0af6190c24d8d7b07c610bc8db8d808e7f0c4418b8d731ae21d1c14d94328e375afc6bb46f1809e359c00c801f032a478c0748d7722fe0d4c6b7446d8e7e11b22edc5ff1b0511b601396e12dae10f21d2c65f1b050d561aa805686bb0a6c08b8355800a09fa1a7c30f004a5a12156d11b05530d3414842698e361d9c1a991aa809f009c0278d8506ba09a46bc86cb1b0109a66ba966b069e013c6c2831d1ade0ab418c8d7101520c4c6b9846d21a20d340ca815f069e013c6c2831d1ade0c646b8823901520c4c6b9846d1b0604046b4831f1aee0e4408183a506aa041407680251d861bc40d5871b0e820aa41668d8104d215642ed46f1869e013c6c2831d1ade0c4c6b98309007a1d1c1aa81011ad201ac2bd86f10de612f425c8d7b206635f2378c34f009e3614189831f0206040418c83a51ad235dc6b88391015235cc18e8d6f08da3b0c11c8d83004a444ca2182a888db0a6cb7e8cdc855b0d3c0278d85063a35bc01e81011ad20c7c6bb83191ae20e4411c83131ae61d1c1aa80bd00d60c2407680270e561cb48898715221e0ab40d584bd0c5211b21aec04f1b0a04140818f90809f0d541a781011ad201ac082810306120d746b9830f0de2013cb328cdd1aea360c3ff85f11af11ffe6b7803d09821bcc0bcc0cb2ccd013e378872b069e0d746b9830f1ade00f40808d69062235dc1868d71072208e408183a506aa01ac18490730de61ffc6bc85e9047a59946ba8cdd0196013c6b5817913c11ffe1a7835d1ae60c3c6b7803d06aa04046b4806b06121bc483986f3060a35f405e80272d8210fa378c1011ad20d3c1ae8d73062235dc1868d7107220c3c6b7823906aa02f418480ed004e444c38a82ad035618a4316846d8af6126c6bd435d86ba35bc0128103020a360c6ba83690522116e2fe8dde86bb0d3c054835d05365a24b468cdc86bb0d746c04445ad0e116a1aec445097613046be835d1af111163a3844519ba19c422dc46d1b0511161aa81011ad201ac184834f017a009c0ca84451af217a4871834d2ce511162ab8445087a178c22386f086ab0d3c05e80a9020235a408281030612009c00c801f012a07cc0fd8d811ad635dc82a96951f0e0c6c6c28cdd1ae635bc14d845b1af23cd4b41844709ea35f21a7c1050206009c1aa834f1af2360422dc557088a17c46c1434fa39a361422d801f003206541aa80bf01820d3c6bb87ff1ade04046b483090bd213048fb8d6b03e6200c6c051f781825a5497696991e6a3372401c06b21c60d34b3a445b86aa0d3c6bb87ff1ade041408180271b0647dc6bc880308b646928fbc34f1aee1ffc6b791cd23ee36128e6c3551b0604140818de70cd9469666e829b2d7d1cfe2688d8086ab1cfc18283548e7f0d3c6bb873f1aea0d9c8d2473f896a0d3c6bb87ff1ade00f40808d6900d60c2437c910f21b21dccb798d850e7e132c2618d791afa17a48e68013047a47deb4496bea39b12d4055842b0fba111c66e934d00c91cfe0808d6900d60c2425a87ff1ade00f4b798d85221e1dcc055834f1aee35ec6c084d1098e35e46be85e907c645cc2158cdd088e59d40a48064869f0d3cb79834f020a040c39f8f919bce360a39fc66d069d1b2e2ab96e887cf006400f819501820c1405f84c91af90d3e00c801f032a0d3c1f2c0c1060a02fc1aacd7d098e36021a7cd85020235a40fd87ff1ade00f403583090e7e41cc37c910f21b21dcc8e685330296598c6bc85e91f2210bc223801307ce0f9487c828506aa0d3c03186cb19ba1fb402886b3141d47366c09073004e47dc6bc8d75239a59ac67a51cd8ffe35bc2f4803d020235a4035830903f61be486c83b3020a040c012834d06da38ec14290e30d2635c411a9689278a35b46b985bd26d24c2a839c1030202130425f8d811af235ec83989588e7f36140ca85e3239a1aac356815f0e7e3604836d187032a168a39fc1011ad207ec1d987ff1ade00f40818309004a5a4c6b8823907221cfc15482ad1aea0b34316817d1af6337483694330532571c6b651cd9b0a04046b481fb07661ffc6b7803d00d60414081830901da009c01286930b865a4c6b8823907221cfc156862d1af641b405090f3035615ec82c8d80a0db040c08080270032007c0ca84b50976130424a8d811afa35e4274907323991cfe035830901da1cfc88990f30de606ac26084bf0af635e48368d7aad270e7c16547ffad261ffa306c6050c1a1a4ab7fc6ab0d265be62f98d82abdf009414747ff804a0a32184c30905ee009414683092bde361418587fead870cfc0808375073d57be18482f7004a5b0a8e3c6032bdd0c2617b8d6f06123614b7c866b1ade0c046b883071aee5bfc1cc8027003e0064a9e96f90612361401281950c7636042d28519275a156408545a5a38e14742d256ff9ade0bec6b98195003e0bdcb7c83071aee006405f83011ae200941979086adf335bc18496f79b0a5bce26a8d80ade30f346b956ef879e35aab70c4511b055b2e07484f4acf30d4cb6554e9867a53a4a7f47e78976130425f8d7d1af235ec03b87e6801307f436f803b060a5abc6b886db0ede04bc00480110efa0c1c17e8d6f1ae659e466e93310bc6182c3ee8d78acf35b844bd562583fa00ec18281692dda1cc436d86df0ede))) (q (ReplayFast.packedGroup 6 0x1de498c92e0828b02f400982ad1ade36042368d79009e359c0768095060a1d1c6be8d730de20c4c18681451b0a35c438685e929ad09d600982ad1ade013c6b3830901da0c7c18c8d771ae207f41a991848097004c1568d6f1b0205e46b4804f1ace0c24076858b1af601bc02582751b0a0c7c6bb81fd22f509d602581791ad236042c58d7b0af6004c1568d6f08da35e40278d67061217a49f8931f1aee18b418b8d70809702f40098d81009e359c0768095060a1d1c6be8d730de20c4c18681451b0a35c4383877f0e7d004e1568d6f1b0211b46bc81950a66004c1828747088a35f46b980bd0de20c4c186859d1b0a35c42f48e3b284e1cfa009c46d1af2013c6b38533055a35bc6c08019003e004c0fa81fd1ad635dcb4a870319ba3614025922d1afa5a0c1e98d72809702f47bf4013855a35bc2368d79002635dc0258311062e0c7c6b98d711b0a01b411c85e92d124f2a025c53308fe0ab46b78d75002635dc2368d791afe360402582752de20a6c2d24275855a35bc0bc8d69009e359c01d8309004a50cc87c8d71046a0e649608d6d26160b343a28d728097178c2f496d2802711b46bc804f1ace35fc29982ad1ade00ec18480ed06a60a0c3958d8504d2443c379874b0dbe1cb40b18013084610946c1804b06aa1d02025c163055a35bc0278d67007603b413a86c70096474c66e4013809e359c18480ed0e96058c01d910f0e5a1dcc1568d6f08da35e487182850026360c21580510e8311bc66e472b85060ab46b78d8102f235a42368d79009e359c01d830901da00642f4847f221e1d2c87187730e5a058cb4482851ae6004c8cc842b1afa11248388cdc88ff36040bc8d690032007c0ca806f1af613342c59541017d0a0e6c081791ad2065405e828300de11fc6bd42838e5635cc05482ad1ade013c6b3803b061203b4887874b0e5a058c1418d85063235c4868829b2df50a0e2368d79061217a4b4482828e570ab46b7846d1af2013c6b3803b06120c4c1868d851ae217a403690d51c750ab6156872b02f235a408481072dfe5b32156cd810e560c546b8831d1b0a01b4184830f1ae61d1c0278d6700760c6c6bb81fd0df61da439f80bd01da00940ca91b705591cfe0bc8d6908da35e42bd858b0ffa35ea395c1791ad204240138019003e0094146828f2df2567a381c4d51efd14ee266904e88ff162c2ce44458032007c0ca80c1060a02fc2638d7c87cf0f4c6bb426982f235a4013802500da01bc6b882691af50f960b191d31afd0aa62f49689047909a6267863d059606fc24d423da46e253c21741799b020aa46bb801f07ce35cc1348019032a11fc05f823d1b0a05e46b7804f034611b46bc8d67004e0f9425e84b90a7635ec9768cdd1ad61f841a6827908890f961548d77003e0f9c6b98269003206543a3847f017e013c6b381f900d6068c01d830901da009c379871507ca0d341e5838b2a7a06ac085857b10050f9603581791ade013c6b381f907ce35cc3a383e50bc60c246ba90e3053635fc2d2ccdd25ce360a154c3e71ae605e46b7804f1ace0d4c15443e7847a36140bc8d6f009e359c0fc806b08da35e418480ed0032007c0ca831307ce11fc05f96b501ca03a466e8d6b1afa05a425c8d751bbe1d2a23fc23d2ded0f9611e8d852de6013c6b381950346580411e8d8504d20f941a681791ade0d4c6bb8d81003e006405f8027004a4eccb3683cb2a7a4eb42d283a2888b0f2ca9e8d5687cb35cc13481791ade11b46bc804f1ace006400f8195055235dc1f284b5097214ec05f92ed19ba1f846b543e59ae61d1c11e8d85009e359c0fc806b061203b40ca911b0a66360426a85a2855309a43a3823d1b0a05e46b7804f1ace07e4035846d1af200ec1848019003e00940ca82a90de61fec3a087ff0efe14cc6b8838b1b025bcc16580bf0c5218f46bd83e308fe15ecaa042a988da35e40278d670032007c0ca84b5097202fc6be80e325da3374a248d6a84d308f46c281791ade013c6b381f901da065418f83191aee35c41c88269035615ec8948d80847b05e46b7804f1ace07e42368d79061217a4260823d055235cc3a3844507ca33741a9873f1aed0aa611e80bd08da35e40bc8d6f0bd2013c6b381f901da065418683111ae235dcb68839106a614cc3f98d810e561c5438181aa847b0aa42368d79098205e46b785e9009e359c0fc806b00760c2437c86fb21b21de41f28ec31ae65a24222823d19ba004c002842f026e43da761c04f1ace05e46b7967907c9377e1a9966887cb11b46bc84c1009e359c0fc830900d600ec37d87790df243640bc8d6f0bd203b43a590e3050a5a240098d730856111c028904119b90aa600c801f032a0f920bcc02502f20aa43a387251ae50aa60d181791bbe00947618315063635c46bb82a90e813b0e0bc95ee9bbf11b46bc804f0032007c0128195096a13046c28d81063a0a5405f833f02161474401c5192a8105e6012817906360d3eb47828c82f3013c0d19601004a360c1a787471ae644fc909833f06fe05e466e434f809e359c2f18d771b0617e46c285f3069e11b46bc84c103f20c2403580ed223614cc6c087411ae21ffc1c5906d23911ffe0278d6700d607e4184803b24411d060278d6700d607e4184803b0df21d9c8d5434f88da35e46c284c1009e359c0fc806b00760c240768027004a) (q (ReplayFast.packedGroup 6 0x1df4887871d0e1204dc154c09d1ace07f402b80c104ea337401c8013032a35f497680e91ad635cc88292231ad25acc88e4137813a359c0fe827519ba00e402b80c10efa1b6c05580a50146004c26c81371ae603ac6ba836106d606ac6b68285ad3e0e946bc41ab847e5aaa09bc05704ea337407281aa80170d3404e8d671aee07f402b80c1015609d466e803900163c6c8fd829b1ada360c6b980e91afa045e08b877d221e1d2c36d872d0006003c02a82850892178c8fa8d78822f01b46da8d7080170d3404e8d671aee07f402b80c1015609d466e8d7f02d235ac97680e51ae60a6c15492311af2112409b80010016437c08b42a984ea337402b809d1ace05a46b582711aee030400981950a661abc3fd83851ad20cec11681c0813b0274b388d80813b004c0ca809c84d30fac21e425f83ea35aa02bcd7f1b02015c7788d7880af0c1402b409dacde056a02bc0571ade09a46be834f04ea337404e829b05f60aa43a3825f1afe111cb458d6b234e36021f2c17b02b50d3e2f48098860b12f46bd8d8104d235f42638d4d04d235f404e80571ade0bec13a8cdd05361d1c79a8098855309a46be82a9013302646c242a9813a015c6b782691afa0bec3a3819509820aa429995d71b0109a620d809d00ae35bc17d827519ba0a6c3a381952d0609a422484b91b0a097c2f183051ae201d418c80bf0086359c1a78811026f00e43be910f0dae46fc36d872d000a016409b827e869f07f41a7430580ae35bc13a8cdd013a0a6c17d84b90e8e112412f85e32d063614182834f9aee1db46c0430580ae35bc11c806d097209d466e8449013a0bec14d87470072004c0ca83050efa443c8df86db0e5a14cc02c827f02c60d4c0ad8d66860b12e413a8cdd0892027402b8d6f05f60a6c3a38013032a07f46b3830504fe1ccc87686db022e0164003816302b614cc904430583fa359c1a6967a80af02743a3827519ba0c1417b83151ae20d3c6be83e51af2112402b932e87cb0c1405e83a486ab00ac200826a861302741848d82869f0d3c22f8d8280af00c414e82cf07d2015a1a7cd83060a0c5418e834f1af6353c1f684ab04e6104a1a7c305062a35c418e8d850c5a02743a3832306125bac694430984ea337414e96eb1ad90c16022809d0e8e09d466e8039032a0c146be91031af601bc1a78d79061212f41f1829d1b0602646b68d751b0a4c8c87a8ecb06d20d841b582ff0bc617cc6bb8d670d2607f48878773085610bc2238533281635fa1a7c3051afa01140ca84c5017e008c6c185ff08ae480a184c3051afa01140ca84731b02131c29c80bf1ae202646c2862d0132191443f43059b06027418285f90ce23612182c09d06460654b5196f7271906ae0d58d6a855b1124b4d4283a1820a3a13ad6a51afd09a66bc8d6f2d0e5bda11ec4d1074908d675880e51ad603a46be81ab9aea0d341b4836506d60d846b396251aed05e6b638d70828b06040ad81590a821534ac64099828a038c66e80991ae6360c2648d7502f206ac6b7829b05f635ac3a38013032a08f42f185ef0bea35fc23486270bbe35b411a828121da1b6c6ec816302d25b246b383632a66056a11ec145099202a433641ab815217e43364145828a360a0bcc0e7028b132422f84f482870fac6a94133861e0d3a027c0e92255012e6b58cdd009e012c04ecd7301330f6c6ba404f809e065404c83132311013e0098021004601dc6bd8d83097a35e42fb84572779012e0258195008a011c6b78d790fc2512425e834d1aee35ec68683cb25ba35a41c5804e813335ac66e8d73026635bc0a28d7701320d346b58cdd0096027425a81950b4616840bc85330d5e15ec28a92dd1ad2050c86087070e1a1c543b381ab23560e2c6b882cb0c764e141b08d748133337402581690132027c7658d831ada17e488f90132d4105e625a819502f2168a0a2cd6b19ba04cc6b784b5032a012c2d1814502f334346bd84bd1af2182cb30828e828b065402592dd1ad2013c1c5968f079504cea249696809f027425a85a31cae14cc2bd86170fc9012e18e831f1ade51246bb401388da35e40bc8d69002612f46c08d0d1af5004e0bc8d69009e359c18480ed0032007c0ca8d810026012c0a28d8504d2135405f81331afa4bb48cc80e31ad635cc66e816909b504ce099823d1ad504ce13a804b028a36141348d81088a004c1568d6f08da35e40278d6700760c2400c801f2d2a472cb4c8cdd1ae646fc14187770ef24364372835d02660162141c46d1af20ab46b79699003e00640a28d851b02472c6b982752d2a337440685e3009e359c184803b0026012c2228269237e141cb3e8d7a84eb05146c282ad1ade360400c801f047a35acb4a91cb19ba0a6c6b9423d809605146c282691b021114009846d1af2013c6b3830901da07d490f90ff07ca33720a2cd810096111400981791ad211b46bc804f1ace0c240768019003e06540a28d73233235f411e8d6b03ea487c66e96b501c213348758d7b02c601bc87f423d809636040a28d730026013c6b382ad1ade1114184846d1af217a49f883e6828b11b46bc82ad1ade17a46c0804b088a004c0278d670612006400f9689047a07d46b59695245a3374b418d7c8097004c1568d6f08da35e40278d670612012c0a282751b0a17a49f88d7706220c5c6b98d712d125b548858d7d0e66) (ReplayFast.packedGroup 6 0x3ec1bd8425050b071c19d837f0d5a0a12212c3a50837077c1f081e301f60dec18795f3084a0cc4053841a884b0114b2c828924d50e961d2842508af115c83883e088af07fc8fe4425874a0decaf98425235207ba1d2d5f306f60e9420d824786f60114af980bb03fe115c23681c7256e091c935446da76207ba22bc027067e56442498577081215ca222d2b706fe0c5412386ad051d110e105910c874b0e9418486af250a158419d833f085f082c86243a5a0660e940d18473069a10bc81d93af1c4211c46ea84b513da209c4f5958b1c524c9c1688fff1ab639fc0fb830b019e5972217d033095e0c2429883a508e610bc221837f0d5a25642388dd513da27d492189e888870cec19f83df03de071a217d5f306f60f84212c1ff08370fa4356837f07cf0cecaef43a586f657cc1d2837f0d5a0f9c0ff83e9a6624adc8628025004e0a3caa980bd0c86126a1f3d5f306f60f841879331051e4adc0128029218a02ec004957909350e9603b837b008a0fb4abe435d938e0e9c4eb43098d121a441bf4305aaa6190a154ce851ac6059c7184285a6624adc0e381c5004a02e414742818b62228213fcea71da509d62b5927c84bf140c5c442498922190211ed253128d08d62318570832b579c4554179858222aa09cd39105de192c4334137823a4ad2099c45d0a61045e355868911ee49cc0d88116813b49b404e8cae822f461c2d1409d9b6e39ca04dc2110b45026615c864680af00ac2e582c1009b1224323404b8d1e1a1c1be4013803a56f2007c0fb0de9002e0058f7505ae3c2a005c2dd05a63bf2004c6650cda133c323400589064892001c4af01210006002834d001635bc04e8d670002015c00190c91ada5b9cb71400384ea000c000800900ad001613a80030002015c00280099ae603ac17f8098800b002c6b78001013a359c02b80091aee00146b896e71ada08fc0994005801235dc0058d6f000a02746b3827519ba000c6b5816900ae03040098247001e35a48b680311ada0b94133400980ae03a46be800b1ade001404e8d6704ea33740018d6b02d2000404f809b01820c2cb768d8500a61b6c004941a801f4c546c692c0801735d400083071aee0becb78400580020c246b782fb060e1c6a001c00100ae03946b982fd1aee0be46b882ff1b0a0becb628d6e8003015c000800f1af2001400185e725d900160268d7304ea337414d80051add000e0008275009a015c075800b1af635ac0078d79013a359c66e804b1ade000c36d825b21da113482d92710a66178cb5b87e4801702746b38275097e002a001cd6b009635bc04e8d6704ea33740b4804d00ae03ac6b98001001e35e40608053089a000c2cf8d870bc614cc39790630fc9012e025805701525a4404e8d6704ea33740b4804d1ae6015c0608179009600040078d790bb6404a002c04d1ae6000413a8cdd000a59da026c001001e35e402b80ab015206543f38d851b0617dc81e404b8002003c6bc834d009635bc2f3809d1ace015c13a8cdd1afa4bb40748d6b0fc235ca025c00f1af208f46c0400f813a359c02b8275097213046be92ed001736140258d80800b08fc02b80a9051e360c9dc85f92dea35e2000c00b000235bc002968f013a359c02b80c1015209d466e828d0526432c6b6829d1ae6360c07480e50bfe35f46b58d790272487a002c00b013a359c13a8cdd000a02746b3811704be015c08b809d1ace07e46b4800b000235bc007804d1ae6030413a8cdd002604dc6b896c72d7904de1169314822f002c0008d6f001e02746b38057018209d466e803921ee000c018874b1ada0d341d2400f80ae004c036806b1ae235a4123931525820f5c6c64001801609d466e809d1ace0004002cd7502d25bba000c00f001602746b38057018209d466e81171ae6000437086e32cfe1c8c3828d6b065607d41d8911c8003003c02b80c104ea337402981370002001209bc057013a359c0fa8d6b25da3604060827519ba0164b4c96bb1af1001608b8d73001e02746b38057018202ac13a8cdd00721df488790f7286e1b6c39680050a66016414084470846178c2218d78822f5a74005404d813a359c02b80e51ad607d40748d7d018202ac13a8cdd00721df487b86db0006016487f84491afe14cc9188d78801f002c13a91a4801702746b38057018202ac13a8cdd007235dc0fe800f1ae603a40728d7d1ad605a40058d6f06a647ec6c181171ad9002e0078d73001635dc13a8cdd219235b40188057046a02746b380e51ad605a40748d7d03fa030401c913f12f6360c1248d710bfa5abc36f8730801f002c13a8cdd001e0a7414d83051ada08fc6b7400f80ae030413a8cdd007202746b38d7703fa04dc887872d0e121df438e86db01560a146b783531e36438c1ae827f0552178c026800f055a4e646bc853323690a16005827519ba0a140188d6d074b08fc02b834f81520a32142c00b013a359c6bb81fd04ea337401c8057018204dc3be86db0152004c0ca90f72d9235ac76582851ad904de02b80a5002601b40378d711af604dc6b6824124d509fe1a9827e860b015c054827519ba0a6c1468d6e826f002c04e8d671aee09d466e829d026e35bc1a9886a826f5ab4005cd77001635bc09b801300da35c4123806f1af64e8402b428580ae02ac1424137869a02746b381fd00ae030413a8cdd0072)))) (q (q (ReplayFast.packedGroup 6 0x133c2494eab851e4cc418782ec9d4f05540854e8dab664f9a744d3db21593a163319224946702bcabe8a329cff177c8c54e79a0f204aa519c6af21de28ca739c0c3269d399e25f911a9327399c4c989c29ccf043c0888bb09cbf397c9fa8111021e2f9272fca05134204544e84e318caa13026facdf502ca38fa710c33f115537fe17693311a39264e6ff8a690226264a6ffc115021e27626efc14b27cd376600e93f69b97404c14a831d04e5371634585629b7700749f94db58d161a448a54da982065b926c3c68f0d161a4499591c91eaa18426c2c3b722612ece1db90a694d729ac5d983ab149529ae1d783a714d5360e1d38bf49b03047c0154d7f8292460a2f6c69f0bd917be35585ee88db0cfc23641a983e606a26bec6a10d7534b62428d2c9af70094ad54d79897a5022212c6ab084935de17490a887cb08041f242bd8b8e0af26bac0c31b5935ce0168f649ae315ac88a4279899e09e229cc0450a7121c61c388708393081c0e44d6f8a2a57b26b6d0b328b935ae19f959a9acf03449114d358b7e546a684c33d29fd300682d8d8709652ff6320864709a634d25fcc50d213a50822dbc0d90b6d110e2c5844297e712bc9df8969213a36f25f5c1f91cf12f8e148828f069a0bdc3a54bd985d6552a5e5c22707c12a461698e8c94a70fb4257841291b31a2474448d782421b62149c31b052513de27b90b8885b30042168beb11ae359c5e548d7980210b45f588d58d421d6a216ca9118022fe42168a5311ae42bc3f7878f0f461fdc3da8bd917e6145490d84850b22235446c916897b31a5c2d4875b042a2f2c66e8d0895db187c4e7c40b0c49235e6b58bd891a711cc3e7442d97c62bb432a8bfd0cb2196c29988d311ae300434b84f70eb6273c2d385a9179620047ad856d086e1de42168fe89ad74be46004be397f23002576cce31801273e4e7821b0b5a13942718bcb17b210245f18c010d2e1acc3f7878f15d9358ea4c858e97f31a5c5fc8d63179630046b3d01d0fee1ed42d384e317b21024a0f8be29a53143c5cc4bf997d634a45fc8c011ace517c5fe861b28a1359e6008d6728be2ff26b3cc010d5635ac2dd93d91ace183a6b5c43728a135a619d86929acf0c74b544d4d85165aa2694cbeb1a0e2ff46948be31a9a2f2c6b1c75b180135362048bd909c6420c3258d4d0fde42bc6004d4d886e1aac28685690ac6083c46a88d90f76353484e853107fe04848ce85d729a21b64abe82532656354e14482509a9b10dc355850d0ad2158c10788d511b243846a685a128a602f4a5493a929161a3c9cf8c009a9b250407c83ff2a2134a65c08c009a1310245f14d07a82616c49c488049a0b19549fc941299bf514c1cf4cdd89fa42642bf810d2b0d2eee21e86271ba92d9e35e90810ced2d5e21b86ab0a1a1572599c5b126b52bb6088852895232ccc1d483b11776005c5294a018fca404c1ce49ed8d220cec19e81c12bf527ae327865519b527a676c8e6702d23522063c29705ba031c66f494f8d56158a32ed12102b117b62da865d0bd9251e0fb880091db57b424795a48a830c9c2a048e782060d12450c64f16ce4e0243fc6470c8221ae18c866c904f477c33948118caa0a02406c52f0e05200eae3812a8fff16eca7247fd8ac603e47af47fb858209423f9c37f07020c6c14147e79d72391c0b48d1e8fcb0c6c14a47e1877e0cec93d47db874e2d5a19cc3390fc51f663ec87bd26b51d563aa834a8eef138c5ac4769a2be09ba3afcf9d1e2a0a5c7ac427d9bfe3ad46d48e451e323c7c24f827c8e8f06043a0c54712b51cfe232841887270c7c10881eb07260f2c0db8e56872713541c9809a8e631f6c360472b874e2bb21c9c1eb03de03ec1df95c90e621cac03986af07261db490a938506de239caed43938d5e08440f581ef01f60efcae4858b1b8a1cc439581a300e60ecc26a864b0eda3a1c90a85f71bce0ccc1b8833d0ac614bc09485ef03161cfc15292c122724c4407585df09b2338c3a0839318ca30fc11d8c528e834d2c3af473f809a476c20c473388d213b2398c21103d60ecc89481b70c964084a0788da8e5f12e490f472ba67a41520d4c16b03511c7619f833d11551c6e84881248e0b17e44764703a902105237ac0c9005a48bc8b946f180f20b4c6d943f587ea10f2371ca910dc6044408a89cc8dc728040878be08dc3193cac046c785ca455a30bc0ff28ed182e15c961b1e0a5252218c4310d5e1434229957d2c6242dc860802a8bff03ec0e145f381b2023a2f7c56d2319179e32382f3099e4ec22edc4e11d21171601482c305920c6468145a58b9601322cec59d0b4a342414c8eb68b4b0a7414b8d068b3b3ab4682829b1d55150632a8dcb1d65136e15c82f28983138c339449b8f761d3c9c185d288ff3db479582991ac911b6a5492b7077e040499883848793053419d83c888af170c97744458a2e10e42b144258b8a10e430743919f663dec1c88e9e87d313849a543e78cfa14921d2c43727b10c2669b902c859f009c092428589c62dd2123c077099a4c32005c00b1b8636a41678dba835b0e9414282472c3241c40d6837b07c207fc1f38445218906b619f837f0d5a0a141d282472c320decaf98457035a0fa2123c28500ee0dec02283092be60fb4123959f07d1106e72f8e1502ce3502142c41b01f60a141bd43a5874a) (q (ReplayFast.packedGroup 6 0x14bc0944ee5808601040cb8ceb10493b6602280411a613a9632686729c7b01140208e3c9a4f0a746934e93845a4ca2744c691063639d616083a2947328e4a5c8b2e9ce3143c80d4e6ba432040496182072a39393e349839b1c9d394e347868b0d221854ab296489c7f190432383191c9d38d618b8db49c4313942718c349ba754ac9d64dd1a7b614b48564da18b8208fc2f04d95893e1f4a301c07325250d3e1d38b4a812f50a420a4083808208fc0418061069e028c05480ab2646025c30283eb2afa12dc21e4097808208fc041834f00c2028c0549323012e180c820826b1b421ab476c8dd11b2a48126e8c041047e020c1a78061014602a499180970c064104071826b0d5a099c9ca84052afa0d5425994790c7a0bc26d0c4072b3936561b0836f07c1025e0418061047e02a4991834f25a2025a006d657001a50b26c5c06b2211161e2c384cd2b852f8e357856327ce1a4425b49678192034c6d0474b9ba638949148ee4896f3dcc8eb436b99b23e5466643558d260c6e28e851b0055020e2338082813f10341354097847e37bc1354083a06a025c0418e7b206a44fc7e24083847e09ac25b831d1d9608fcaa986030bc618241aa836b088e114c0418097063612e4020840108161d2c03a8e21115653d4871809f2db6379473a8e5b1c6a5b6406a87710dd21fa46c582e92bf91fa601981d325d11d2e2068401047e12dcaa985e306aa0dac22384530106025c18d84b90e9601cc03887e91bca39d472d8e531c6a362cb6c80d500660b4c0e994590ee11fa605190eb003e0c74765823f2aa6178c8968f6b227e05441b991c70a3e15ec7bd89671d9a3e7c7c980d306061fa24b3c0d505f23efc3f4c07100ce01cc25c803f2db21dc43b9877f221e35e424f8dcd03f636523a5c401096e0c74765823f2aa6180c1aa836b08a6025c18d80411c4222acb4088ab0802554c30185e3063a12e401f84471cea396c72994f521c6027c03796d901aa0be471a8773221e07c4aa2914e896f025c232823f008212dc8b4828f015e02a4875826b1156052474044b786d6111c2298097063612dc387c4651f9512de74b85e3047e0a3417b90cb097200fc825913f1c7e39d4735806f2c7a5b621b5c23f06d61c3c4bd828d017a09ac1f684b68e1f0fb411f916926620a3c05e826b096f102c139849486d70fb4020823f24d601dc18e8ecb2afa437c205918e86ab119404b83551dd644b47404355a192020c9969169042a432411f907104d61004363830f00820e1c8e8814924d6417c8f0431b9ce244fc7dd409788ca025c775904b1f9506ae0fe964c813f100403988ab0212567a04bc08308ca114c223804103560d541a6809f266245a43018e2b0fd21c3c3bc8feb0bc601d404b83ed0c7a567c94c9008813f11940d58355042a04bc041809f283a41c204fd125088e114c23281ab06aa0c6c99185e3069a034c0fa8215025e020c020836b21d6058c0cd90f51c5603bc3f4870f0ef2027c04b8f811fae3f8425b964c812f12e404b436b81ae0bc218dc45308ca06ac1aa834d01a607d410a812f01060104054831b21d638ac0b1809f01de3fe47f58f831fbe12f4b264355847e4324146831d1f4e19c480541ab88ca40d4800409f847e49ac19f83ed04d6066c2ee840b06d6430486f869304e61474a82408388ca40d44b38083003e009c07f81ab013e0d540c48fc486ab03fc19f823f21d602a48bd9322835708fc020816321d63f2c054826b26460dac744409f810645b40d5896708ca114c7f580ed03ea034c07d833f047e12e48bf93311d262f8a041c041047e49ac0d58967069a11942299035088e4604875816306aa01cc05793230bc6020c7f38ff5097a3742041c08300ce01cc8758163237206ac4b3834d22da119422980d30e963eea041c0af2646178c038807321d6058c0d58967069a45b42328453206a111c04f8dd11fce020c16691249ba3025c3ba906321e23aa204bd6d91ff1020e04b8dd11fc23a9424f81cf22f2020a3a5c1f509721d2c07b8ea8a30308fc02080a306a945fe07f917b8dfa09aa0d5c967008245ec02e80f906e60de405181aaa2f7259c232823f008239948bd826b23724c8c1b583610b76028c9ed81aaa2f702a402e8e8092cf45ac8648967219606241f0516da2d611947755169a31e114c6f7513f82fa0da44b34e89a85216ec744512b8b7a4476742887e87cf1e3c1f351158132133c92b510d86465852885c3ab074e2952882c18d21f314bc09642ab84720c0415550f78b960adc32150ef85720bc26b1c68d1ac6516a871c04500560a3c146851d0df9437e2679553275e14748e350d58c3637ba48ec4cf1239430603b897b26621ab4abe93cd23921264b6190b7837e420628e810a9e0301d4780507384120e5c6ce5051a16a4924aaa4e8d9d1a4142728c03b007a39421a7c34f00c128b61d783ad145941b608e81e6a09f18747e54f9d9fa2203c7a346498162123c2c9859520aa1a343244f918d1a19027c3c0b9014e0cc2029c02f019605ac0294ed182b208047684f759af246042834f65857209ca7adc68b0d1e18427acc6cf09653cd624492249e370fd430c49cf939e494a78cc20b0389244617f89110e893c5627186789e1709d46b883eb1b013bf62b4812c9db3037c0304ec388e6160275bc61b28513ad62da935a9d5b) (ReplayFast.packedGroup 6 0x52ca6c0c3af143129e653c83af17812c961d78a76945f28bc1d783b1164928be52283ad145d004e0098e889aff004c6e84d6f80263c02301c0130c052f8e0098be286ab004c1aa431b80260c6a25bc013096d34f60098dd29a67004c7854d23802642b2690c0131b01192600986489467004c5194d19802635fa5fec01317f90656009819491af004c46b49ed802627b2476c01311d910c6009843082f3004c0bc471d80261c72123c013048d185e00986168db3004c36c42c580260b1268bc0132205344600996aa809f004c0274a8f80262a3a674c0132c5d339e009959e99cb004cb144ba380262e8a5c4c01324b92d1e0098e1294fb004c9d6498380263ee24b7c0131bf52556009913891d7004c4754935802656b2498c01329b924be00994ac925b004c9b8492b802635ba494c01324d5248e00995da9217004c8f249038026534247ec0132af913a600984e891cb004ca9e48db80265522467c013232d22ce00994889157004c6cf4885802622aa440c013261d21de00992e290eb004c916486d8026415205fc013017d00ae009802a90d3004c80a486380264062428ca81075e2f32427c11502222712426c95b06fd211e0229256907f2f241d78a7c906712242c9482fa416164a416c25d15c920a633f85d0904b021cafc48218b86583a40fc0b9014e0cc4438481d903a0ea41d38b24903b2d1c1d68bac9037022c17948198da620bc33a4813874e10b23ccc0252ae1015e20180568ebf0ae4a7380988eb3004c0db9355092255220d2c1a5195d18063488cae8a0314041cc88f68a0b13548a145018912013432285c30ed911a693991910d1a11a227fc6ab0aed13ee0db83a088d312240268e430b250ee631285e0811b004c18d88510055015e009841311ee06fc02b40478d2601160098600808706cc836404180263c4c93682b506350076af281ee8037512c3594019ab32056a00ad501100d004e00c88630026006443483a710da007423440138036004c00a401b80363e7c00c80410d3a1ad43f7878f10ea14a483d811310ee15b440d40418032220201bc6911b89006eaad80198036521401b801b008a011c0b18043008200642bc838902525862022c08d0036011c472804504ee103c4944277a02e02de3fb80b38f6a3b8a022c01b006e0234498804711ca405c3f687990fde1eec34e8627008a094c81592a50b5e19fc49a944d211624b2022c045008259541ed8d1c808f0054046801b0d5e11a4a0040378eb2006c02180410a0a00dc2998571011a407449587ef09f61e3c292810d0ebe066201bc01b121614143ac801b011a00dc472938b1c0900de04680470086405c01b88b3003a02cc13b856709f2145449783a71712240a059c8b3075e2134046822b016e02cc6dd85a1217606349f28902806f405c3f7878f0d3a24ac0468813008e010c01b88190a4a140427f907f2266200467184bb01a60ee41dd96df21fe1dcc2148e5c903302340868ee50ebf08ac9f6475980361d64412890b0ad637623acc5330029141600d882488d30114021833b077e0e1200dc01b003a58cc00a401b8036005213bc047008650ea052c3d10709006e00d80a50d5e09dc9eb938f08d2213c27b882888d30114021925f08d220fc400884707664f82234c3af2172207213bc04500860e1c46c8fe0814b406c00d8019024e02940598231071220646f690f4816b0e241f0401b803602d413b8215016e02cc28285a1036e52a42344505842a1414234d13b11f909de05a801b045608543af875912aa11a440f92fd12de09dc2d4481f8d4602dc05985a10b524a6c0db87ad0766407c1cf86bb0d1e260a234c0b7016615cc2d1846907b238f23afc6a3226620ca05ac0b50276006a282c047008a010c00a8f810d5e4a1c1e785048eb3006c10a869d226502d600d83dd0169167613d8758816b006c0228043016a23f41eb837a816b248c05a80b3008a010c020834d076e0f2c79d8d3d05360f7c72a4469816e02cc2b985a31f9109de3d7878f0876236a00dc0190036406c09483891bda20cc414881f202e1fbc3d181e903464c0c41693e52176208200dd01b003200540948277002611a405b80b5014a0114020801b09e64ad419890f084ef006409481ef002a559c00e80b7016a02cc02380450086006c13b859d04a609ac17492b7218a14549438d0d23c243543af838506662214a0786b90fde0e9c3a793e30695221646d945f119d1d7e1d983d11bda2004419459d808a010c2ce83db07aa0dea2cec533016e02cc02380450086010476c8d110b3a0bbc1e883850d221a3c19d92db250e4c5c2bd8d0d0c5221fc2f1931f1a321d7c7258f331a4603543974277803204a400a801d016a029402380450086010400d833104ce09dc68e888519ca0e1434884630ac533961df8ce4910b011402088851a2e339c14b8ce89a2f0a6414e8e0099cb0e9c9f14885808a01046fb8ce5053637e213bc0b5014a0cc402280430082006c40e8267110a09dc2ce4885864e2212688c047008a01046888d211a660a5c68b4983808e011432586552916260a87ac3af103943c61338d1ca1c715ec24950df8c3e3472864c4d91021430604582f4a03700740238043002a15b49f98eba812b025402a4fe1808e010c2b695f49f3f15a400a413d827a39827c0c047008a010c46c92869ed7))) (q (ReplayFast.packedGroup 6 0x4dac02047e981921fa2682c69f1a092a460618a908e5f032c39747b18c361ec21d2c61b07490db6296836c9c6b4d648864d7b804e35ea6d4c3951c690dc61b88da8818f0bec06345e78bce190a475d60b11d527b619f89eca5fb0c7cb2746ed83f61bb2476c51511d905e603a81788de30c8c37846f5893e1bd2977c0d12d613396aa38ce4a23f033488f4817aa8e205a674d54719d125beaa3896ea5db1a246e252e9a15e3a243fa44f1899213c2973c69322de14b420852e382ce3a02162d3450a2a0b1290ac027087248528efc22b008541b68ef906d142d0d3e1a78b2907522ec21a7c3ad069d4b864348b98a5bb42642d491a126054b4600b8b50a583193c6be50f1814e43c295cc3a5094a1ec294dc07909514a4e10892b2a51b0bac95c4b578ad22d5a904d20914520ea45215287875e287293dc3af2955480e239927694570ebc9018a2aa4d71a6c34e8c248c5710dcaf385bb0c560e9292fc1a101f2067a785c3ff0055301e2b78f0b0a612e9e60383a7174d49760de925d0b261a446db525d837a1652924c02712de236c15881b9017d48de2b0844f0acd309e34c8c26a45f48bc51d83ab16a548be1d883a914e1284e1d783ad142542de1a190b6a45b488c50983ad1429488e1d79222a4532854911c3b11565488684e921e966f2cdc1d483a716412cde59b83ad1735487e35584370ad214343fe9022a437239425352158a2e3d7a905c211041a15925a8cb51176e0ea45974347868e218a904c3b107562c8a1d2c6ab0749480e1d694bc984f1a6c34e8c26a3fb06cc49883d703d147ee8d591b4a3ef03641784da59b4a25028fac40323df348413a4d9d8a1a163c2ca90550b3236728f2c3af15a9478e0db954ca3c30c6c0dd8594a3bf0eac1d48a1296a30e9c1d68b50a34b46945654abf957e0eb456a51d781f25a9a8e6c407120544ee2ee913aa2f74cc48bd51cba7b6049a8dfc08909651fc62ee87f09ee700ac5c48f72a27f146489f4935a70a170449a51b786764afa8dacb3107520ec45dc801714a146ae1d683a7075e2d4c00b8a3aa34b0eb455b51998d6e1fbc3c7874f289e0d2a1b6c0ff0251054e1b681530031465e054808ea2f745ec147518d815202f4279518b880e16ec80e5189a27e04928c2c5bd29e90c169988304a30705541c251818b8245fe147804aa2f70c3c1775179851e554c807516d870e0f1c0a6837aa2d3114c04193d8a29f4f6c0ce513f8d5e582289dc52b0d2544e604782f0a21f1a3c887512d8d1e44b2899cd431c2e05ac769510f8d0e443a896d5cd0bc144960a487f2a21f0e04887837e9d1b16fc746510f9b4256e2848d09129e944362b78f0b128144261ff8902a20704944a050ffa6560bba87ac50d0acd43c611281b126b9435628a95a2849f093c322419b832e066c2b780609b4b143c6d24ab5a1aa0e9c1d68ab4a1ab2b241d48ab2a17353b4569430986760efc00b8308a15b029cab1508b86760efc184506d87622ad2184d4a9256e514c18450558a1e1a4a80ec86919cd406e1918f9ea0334a3440250158d220dcc2b34fe18b36168c10585949f730c6c2c7484d867621327cfc26b05dd181634686050acd3e0634685532bd53cce10880be9e370cec1df945529512f8e0aa8be299bf337c1c24f0b87fe3482772c33f2c052136426839e9ba30cec1cf895b070935ae14495ea98ef04840154b639ad65702499c3c7017d1fc647e84b686a3145c16242df86a220b416f8777802e28ba16fd0af0fee1ed43f6901f0fea1b4c3f787870fe20d44499882d18ee28bc16f8cbb0eee0eb45ce9419214e192c32a83b31a062d8c2e18643058224c23bbcdd116be5064a09864b16c6340c912847311ca537a16fc6970eee0eb45df84c109c6192c32a8ed516c60b7c99a92468eef1ddc2d34c7798ee0eb4643cb81178131de5c08b5a907f138c6364351926642bc3fa8351107e3a24638ca7f18230ebc216483f905a20fc53dd2f1030920fe4168933215e0d4441f87f50da61fbc3dd8655254a443433a4351905a24cc85787f506a229ec34b8e89085a2bec423c25d26010d461a8882d1266304430e8c710572211c045961d11a23ac41ef83db07aa07acae59346908f31c4276884698e337c46714847a15e31c41158123267e07a40d9884719c531c61c48fc518ee138c6384c778fde1eeca014351905a24cc85787ef0fea1b4c3dd835114f64a3c5e08af7280a31e253dc87914f50d4634b8c770646321c1a84c778cea195463b4c8799e6094ca4f8c77970231da608cc1119c52d86485896e94f70ae40c290891dc924ce4168bc7215e303c3f6901f075e0eb453d8b61126650bc644493392660ae48449639190e3c060c28ee58cc2198c48591ef017d211e32588469db30eb45ce4c118c9619543278c11030a304a2afc5650abe10e49384e05811607aa416d4cf1c0a42ec7028c3b175a1a7441693009d13193c40c4e558cc2198c05f4e4b8cc24ed426592249c874cac1644e3da8a60e12709cb9d075a2ce25b1cbc9075a2d8a702cb9d074e300a700c3af13891f0e3dc87c32b0137ee1918cf29bf31364b0f4df7821600aa6f6c1d30fd537660d789549ba70e9c572401d803a07b26e8c48926a91bbe6e4802d01861bba646cb7308250d461a892ff1919371634686911e3536ee16e8ab694b30ebc52c4d9f909e) (q (ReplayFast.packedGroup 6 0x4a6e566842d12c22b5a779ca2b297a2c82592c0e105e90d6e1d9835a83b7138caa1401ba5361ae43fa877b2b7a51544bd84ed03b6006c592844b89ca112c748829d05363bca94dc6b90fde1e1cade84e32535076eade81db173e2e7435c84df2b831fbc3c3929aaa872b7476a41db8d3a1ad43fb87b503b63b8c52341db8d3a076c3ad8bbe83b71a7435a87f70f6a1fbc3c3955903b6366294dce9115bb0c8c488d29b05e9006e00d8d810d7224443fb8add0f6a53c2488c01b0d3a0ebc3ad8a18803756f4166886110ca2b2c50a8ac7159a1ae434e87f70f6a550c10b821d0d721fdc3da84df1d22244400d55bdab6e1ae4518c3ad0fee1ed41d78ee3146156de35c87f70f6a56b6aac85a6ab573c3c6a1829d1f1152fe21690510dc62f8484c8bf094e70e9c1d78a7320a229c293dcb9f175e22b45eb478da4f652fa2edc78d0bb556a67e096191e9920be2449415013221fc26a80bb105d569615c85e6a9c7538c73955a3856e43dc8ed86610925567e3ad8c349e0f1aac53e4b0186823c1a57fcaff229a2c02acec1a1033a08040b04f598912505443f944909923d62ac8c7cf098240ee23995908bef17dc81d9274ab370214accce55049156463259274a32f585c8cb82caab1b494c3fd86a89e0f494c4d587fa926b4e142df89348aeb494c2ba8f071a3617e44105461a6625182582d2bf16092cee1ac8b3aab0f09cc93a82c3017a4ebaa90c0a72a41560615b85e691371a6c44d557d84962e24057828eaae32e241aa55658d361a645885563989a11dc62f555b8042008c2e6554b9a3641b29ddca0b08ee27f2938d27127761912aa4c5c3204954f65138b0900f62b124d6c4e3135954ce6538ccd08ee3362a95c483017d547e2608ab885c70c9c17147c38f864beaa8dc4e3192954464bd93908f57405c3d5957695df2bc4577896115cd1aa644286248d4f1a9c61486a518611a9e35386a9198953fe14889ab1b41539e929840d0c4947b61d88a269edf3d9c7918f6f052e47b47d3494d929a119c68d54df864e1082745cf7b1c3239947a38d471d163ecaa6ec5772a5d42060dd9080a9af172420954d1856e5152a5cd1c322de1732a59c57919dd3f4e015861701f215827a6c4e51fa50ab601882ac86070c0c1808f4c9b3745bc6cd49ef93de0e7aa56c5731f95092669c8075008a092401543f187e21732a55c4d510fd388e2be901109fa32b2678ce2319e152568a68b6ca917324463a8477190952269cb848910fd5216202802a846f08dc33a46118b86190c7a98610a903572c0f451afa4e246bc320547d9caa19026f2c64f142105966f2816519e118ee2e5863aa8f3170c74293090c8d18ee022863b00ea34e2a3bd36b06361642a2ec1b70a3612442ca4cb58c9e32d2a2dd3bf0af237522e2c5c90b8a510aa24c0a9015619b231dc665008a18ec0579448a8b3020c9dc4fd79a963f642248fd6a8ab573c17753ed8c8e3bd4320443f89ca4fb2127c43f277649c405e824ea8a3572c8d6839ea89f34b4b1d802a9f9f27ac7e7544d9caa184aa25c2c31e6d002618f8008a893172469c905f0cd9510e2438646a87709fcafe81eaa86f56dc2c85433891e4872302c60506a150b61ef81eaa84f351c76b81691cc950868d78dd4a83b121c8ed4efb90f23beaa0dd5392d95502e30e93b889af135c05f4df18cca37c22b3d40b0acd37c66f88fd0a81f13b49dc540b82ea1572a04c4391ca5500635586d90c31370625891eb1b814b8e71592e31ab9402e7fc900b1f054fde18793a89dc34ed458f4df59dce11247704de59bea05ac0b48de49df7170c1a846158a7e18521a8cefb06a200aa9fad3af10fd4fce2e18888a7e3009c20a50b1a16228429f6c4e318e905960b28cfc9fa7138c4f349f184723f4a4f7c95b06f526ae4bd870504e515064f789ab13e215044dc53d7a7ae347a9f1d3b910594f8649491da8bb726544d085db132d4f5e79e84491e813cde00486429e0f416c2fb927481cb0394b064ef586320b0a69cc6430c8a01dc0224d279dd635740b48e809a37349c69c8d1b05363c1a693cf371a4e3bd286ec0ef21b922c62ef88b0a79b3bbc6d582d71e594f2e7d88e6306a63d12805c62d20154f2605480b904614ac617292b091f723ec97d4001805e00b4000426989a209a21a3c68d0d120d1a9e2c95505d9209e3278826a77b402c7d3867120014ee66a38fc508923eea9dacb0908ee2c5a88cc0bd22314ec6a468678a75b039c2794313862619a20edc1db09511f663ec84c0a73f2e2447e9386a7331eec9c0538f8a1e4cb41f68594a71b0cec69688fca7074b3436c8ce6a6e3430440d830d22950946af38265056a17f412853698ae23d0a9aac7bb0f1e1744414c67f0a4d1e6e414879a845308a46c652b98c364ae29a7c02d0839484e9ca921305e94d3631295e68bff048c77c85ff1a414d2e327936ca68b07646cc533d86924bea2ffc341056a0e8cb2985fea65f0edc96c532d8a1e56a46d7530d90d21a4498682b504e251f41ce5329875a10b298cc5bb111118ae30d862aa62f35ec0db9566a62b24a4a5a4d9f80a2547a522c10d2641258632684c0909f213c6cf8a4491e7057c96188f312c14c3e7158d5d02d63baa986c869056a4f22924cc111551486e00f9248a21b551c90d4e8d8b763a32302c6870c09405634590148083) (ReplayFast.packedGroup 6 0x16b45cf45fdac0a3c1410b85fc8ca3302435c87f70f6a19441d38ee318091946a948b9e813b076c04e86b90fda1fdc80f87b52a5a3b8c60f421d8036005c59b409d83b6027485787ef0f1e16b460b914d1835079e2008930813b006c0ed809d2c0a2cdc4d586970d6a16b460b941f183102762de960524a63c140db945d2a9a23942088013221a085c04e8351110a118c23383d507a20f5c3f2892f01f250ec69889a683b7076c32881e7043917ee2169497074e312a10ec69d0d6a1fd436988611d6e25820f3c01b043a079c1e9d353080e2bfc15a82ef07aa25ba0f3c01b03b60874328883f0d3a1ad43f6901f0fea1b4c3f787cb0f0e079c03c807107a613942fd84011d6e23942718b05160d0f4e33984a90c9e2c1a0f3c6b50fea1b4c17982f500ea0ad41918679084213942fd888508023adc0d98931196a0f4c52281e68bf72bdc2fd8af895ff240c015852f23f9218643083a7265e10b2430caf115ce4d2c572483f843a006c3288d7b26a620fc5c485e10d3a1ad43fb87b50fea1b4c0ed88610c362586b2d88ad15dd218634e875b1dc62bd241fd311036e21849c7841107de23aa328c01b043a3c140ed869d04ef1ad432883a704ed087600d821d002e076c55a47ab8f560e9c1d691ab16aa25845a447ab885a194c4b091b4843b076c10e8ab48eaf1fbc3c785ad2b9d087610e869d00361ad42de960503b62c042fe835a8ca316b456645fd880e240c015852f036655321adc7ef0f1e16b457f421d8d3a006c35a87ed203e076c10e8ab484ef16b4573421da8ba44341d986be842f16f458041db8ca2006c10e821706b60cd434e86b30fde1fd43f687870da61d5c13b950503b64d4c988840d080e13b4472930d0f56176431286930be2379c12885fd2c26242c49847aba6a61784af38b89024247f2328c217003608741ad869d0d661fbc3fa87870da609dc9c781b703b7076c3d542778d3a1acc3fa86d3075a005c1d38b5518f62d2210ec21706b61a7400d840d0d6a0eb410e840d0d6a3c141d385ad2b3d08762d6914116b1085e3288d99042e1a7410e94292bce19941488277196a108479582971ed909de34e86b30fea1f1c3f7878f229a09dc64f95771941087635987ef0f0e006c988903f043a357c75b883f228231b241fd5432b9a20fa6afc6250cca32d423184211abe0a74792421d8d661fbc3e5878f0a46453433f821d1942532499c86329b331a7435986510036085c782835b14ef0e9c3f7878f0b5a31148a68c408ca3085c00d86510d3a1ad453b87f50da60d6c6cc87ab874e312c3d5864f2846312475b8c349b33085c34e821d843a1ad253bd31126a606dc4308ad9063623aa4d5d0d514ed194600d82171e0a494c4d5869d0d6a0d6c988903f0ca236640f4810d074e4c842d68c409b334c4481f9353036229dc11a92c31a360f6c1ea813c94ef4c44a1988ed12aa0acc177465187be0f74698421786b6194453b83ad042d2da61d38b4e842f451434e86b3042e597a53bc01b002e194653b835b075a597c34e865094ef006c92989ab06b629dc34e86b3075a1fbc3c785ad292a2da2563c62527ea118c23395391a3529dea2e81b711b610441e883d508ce34c2533c3ad22890d6e34e835b0d6a1fb480f8a5daa5a10b252dcc7b085921866bd963b036e1004442804119d2239415a82110782355a329cb2707522eba225cb2d07522ed21adc69d06b6194c35a840d09da494c4d587f50ef616b42258bbe8ca72f3c328c5ad0d690d6e00d85210d3a1acc3f7878f0a52043483d87f50da61e1c1ad931100363c143fa86d30fde1e3cb0285ad2b9e2f4493d88ed056604e22d6c7f50da61fbc3c3959086b70d6c59395cf0752478c5d7435b89c653343e784c12a2611cc32592251661085e97a8c7a8037085c00d835b14ba2e821adc35b042e0ebc5cf85ad0d710d6e10b8a5b09c61ae4ae08ef2842f085c34e86b5075e1fd436987c706b609dc50d8a892aee2a1c75b956114ed08763f7878703b5085e34e86b50fea1b4c1ad842d042e31ec523421786b61a7435a8a67042e0ec410e842d0f56507c2d68b2717ae18ac5e845ad8fee1ed43f7878f268a14a210ec6b50fee1ed43f7878f0a520764aac85ac842f10b43fb87b50fea1b4c4308865142a2b341d884c11e2a36643288653043a085c3a24a6780360d6c216869d0d6a1fbc3c38acf179e1e343d58be11d6e57345e04a3188ce118c0d0925f02550d6e518835b2bd929761d78a5c94630d6c52083ab173657c41d88b2086b71a7435a87f70f6a0d6c51895f114cd28c634e86b514620d6e34e86b50fea1b4c9298ac708c6186c23389ab06b657c4aef8d1b06463c5493d435b80361a7435a87ed0eae1fbc3c78787158e10042de9605219e4824291914d0a522c04341810d110a56f485b835b19c9433e5948bcf1492138cb23499193860eac4c84ac7a19e1ae43fa877b158e576c9144ac789da494c4d58ac708962e72af6ca2b2bb757c452bc3af074e295a867d5db219e1a7435a95f12bcb1fdc3da8a67875e0e9c7718a66a19f576caf884ed0d3a1ad43fa877b24a626acaef844b219d577e50a8ac987562b22aedc69d0d6a1fd43bd9229a4a626ac91484ed145e112c5095229945e13b42259228ab9f2f3c8a68bd2ab9b1384aa155bd965a0ec4526401b881a006aa5ec3af1449)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48323f2d07915b21ab40f781eb25ce104403990c512520c6c1b783eb0b1e3a1c30c4757813a1d2c00d815b20f216ec1c381290eae0f740f747578d5a02449648411240a0fac1b086188e97006c0ad85bb013a1d2c17782f51096023c3ab840711fa1eac8e486ad01564b2430c888908791eae15a901c8eaf2b64208919707de526a3a5c01b013a056c2dd827784ee17f651692088aeb0cf46a942c98d5a434c69b82c9058e40c4721824d017a53a481685531b8909de356833b077e4adca54908b1a6e4e14735902c82b7027400d85db02b609dc17783d30aea18948e485e12bce5714025457580ea101c47e83d323920e1c31285e12bce1a1c5c495c512060e140aa857684ef02742fc815b813a006c11a82ef02b609da11ac09d0bfa006c2ba82348ca314342b586af02a255aa2fec01b0c4a0e1c2ed84ed145e194411a838706760efc8f394a928c217f471e46518d5e15dc0318b911ba917f60df85fd0aee440a2fecb8929d50b3e286927d059e46222fcc6970d6617de3fa86d30bcf005c3d545db8c4a57da1adc3bf2b89056e1ad815a8aeb0efca7b835b8d0e0ee213bc6252bce465a11ad22f103a13944de41dba21e17820add2b7056a11b48f383bf067645ecab88cde813b02742039605003623f42de81db0d5a4074144815b038f0f541ed837c82b7076c00d809d0b7a101cb0288fd270e339c295815b2a5e076c00d809d081a16f4203960511fa40740ad8d530582339c29582892b460e1c03181c683b7539c04e41c79a362ad20adc09d080e581400d88fd0a1e1bf4a73409d83b602740e38eb702b608d478286970d6629dc3ab42358b7a574cb028f37056e0b9c44281b52859076e04e815b1e0a071cb02801b080223f492984671d6e118c2de82ef056e4cc425b8d1b2aca09da0adc09d038e494c2338eb708c657c4a2a93310d2e09dc68d83db2a7d02760ad9253038e54e400d809d03b6119c75b846307b640f455a95792a7d056e00d81c7013a076c75b815b0b7a494c9fa80bd1e6e4cc45638ab483b758141df92b70582079a0adc09d038e100492984671d6e118c2de9605003643c449181db02a615d455a4153910a0c6c0da9436813b071c00d840124a6119c75b84630b7a054c11a95d301ca54e41988a31014e04b49fa80932c0a16f449181db289600940e0815b1b2633ac4ce809d132d08d60a981c724a6119c2318651038e006c200925308ce3adc23185bd03b608d401283052a9508d600d81c70802076cb02925308ce3adc23182351109076e1df92b7058233920a9c3db02a6071c75b92530b7a076c01283050d722b1c1ad4153838e006c1c3815303b508d62de85db0035054eb0285bd0802006c491812d1d6e494c0128153060a42dc11a41dba4a6071c2338eb708c616f4b02801b110a076c2edd06d0aeb346c7a98287850e3cda11ac94d20d9076eb02840111fa3adc2de94612b19071e2de960524a6006c56c90790aea076c9098625038e3c142ed85fd0bce0b9c1ef85f720f22b64b02874b046a15e40a881970c2e24a49449275230e39242fc94ae8e9741e43a5812903dd1d2e0cf81c9285917f698889ab07be15c42fe81292ace07bc0d8959a8bfb067c0a695988bb74c44b0282f512d249d472a821d844a216a0e3c01b24a6076c909857520f216f4b028e792be20874191832f011e17f40e383df0bb608d42bc8151032d176e0d085da8bfb0cbc0478e79059a17f411a857902a20f7c0cb45fdaba60c8c2768625069a17f43a59069232656a23a5c7392432176e89985da8e7313b46758f4d0e9639da2fed5d30342067411396dd1caa123c320421d85ea17cc4b483e124ea0ecc325902083b715d483c8ad90b7a494c00d86250d5a0874ae99539066217f40ed93af077e3b242fc92748bfb17f4ae893a10c8d087600d92530c4a1ab410e81db06764812328d5ab06b61ae210ec01b24a60874312857520f22b642de85fd0ca215e411587e48ca3087400d92530b7a15d431285fd21e2072c83c8ad92c0a1944094954d0fca08b40f08e5504e63d4c87e4651a4a616f42fe8651106108762ba907915b216f4929801b1cf2024c10e86ad09da20fc2fe87392ba221869788272907f41e42de81db067652a4349902703851ce62de92530e7208d42bc938510e227b239cd2530b7a17f4314883f00c621849e482c304e6369c2fc898f2b7e38447128dfd1c1a035439c4861ac0a216c1f080eb210e3954139483fa4a616f42fe86ad2c0a21c43f2822f207e39540ce86412b5e20840a8848f08791f961f08651a10e4f822fec6ad06760efca548ec90d2617e42c686408aeb41e4b02925300360e1c2bc8063025215d431286ad0bfa4c441ed83dd05ea1ae40f48969240a49d41b08e551a3606c41ad45fd8036494c2ba86250d5a0e1c031857907b60bd435c808f014e48144f683611a360d6a2bad07900360e1c0948ad90b7a087435685752a9a0f740f78091015210449f083ef1c9d15d61ed9253043a006c1c380630af216f42fe81db20da1ab42de8d1b0aea0d849c245fd8d5a0cec34984f90d721fbc3c785230f190876312925283b716f43128ad92b0e198433193af0586191a04ec5ad2169006e00d81db013a17f410e83d30ca108760ed821d0bfb006c04e81db0bfa1f941d3883f0d711f9634b87e50d6920fe2d68c048fcb) (q (ReplayFast.packedGroup 6 0x7761d68bd48063006c01890af157e1fd43698379075a2b5c566949f05b63c52018c031215e1fd43e3801b0712077426b85db04b2109a26bc25d084f187c78841dd83ba0eb4a2f8b8e83bb2cbca668bd48063077400d80310bfa427409194d504561ac40f495fd258606642b78c8c806307740b1801b09ae109c0e5909d0246535411593e50b3607a4afe92c3033215bc3118d611e4e3bb47178e830062032c12e894721b9109e85787f50f8e1fbc3a7842714560eb412e83af28f650f451d44278f76109c2edcb311642195459944d7803628e484e812329aa08ac9f2859b03d257f496181990ade188c6b08f27053a0a647d48eb11ed1109e75994ba86f32b0432a951e85970f6cb2a41dd80360de400d81dd05961ac420b83ef07da32bc5b942cb8d2e1acc3f784271471077600d83790036187c8cd869703ba0e240948f111f961cfc6a382cb2a9a06dc55a9655053a3ac47c642cb87120b2a0eec5150af6006c34b86b50fea1b4c30f8533083215b40ee841700520fac1f68291195e179c314801b1e462ad47f58ff91ece2cfc13d931e83bb006c30f919b0256024c7158ddb1e46077433344278f76500c2eb866707730ec41d78b3086f31a5c35987ef0f761e3c1bc9403251e2dec5f04379970e45345bc42cb8036466c09484190d661fbc3dd837908c60b2c70c43799c2e0b2e4ff94030dc50b262dd84070f56176a157d3590a1e339a0edc9291f71056e35781550a3255aa0a9c1550fe505363258426813b58148c281c68037056c75b815b081a054c1ea809d0592006c0a983bf078a0ecc0a6815b05ea0bbc8d4933128ca118c35c8d1b0fea1b4c57783a725b210b20a9c09d02a60c8c0a686b90fde1fd43c786d307b6076c2b987250a523c3c1a482ca83b7056c00d8153013a076c0a682af06460de435c87f50da61fbc3c782cb0e4a0e9c9fd914d13b90de6b1d83788597532421642af82a6053400d83db0595054e0ad81db05920bbc42582f50bf2027499882a5029a46a400d8665055e1a5c2b986b31a36054a157d3110d5e0ee42f0840106f25414228845f11fa0e140ab84b70d260abc2a884d687731abc347918317110de620088fd126905360a683d5003605341df83c505920e1c0ad809d05de0a948e4946508ce118c34b86b32b7e054e3f7906b0f9617ea0a6c01b0592076c418815b26a618dc1dc86970d661fbc3fa878f0da60274191801b03b6056c9a9822b070e100447e87250a52148c08684f903de07a48e882e7039205240a68153171254ec1bc86928e4b32d433a4637a56e17e615a81e68593076c04e85f883b7056c75b81db07aa006c0ed815b013a0efc35c87ef0f9617f417a82ef1b7a0a94ae291c90b820b2468d90e10bf75554b2d41db82b610340ed43d3a56e52a4998874a87730e1ca5790c30e49076e0ad8eb7013a1ae43fa86d307a6076c19194c885970cec95b9331046b3b2435789ee83b7006c04e81db07720bd41779331046a0dec1f080d9040208c211ac01b013a076c1dc82ef26620a9435c87f50da60f4c3f787cb0f1e056c16585730d5e0b2434685af0d1e0e142a3863708e6163c66f823487a710b41d78aad1c622a221dcc6b90fde1f2c2fe92b7294e0a94aaa91fa85971ae43fa86d30fde1f2c04e82cb05ea0bbc6de82a52662346c94d83af144a555451142cb8d721fbc3e5815b013a006c2fe833b256e5184152922d1a360b2c2d78633294d0b2e23385e083b7056c75b82cb00360e1c0ad81db077217f4196918105910ee61c392b72662012c16441db870e0f840bd846303b50b2e0ad8eb70036056c04e82cb06460ee4a6490e087730e1c8f392b7266245b41bd814907720ad444243b9861a54e4b5a96dd02560682165c01b070e0f8411782cb0bfa023c17a42cb80360e1c1f0815b013a4adca5493310d2e0dec359817728a61fd42008d1b0da633a4509929a8593118c2f0423594e652fa0e3c407273d056e11a815b013a006c16582c9065e0f4c0308407077217ec0e3807105ce23f439c8025120615dc0aa93190c4a0f6c0ed4739971200ac2f085750c49071e19682f3038e1894a3245fb870e048c11590a10392065a1dcc4071af64d642878b8919ce0ee22edc57523150b2e0ad8323013a0b2456c82cb2c2e01e485787ef0f0e53242fd42cb803602740ad83230676176c37e84f90d721fbc3c785231d225324a8d42c9846a02740ad8323002e532413bca67085908d60ad809d003608d413b832f011e0b240e3c2f300ea16ec35684070f5623f48e481c6859309dc11a85bb02b60cbc04782f300c20cb4166801b0d5a02741a68e7915b20b2c19d83bf29520b242bc83df07b61ce4426938528a50b261c383df059109de11a85bb013a09dc00d47e5a7b604aa11ac15b013a006c11a832f065a189404785e12bce0bcc34382cb00ea1d5e2368b888e97514c1bd42c98342065c0a8857082b7027400d815b0b761ab43a582c905de212c3ab83d3080e472447e90550fca20fc1ee9260907f1ab482a87e524c21ab41e892e7205a07240f447e5870e21c4091822b1dca56c23abc6ad15b210441f783eb293647247aa8618859302743a5801b02b61d5c00b888d0b76462c16485748eaf056c04e874b003616ec00b87570fca08b411580610af256ac55a47e58d5a216c1f087e501224b2420883ef07d6) (ReplayFast.packedGroup 6 0x190c26795c2948f00a41354a45a112242a3acc3b30eb129061eb9566946f0ffc280c501126128a6ae5815906860e7a511c26f006127fe2448da480af4d6420480568a030b044b740578a1e015a1dcc5c308d212246968e85244a013415b802b0a02395427491be86f31acc1bc842d075e173c8a082df143610241bc8b8115250de650d90af0fda407c3f787a30d2e28dc1dc8a4106f20ebc1d589ff2832192c35f83b32c4e19545dc85c3029a13f4204916693ff42bc3f6901f11922ed441e868f0b8649449998bf086f329041dc8a37143642bc3f6901f0fde1e8c34b89ff2832192c35f83b32c4e0de432a8a230b86053427e8409145127fe85787ed203e214c52683a714da20f434785c324a24ccc550483d857226f4366c8e5145913de12985d6877328dc50d90af0fda407c3f787a3107a17f45188a410d9a0ebc1d8941909ee192c32a89b70772170c0a686430a0613f416089ff23ea1e32366d0af0fda407c3f787bb0b9e506432a8a450b5e170c36685d2948b42bc3f6901f14621fbc3d1814d09fa10243c6414da83205342be4a418b9e450416f4a37a15e1fbc3dd8a1b282e28aa234c48901321d7c3468468946356f41d78a372b7928b615c9251222a4b1c485437994ae0de20e6d099260607342d44a2ba5e25052514cbb314d1288e5308bb314e1286e0188a1784a6188a509c4730af91fee1a087fa9323170c67347398e7226424cdc9cb075e266a4ffcb2b0762292a392c72521d11fee2e587fa93df009c89f45758b8e15d24f6c533113926f62e49442934f100c6fb4431886235c24cec46722d1140605691e0811b4dac04644698a0211a24c9c1f91b15263e05e912a907f1a849f44649815619223cdc1cb1325109e03988e486f32e6c16dc3ab148107761d783a7142d06b648581bd074100c60d6801b215e1fbc3dd81dd00620b6c41f90af0fea1b4c3f787bb18f60de483542db8f3642bc3fa86d3074e0b6a018c1dd215e1fd436987ef0f0e06b40188427131e0e9c3dd837915cd263e78a84e315b9109e01881dd035a006c213879b874e311a213d0af0fea1b4c3f7878709823c54325865506460e9c630842705e907760ee90af0fde1eec0d68031003624d44c792f90f35265e7718ca48f370de43cd498fa15e1fb480f92f92a5a329249accf309b64c440388947121644543478045036649e20eed0af0fde1eec0d6801b03ba1c941d783a706f2285a0eed0af0fea1b4c3f787bb035a00c40ee898f075e286c12e9405293e24d24c7c1ad0062077485787f50da60ebcaf885fb18f628924a6c099222a124a49aca89150e0ae409c41dda15e1fd4369801b075e2a140ee8dfb1e2920fe3cd83a704ba4bec625479ba5ca2c1a39fc7bb0f351ce61d791b28e4b0e9c1d78a6e8d671a5c97f46379b6e168a0d6c637215e1fbc3dd873f006218dc35990af0fea1b4c34b801b0e4a22ec39c893506460f5421089470c9619545d781ad17ae20fc09c4935806218dc35987250e7222ec56690af0fda407c00d8cf305de0bd45d782b7107e25344b085c3203a009c4949224907f2b3485787ed203e2e7c4bd835926be36145eb864b2a922f4239cc8bb215e1fbc3d18739179e2ebca0f8bd113562f4c981838f10011c960188637003620fc392893492c3192ca0c41ad87aa251c1ef83db065a43dc0d682e70c864e448bf41ada9aa07ac0f780fb008a092432081c90359251e15c875f0742589c2678dd8926b4d4c85787f50da633cc17782f5056e01e44a3893500f242bc3fa86d30fde1e1c92384e308e6544c912965b129b4cc430f894d1e960e1c8d4494da662437a4a3c869215e1fdc3da87ef0f0e25eca93864b0caa53c4923882d08e6301c91283890c3e3d2cb2d49358c96130241fd0af0fde1eec3fa86d328061e1ca93864b107e0c8c78a483f85ea01e441f485b8da6130241fcb81248e4cd45f046b3a15e1fbc35987bb0e7d1ace41f90af0fea1b4c34b8a4707562ebc67982b906461aca41fd0af0fea1b4c3f787872be2138c2608f152a26192c19182f500f2491c23992250f572ee43a5c3ab14a11cfe9c0842c8e7342bc3fa86d30d2e33cc15c83230d6633cc392c323215e1fd43698f148d6704e4210865517ad18de018801b215e1fbc3fa87870da62f5452d8f1509c6130419195130c960bd45fb8427a44a01e4239924685b731ec63141dd98f62aa2018c1dd00621a5c16d8427075a1acc97c8ab9074e46545a485af2952528ca7581a30c6d1ace2fd922c8c6f2db49228b6a8c47188c8574427a15e1fbc3dd81dd084e4be49b78acc884f42bc3fb87b51dc62c9a16dd0af0fde077421383ad05b617ee85785db0fdd109e34b85fb084e48d45674427a15e109c3f745fb8d2e48d459444278f764dba0eec01b03b900c621380310bf642bc91687f70f6a18dc1d68acd29e22b2c9108ad109c6426a31bd2f91571188eb1087ee8bf7006c0ee90af0fde1eec9b7801b03ba42bc3f792f90bb62c9a2fcd0f1036e50da27bc4f71451176e12e9620884f006c21390af157e1fbc16d83ad17022b3a213c01b00621a5c0ee8427075a096481585af299a2f3c19395072292192c1389025283e2f4226bc3271e29109e34b9235215e1fbc3dd8b2906f309742eb41dda15e1fdc3da83791dc607721bcd0af0fee1ed47718b6e85b71eec559879b1575))) (q (ReplayFast.packedGroup 6 0x1fb43d1901f02990a1e998828706092c968d48b2500c9337e01c803f1a7d33769e78e0e994b13243364c9f881e006a636c86908ca14c2604d3fd13812c8e3448b22920719942cd8fce8def135437b436baa660daa2bac2b50ae908a62008c09110904de2028137182d066e31295e7080e240c0158577023e052411582290335307e99895b90739306634685bf02a5305eaf3802a82a71abc47e8153005530260aa8b3f14660a3a602d1f722712f56852909895f3102471a850f20ba2be25ddcbbb0b51225e44b92b69777428c84c4b3f8d5e2cfa465c12d1c563fac7b388cb0dc52ebe244958e94ef0cfc53b4b9f8b7a2dec9294b9b8b7a3cda5cac50f2a152e3e2de94148997132c5fe4b7b847e0c125bcc40511f92dbe992909e96d70efc1e9c3d30d5a3c6a587c115161d2d8ea5a84731c6d2cc63e586e094af102452b4ad7a9e62cc2130c42d04ba0982561d0b929da09645964261885a098456149a395ae268c12e89b696974a94b1b87b8967f0cfcb034b37a7461262599c57720112cbe2b49108965315dc7ff4b2792b650da591c68d0d222d8a582c403120529d68858bbd075e29d23edc7db166a0ea45de47db875a1f6a41fc4e5107d2c0680c8d7c95f34caca2a4af7a4e6505402688f7215a082c6b74aef8a1e50da56ed2730912286a56bc2612af52b1e19d9382957339543214a938c9e10b2543c67b253d29de28c8ea68a2f145c0154a73856a4dfa52bc1231a522e641ff868d0a2621a452b95808453048c1144a6f877e3b22533c869180d1da63b490c094c339540024a1ba9561902504c4870055223622e845f1f9517260d98d388ac32a1c34685048a5b05cc55f44eb9a8e538c6e4441da53a0232161cc6707522e5213bc5c3157105ce0d9811d03d1010e0218379143605cc34b83df2182093e12993008087286c1bc804302e61ae43f787bb01164cfc95a81eb021a0484201852d270200ac1278045056e43dc468881b0c8e133c81e83db048634346f38fcc849f10b424d825d074e094c40d82b515e105ce1bc841d1436173c127801707ae551c54983d72a8e05ca127c379083a08b411582250086286c2e7888d0812100c03282df04ee13ac1ee85610a1a49f4161824f0b8613fc9f98a6f1c7e4b6c25781ec849f187412793b88587469c25896b9288e49cc00e80bd0992009416186448ac315dc6c7427794360de420e86b90fde1eec9c08043111a089409081df0a5a14bc13b804511ee0f745398fc8883b0de450d8043267e173c533909d081214342e4856100ae100c472850127e610741e083c3141246bc79b8a7324721594b1f81e894131a1c0228a612755158650d804306f2172435c87ef0f761fb453384090b9e0b7c286909d267e17442d785b114121aac9f98e3f278e1224257801d14ee07ac297820b2b961582504c5c508124274127861d29122b1c0f781e914a64efc0d195cb0c82059432587a114112b1e090852f1b82375403280a7218a4232533c3791436010c99f938b14ce2b0600b8a8588061402533c04306f2286c2e784eb14ce07bc542840914a62ace9789224950b0de450d8a6703d207bc02184eb0d721fbc3dd85cf0d62102452994171c7e21fc05d95e894cf286c27585c500860de499f85cf024604840228a67081214b4297882d150a122408b8e3e950b01146e08a77014e02ec0328bba94ef43140f5908d14a651f2533ca1b09d617140218379267e0484015852d0d624cac9788d3894c304840228f3705820e544348046883b46b4a40404386f2286c20e822b00860f7c9a085cf11a243047518a47048200aa4a7ca471a4510761bc8a1b0086022c0f5841d2472424a20ec3791436010c2e7841c928f251c877441d81164ad40f580fb083a04a2027d611009e5114a5a441d82c64ad404582cd039610743138467088e118c4a783db11a2468c860494f9a861fac6e3441d82c6253c7e58ed71f6637240c581f7083a00b46a3494f82c606240c68eeb1fbe376c6ae81f7269d1ace95a808b2bc1010e02185c986f2005c275c6b304ed10e69cc87ee80870de450d85cf14c2010c115934102e617242e5822387ae24c20b9c22b071208b4112850514e62ae430f8fcc808729841bc804327162aa2021d64306f2286c530850514ce010c05c80bb078606bc559839f02e6495446d82230d22340c2cd866d0872253a021c3791436299c53085050b9e29cc53b8ab9010e07bc0218abf0c964bdc1918a85064606340c480eb09d6189c8044abf9a062afc3214a7786f2286c5308a6714ee02a404394491e6e010c6818abf858200aa53bc379143629849788a7694cf298450d83790b9e0e245598a670c3e2ae4043908d03de2aee0d981289573395453b4ab39f0e0f0c1f04a678a0a29cc7e64a61827622345338a1b14562982554c68f1df22a4e2e585c912612a1e2448cae950b0f841d9902094ef190c32087652a5529ce2d0912929c114162449415232206dc92e850494df1224a0a804d1caa35bc4c1887f0b264e944bb4a678b861a5c35a87ef06f2286c533868d11ee06d40224a6186f21ae43f7878f0f46298435c87ef0f461e3c1bc8a6f075229da533c37914ce29cc5908b23115a2cc253bcb2919ba2cb2539c7a30f1e0de41d48a6f976233745da4a678f1e1e8c530c3ad074e2d3c66e8b4a94af253400e82e90c8e) (q (ReplayFast.packedGroup 6 0x3ec2ef881b056e52125fec3df0bbe4302530c40b2c0a16f40458405081e04dcaf183df045a089446888cb14c214e4aae4137845604da5ddd5d322712e5e1529202963b0ad41608016963702149ff8d8c95bb2ffc1f894fa884f494415c89bd084e0e82414c2b92c4e1d7c2678827a89240f489c43f1904e2c6c1f8832d15ba31a415888d119520e840db8cd126fe548c1778cdb1e0a09aa1f8c82715ba31a458d89870cca20a405380bb035e08947028ca909e6138c1f84aaf89d24c521f8cb1b15ba31a441381af07420ae41f89013186227ac7b18fdb06a639f410790049053209c56e8c69163620a466d8987a4a20ae43478f36905320a44138add18d22c6c4c38f9519a2129c0db86911d2650dc9368597017d20a64138add18d22c6c1f88c3108e61d7c0d28cdb19a211dc65494b509b250d2413cadd18d22c6c1f88c3107660f041e186a31052335c5078cdb13d64a4440288090da62c745578827054a4b545cb9423191d2e5e239898716ba13046544b939af60652413cadd18d22c6c3d183f118621a8c4c39089017e508c64788270cfe2e5c5c986910746068c0db857f19a12e5e23984cd1f2a3c4c6684b9395ba31a458d8987195e3344a918b92904f1f2c1f88c3117fe0cd458d89870fc618c427c8473104e2e4e6548b5d89d252d258ec3af17fd283e15c8b9a90532b7463483c11636283c15c8f370d1e172c1d18b1d0c96191441481b312512c762d783f118621a8c1d98bff0d7a20143dd8ec71639283e1f88c310d460ecc5ff8cdb252220143dd8a0e904f11cc5ff8add18d20ebc23b8aaf195e334211bd29110121b4c96993eb046e209a59ac21b177520a6a7d8bfe8f2b17543ca8828941f501458e43f187e22b7463443f187e21abc662800f17fe336ca5481a325820ebc4028aaf0f46528c84f8cd087e32ffc95b8b1b056a0ac419d83bf07e20a3c1be43f1963a0fc412e8cd729f62c6c95b82b5001e336c1df898729463344706952319510fc659a800f08da4adc58d82b5077e30e41c38a0f07e252a415281a319b60d2c1d786810d062abc31994a30fa233443d4857e966b2c741df8c39256e2c6c15a846d001e336c19d89870ea21efca028f7319ad0fc64c38113196e53ac5c483f096372ffc1d68b9695bb0e9c5ff4a7988163d42465c8791ca92306332831d20263cda427c5df08311d864278a788e8f3d747d0829b1aa91c9e1d78aaa8aaf2aac1d78bfa8a83454c6be43078b16230212bc52b0829070e2bd859a828b003c00b40e5839e3722063d4131951031611680be80af38044ca40539436163a007c00f166a014c4e792b7058250ac1334053a56e0b04072942b04ce00c2007c0e5256e0b0419d8b35183e50aca5483bf0c3e09bc018800f1e220e1c029846d070a2d7410380c528a6145493980570e8e155c46540c59552051479140538d121a1c3578add0b363c9a007c0e5285609bc0188b350c3e4adc160833b183e0afc77c94a9077e014c1bd83850e4e0e1c1ed83dd0d0e1abc56e859b001e03ec0628d1d02ca268c4d840c58c3e018c63685732011003e56e800f038602ec3368abe801f2b740d7861f00562afc2438ca5289212cc54283fd17fa43ac00794b328b61502029c0e5285609bc01892b705820cec77c94a90202014c357895b14122e4a029d4a901ca50ac1378031166a187c24e92b705820cec60f83bf07160d34537838707b60f740628f4f1e723b0491387630ec21b7c3748fa31b6246a468e8d2b08b2014c6d381e31c1103161a680c51f263b7414b8dc5018e43b46e686db2352352c22c80531b4e078c70e40c5869a0c1c06283bd03ee3bb43a38eea818b09bc1a687630ec21cb437494411b8a347412b8ecd2352370c0628081076201fa1e9cb1b1dd1039695b82c106762cd460f8ef928560efc072823507a60f6c51f94a30b3638bc133925303ce1892717c61f04de3fdc7b48f27052e3ba21e9d2b705820cec77c84b706762cd4357846d1df2011211ac3bf067608d2072d2b7057e0cec77c942b077e0e1c40f8b9301ca20c41f083d3045e123c05f40e586763be41df838728564adc5c98b351cb20b0460f804b01ca54e471794a30a5a4fd2717d42b147d2e4e1df92b705820cec59a8c1f070e012c7cc942b143621fc2c7953910620f4a59ad4a90676170c356869302124adc1608ef91a212c6e58d8edf29fa2cd258dcb1b1dbe2e4a51fca3f1c6538960188ee09c23008ca0483509c1f084443b4e0d880a24c2366c5bd057250743664c818a06480263fc5bd1e0a0ae4ad2804d2be131f632a8c8e98730e1c5ae4bc384a600c216ac2d518fa517c6404b5d867651846e842d585aa192c6718c8085ab31fc5e182d516ba061461c4c7f98fe4b946404c39874e30e2000c44900012a061d78a809beb0994015400180020152689cdf51a2537f6807915691cf090c4734dfb8122023c132841c9bef477456d4d519f36354414d8f569bb30edc4f24dc78d264174083892885333c346a08f411f6a3f1c14c95a09b8b0bec14b94409b4f086c333446788ce018a6ccd1c91f3d2b1e8f38ac6929f4d244a742c7802e0b1a6c9c82f1eb1362e93c868f013135869b693770bad357e8ed898f2611206632688189aa714342038d3c854f270415389e49a7f102c0184d2d8aa2156482e4d298aaa153c82e43058fde) (ReplayFast.packedGroup 6 0x77c09540e7801a130c279407d8a5e3d0a024cf4300fa3d0422e80491d7200340b1807d1e82039c8f5823081cf01f47a080e71b5607f468f802d018600340e5820109ea13b405e84b5098a130c264849d1e7a3cfc03f83e30dce1dac23e8f470c52220c163804f0c4d080603e845d1e81039e03e8f41096201f47a084ed00fa3d0422e8f4280fb012475c800d02c60bfc03e80491d72079470180e71a3e059c7238f4300923ae40b1815f84023d148b08547020a2c9c2cd41439a3e033c03583d707be3cec797908f05fa3cb436295091a62177c6bb40e7a1f601f612b8f43001a058c87584d900923ae41b88e47040201f422393d71e8e0fac073854b0882057c59185f080fb0d5c0e58dab001a058c8758d1f005a3cbc03e8eef1a62467c8a8969a80fb0d5c0e58dab001a058c8758d1f005a3cbc06481431e7e0fb417c84590dba1ba4548854300f90be623185df04de104c8d188d08287012475c83711c8e08041ab81cb1b5600340b190eb1a3e3cbc064849f25d60be437586712a121dcc7a484630bbe050c3108f3d0bc645ca1b8c357039600340b190eb1a3e059c70183711e8d150e79682cd22ad0dc61b88f2f028619c47a4437188c6347c6d584d91e7a4f5c1b8963f0c420fb42f186f51e7d0dc67978dab0bbe3bbc69882f51b750d5e0248eb9001a058c17fd0391e890be6016969b0dba1ba4064807f039608c212bc04907be3ae2024c0491a3e07f60b191d31e85012602482150fcd00360068f4481cf040c2a583e481b311940c58062810307dc0fa8f3b06e2391a006d0ad01023d0400684bb09722ffc7a4400d8a66095c0408f4101b23d0c2a185471e7a391c1ab800d1a3e0ab48428eb920c607f2006c3571e7a095c34580e7018202ac05480e101be11947978eb903ea003417f8f4905f237aa1abc16323a6058c12b8d1f02ce380c07e8f6a83fb2fac747822d20e503667a18f3b014602ac05483571d72220479782fd01b236ac06f8d1f005a00e4034853304ae039c06085430a8e3cf472381fd001a1bec36b81670ef234c47018507048603f44948f3e86af08541ab8d1f01c20f821abc08106ae3d0206cc0811e82035c06c8d1f1d720d5e7a182ad8a86247479e42579e86095c23280e11e5e02047a087331e7a19c47a482f91e8d095e3b68dab01023d043998f3d1e8a039c05580a70152028c1ab8eb91102161c7a382ad04ae3cfc7bf85a10a6615ec7ba42ad9e5e3bbc15691511f45095e1f684630bbe1054b1f825708263dfc68685470a7a269a2c3c0a301563d1405487331e7a1db41ab8eb911023cbc68f8dab01ce02047a0849d093e3cfc1f685870dbe116438f82ac8b0f12747a2876d1b5602047a0849f1e7e0fb41838e8f1272161c05180ab01521ccc79e83571d72220479784b9007e3dfc2a285470d26391c31c81f9205e3d221abcdab1a3e00b40408f41042a1bcc48e87410dd61c843c080811e820304aa0857b06ae127c79f858b159d0d5e06080a71efa01fc6bc83568edb1ccc79e8f4501ce02047a080c101ae036c06c8d1f0e821db41568055005e3d1c70184630a5e213c04488b08edb1db436d491d8a66151c3978e468edb1dbc7a2873301ae036406d8f2f1a3e02047a08f3d0ce23d247a38463123a3cec3b685e31bce45cc29589691e7d24761d983e08e833ae45fe8d1e8e673d142a190ad1e891c7e2ef846308251bce024821501ce1b7c3f38d7488f315ec9d742ad9a3e34c41568eee88b3540c6b940e781ce3d0a1abce030e3e3cfa073cf451de2111c0408f4101824f5c79e80e101ae037c01f84b91e5e36ac75c8f4700d2039c37482f91e920bfc37981f303ea3d147478e4702fe1d0217cc0e11e5e00fc0408f410972037c75c80d71b5601a407386e725de3cec3b591230dd20d5c7a282f91e7e35e42bd8e5685f3038479780df1d72035c6d5806925de3cec06084591e5a0be437981f508de05fc72344598c7a36a494c8de727650d5e0408f410156127424f8f3f07da247424a84131e5a18a42ef92c51ddd039e1ab849d093e3cfc1f680e7082214bc70143579efa380c0c5846e81cf298423c85df1ddd020607480dd01c63cbc6d58d1f01ce020422c8e731dde0d5ca81408181c603746d580e91e5e030436e86e91a3e3d0c0168f470e6612747d180811dde0b3416985df180342a47964bff9e8e050c79e471f8396073c74780fb0e3d039e0718d1f01ce3ae43f3cf430fce058c0b58e0301f23daa5fec1630fce05ac2a391d71c052b3e74781cf03e60882530c4132c7e12747be8e02894b368425249af8116240426c88a08e330f740f443198912357a186c1b50a3a23da162c561002d09361329570821f2874567810f135d088e72f86e320a2267a09bc8fd0e31013e09b85df026e0c64530808b10364304207830d009e0f7c95a8e0501f61acc2058405242600ac1ed82b5049a189411190c51b82518c259422383620b14600857129d24c6a09bc31914c2022caf38405026e088c207961712620f5c359431980ee028c0588bfc8447101460b8223256a03ec702422384460f7c4684223826e08b420295e714c20b9411180bd06322ff420784ab081615e49de4bfda96a102c27a422384465192530c08b2c0a2ff4207813714c2578c1ef822d044a234415980bf090625dc652927497fb58145fe92b51c0a)))) (q (q (ReplayFast.packedGroup 6 0x190c04889eb00fe063c7e8407f93d601fc0c48fd080ff07bc51f4009805a221412085dd01060e94004802d110a090c120839d080237d497887da80fb1a6435a85f70bf900ee87580e320e2020c1d2846528924ef2017c6e31c2d00b6229846500921774206840b01060e940169071260e00ec56e8389005d00ee2ee803a8093007c0128be2807743aca24808329ea0e2402a402d88ca114c28c801f0106052c02d90e71d762114345802d0312060c07d811d10060124332803b00ab0034118403b80762b72024ca1b099a4ebc2cc8955017e0acc89c403b805e375c9499347174d00be9c583e0805b114c232814b108a1a2c75d851908c2009c085830714361c3c33283db277900364078fd0800f178487580a317110006100803b1d7200047a1817b02bd000601d8eb9001a001c7a28f43032240e40e591a900763ae46d5802d000100461cc95c4800f391c79e80111e7e001c70180491a3e00bc02a807d00fe141a03ec44727ae03647a240559a3e01f401d8eb90a663d1402a8447234e4f5a02ac03b1d7208140038e03005e004479f8f3d07c612f402480811e82033c02a86db0ede1dac6e78d7908fa19342bd95451e91020601d8eb9040a575a03fc7750ef2418c37280951a1d01f6723807d1e8212747a1845d09d901f624e80111e7e00ec75c849f1b5617cc2db81cb1d1e07e426c80071c0603bc0088f3f1e7a12f401f803b1d723d0c8248d1f27ae00bc0a1403b9e863d14778807d0076039c03f808127ad039e7a2807d01b300348214081a72a36aa01dcf4500fa001c7018049001a036468f802f0196015436e86e90076131c277849d0962088201dc049000e380c7a280d91a3e00bc06580550db61c4c12d80111e7e3bc479e84bd007e01bc03f8dab0076391c07781f5027e1df4073820b04223a3c79d83b5234100ee7a2807f1b5601c403e803b05aa3bc479e80111e7e12f41f18049000e380c06c8d1f005e032c02a86db0ede10ac352803f00de003410780e703e602040fb8e8f1e760404961886d06ee3d248b785e5005608cc36180f301ea1e7c09a40e780e2004479f84bd07c61dbc215803f00de00343be82f7017e135432b8f4881b301f4006806080ff001c70181d7000100ee7788f3d00223cfc0038e030a66151c2838e4720ca588a016c19108d500467a180071c0600446d580d901ce00040eb81d31d723a3c29d8f4480233d0c03e800d095e0044a398f40802300342578091011e0fb42088a530a42001c70182311a3e00bc0e58f43005a0ab479e80770092112406780550db61b743b786ff023603b400880ef01e21f747238e8f0bc6081c0cd81608003012401d82311a3e050479780012a123494166807e8003050479782311a3e00ec0038e03000203c474780ef1c8e01242ef81870fd60b341698c00830f01cc22393d7030e0fac73f8f430882256c961852b1a31050611880071c0600040778e4703fa0b340a0844727ae061c1f59539087905061188d1f000e380c00080f11d1e3d0401980490282127424f8f3f07da0c1c7a2403b807608c6006806108ca3d0a01dc03b03fb347c0038e03000203bc72380f11d1e03b403c80490fd6111c9eb818707d63d0c22092c307ca1ab40f78e6a800300047a1411991d210442ef847080ff0b4c8ab8f2c80770b3403c800d04ae41d49e640019e82001c7018033009200ec68f80011e7e127c0a081fd27ad000601d8d1f1e8203240038e03006601e402480d9055a3cf49eb800104621faa01dcf41000e380c024904923a63ae40bf8e4703fa3cf425c81191e7e036403b8f4101923d1426684431d1e138c01d80071c0600cc024800d00fe418437682f71e663cea08cc4b9007603240198069093e0f8c03f91d90dd61b9c38087090d921dac08c9623066e11f429a85370b721a12156c44f20b5095e68f8eef00923cbc6988ba8805b3d0c257804900fa25a42b584ad0059036603e80d925523d1206cc0d91e82039e25580e681b3095c68f80d90ad6474a12bcf3d0a66095c72385471e89095e024908520c601dc0038e03001a1cbca038eb91e763d14123886d06223d243388f2e81b325a46d5825707da3cf425c8533001a0194208849d1e86001c7018049209205fc75c8e471efa07d406c86e684af0fb426c8533000e380c22393d71e862fcc82491d30ad610446d58eb902fe12747be8e470dd61c24b1142318dba1bfc8fc42219efa36aa0efc0d10441061e9eb854b1e8505066ba80c323e1001e0038f42824f135405f40d98ede096c21480110281001e003807d88c63d1a003cf43000e01f42b8400784023cf42998f4301b2347c0038127030e05d475c8e470e5e13b47a0412780fa08c4094402d9e9a3d02003cf430a66080479e807d1a3e001c7a0802d208e3ae2016c4b11b5612ac79f8f47097a0f8ca088d1f018600b424e87710dd201fc0e581cf23823a3a003cf43000e3ae41568f44800f01241008f3d0a66421483180cf089212e47a1823100fa061c00381270ef207943728d751b55001e24e82011e7a01f4024850708523cfc003896900aa36ac36e81df0dd23a3c03f8beb0396411472342319e8603e472380fb1d1e0124118853317d61c1c374807d20f212741008f3d0af2411c0c58eb91a3e032c3978f410962445c6d5423180fa4da2100cf4303fb3bc47a241df81f6) (q (ReplayFast.packedGroup 6 0x26b4a06456f936a4504205846a8aa7101c57f8543856a4ada1f2d60507c9077e0fb81de8a771a74a6f44a58e0a129229bc111166914d64ce8eb68193032497544c5898a44d2295c5bb2af909461a082508a43003ca58415d82060572283c5c71ad513be1c387e089cf309c35340058cc2001225ac163296512be2de94d6895b1074ad341dba6d6076a164d1e7059112ae2e1863a84a3171c1284309801e0c2224fc3871f9511f62dd95e71e0e0d4419d8e1088d72b2c6e98afd08fa11642358acb15ea42bc3fa86d3075a0ebc55b8a191e0a31ec57d447d95fa11ac565803104a6010c1d3869715ca40ac00785b315f511ae57e8acb08d611640218697074e2b9497f800f15f511ae56591a5009e3602230c459182a1a5c35a87f50da611846068a59074e300c76c8b391e0a31ec609446194b2013c709445999161a5c2308c0f0d6a1fb480f8bc72a5a3224007845888c30d3416f8c8a88b30e9c61d4427884e20a20cdcc7f01321b340cd92108887122479a8df9296910f61358030885710dca748b2e885302f42494411853600021f6cf7128e90f960cd8c7e8783101460b43b5a6560bca1c0c65525ed0dde327854086eb097458b43138626283219bc3af13410c4e12e89b4860f15bc183840913fa0cdc189856901ea3b8c1d389e50f5a407c50383751422281c00789ed0b361d6435f43759dc61eb480f92c086e30eb44e04337881215bc183831306e227947678a0b066e28442b48a072a1e5494aab84730346362c15643718ade046a19bc56f060e18a419b847324b21024163435d802e27041d489e4866f0c1c2b786290ad2281c6f286a126f616cc2068a0c86270c1c2b782ca860f10341898409060e010a189d2f90ade10244fc43078d721fb480f85690ade4be44fb92c113f6003c2b792f906b9046e1d380f593a20c4c4e880f5139612741839141138903d608d89b701ea4ba4216411b859a046a07ad0af06ae270c1b889c901ea0cda1b8d0af0fda407c3f787a32832504c400864b139a0e3c761922481eb42bc3f6901f01e904d684d909f0a06137427389931135046e4e88697136e04d44e889b70086003c08d4357801e010a19bc0b7138d0c4e97c89c6860f102c4e342ff92f6432c17742f98a1e49fa17bc0212c950b4e13d8c3282bb0d8c0ae42cb93420ebc4e842c7a7762842072ce9f01ca3b5a15dc3b713a50ab64e083ad13a10a76ab18c6a84b702bc058866e84b32b74589842315f9095ea6588570bd902064d18080847b0f4c788423785de0ad401542318c020e8a114c2b1155d08863278236840339540c241fda77e578a0f9ce45053a396a0ebc9cf0035066e2de809904ca586c248802a83230ac41e083a0831f0efc2028ce8830f13f41824183861a0114515415f87664f0a0a1c64f2a29050607d81e3024904de13d8000826b10b415d89a482370ea44e140f593a250643258f3528262732079cd4905363e3a077d62d1a9103a61a9829e81cf572c67a95350b21038e5688259165503661fe8500810326fc4e58255136101fe7208d1502d23aba006c00d00fe00041a68007088e351c06c80e31b9202047bd400d800e01fc004800d167e1abc5c48195218e099c47e905d070255fc2a9917508e1038e03f83a500120034120822881b3036403f80072a120034357800901c600a412282432bce417409b957f2a72154c18891f301d211c2071c07f074a003411440d980fe0034357871d0701003603f8001069a001c299807300ea019c03880771b92351c7bd8fbf1d3e030c180800d01b239947e881f901ee399a040d1b11ae50036003807f074a020400080d9001a152c7e540d9816202bc03f83a50cd9020603b9605016201d443d89812a120c4c71c407f8012001c2998447047e01fc2f1843725720d3466f808100e601d403880771b92351c7bd8fbf1f763a7c0618dcf097a1dd43b99063274e39941ba8fb3012b07ecb57408180fe16ec004823f257253d4442407f80123a5c99180af047e08a201dc3ad15b50026205801b24a600ec75b8add00122b1403f91ed0a2a006c11e81b727b901fe5848b1f276a23c403ec7d100ab1e2c3e7403b9d6e00ea024cce7275100ee01d92530816006c4f5403b800e00ec68e802d1b42554a01dc40b0036494c00480072a720c4c23f8d371d624adc3ed402d9f56359414e8f2a8013102c00d802d24a6001caf385e1110a16bc2dd8add22f6002403c803b05de51546bd82cb163e2c249da864d12ea18c201dc079054a0b9c68e8b1f161255543e8878b292d0026af385e10b7645ec00d8add24a60bd41798323054a0b2c58f8b092aaa19343e587d709c619da003c0090816006c003802d80ea01c4179807100ea4cdc00588a4800f0024016845308ca001c0be93e70bc1001e016846508a600241c48049000d00b6004802d0ada17842298ddf171100b601680090bc250a46d08c19052100b6004840b0036494c1d290eb15ba02a4055866908a60152004c083074a00ec2b68453001202bc05893510cda212c421802d21ce054446c402d8ff23be4aa3869106661a2c1d98563025e015436888f480131774200840b007600b404183a5110a37d400482410c8615b402d845300fe020c8fd807d0aca05f402a407d848202042cb8b6100f9020634c86b50fea1b4c120824300fa179ca49907680ff) (ReplayFast.packedGroup 6 0xcfc49480250d1e0cf419f802d024e1abc28686410c8e01d4015852f07d60ffc87389850ac604940ab8d6f010a4c4434786410c8e35bc17284d5067613b48a1920f00c603aa093c09f0c8e01d4547409f80ee2822040c6431d5a191a016c025067e0cf419d868f0a1a00b404e935300560ffc49483eb0c82191c6b882b3164a020458d892b003a0b9c04f81e9044a049c1ee88cb13064054698861d08d613947e2409f867e0cec217942521890206012833d067e00b49a9802b0676100c0188a74805b00943479643004a0cf419f81c704d500969c385bd0b964fcc357850d004a00b41ed83d5129e45ec1be402d8a1a212c0234025a7e614349c381550b7a172c3578025070a463c8bd402587a21fca004c09714ee082c00485a1067e055494286af070a0f6c04b8a77037e472419f86af0bfa2504012840f22765152012c0251f3d002604b8a77041600240aa833f0d5e0d3429980ab0b2e135426884c7038a056c1c583bf1e3613bc236857920d2019498c8ea302ca0f6c02b8587005a3f5c6898cf1061607dc1de87630e12501c0e9401f88a6119442240098102118c13680090d5e14640aa9237013e09b404b919b04fa29dc0df8597041600941678b470506007c1478b3e859f055419f80250d5e02a41e283850a720a2c187859f1d5617f2141ca770b2e082c0aa833f004a1abc5a3801f051e029200fca77037e17f400f802501120ee4b0b427d8d5e14640aa92370102118c232826d089e15b404b8a7704160cfc0e283bf1e364adc236800f070a0c54b5485a10c1e41a42d7816507b6161c0168de50d721fbc9c4899a84db009432f826a8103027c04b8a770d5e14640aa92370416007c012884526c2145c226845308a211b478c858b01020f145a3827d0cbe00948cd91bf04d909f61e28155004a0a3c59f8387079a0f3c68e8cef0b0d020604b8a770d5e14640aa923726c211b478c858b108a1144229844d067e00941a690bd070a0a3c99880a927920c3c677858705063a8c2cf8dff010209f2141c027003e00943f88008813f025c53b86af0a32055491b820b0ad225040ad40978506009404b82cf013e04b2167c28302aa0b3c28c9361012e04b420480310d5e11b453a42cf8506025c77e4283812e43e41418097025a0b3c01389ef067e4c6420942cf804a103c1354283812e009c14184152c7e05543578845059e18ec28c833f0c1a0e141e781550d5e0cfc4228519059e18341c285f100c618ec1e68d1d1a4e161a31dc519067e183459f42838a32055419f80270d5e18ec5198b3f0ffe0a0a31dc09702aa0cfc357812d220a103c74692e6812f009c00f80251a42025c9f8863b220a193231dc519067e009431d4097812e195c32fc5dd29e9195e012826b012f15b41c380968c9b146419f93f10dfa27ba31dc7ff2b75025e19f8155167e009c012801f1a421abc4228fd309a2197cadd8437012d18e65bc85dd096d18c61d3834b069e044c09a462194e6005a300c40111fa10dc30d85bb0a0e0d4228bc433108a145c2b145f78d564852093c205024d17ce485839e8bcf11fc758802c8643199419045e5825a46a48b595e28b8f11d407a459f85de1b3a2cec25d06961d443a987bf0f2913c61d9859c88eb0e9c09a442b84fe161a1c1d44909e10d9e1d783a714e10c0e28193d284730e1c5b542318a1e294c2ca41f381621b6437b41d383e633f20e7c5bd0c862e6ca248bba81e306dc11840c3a5f610b2019cfcb0a660d34039807500e201dc7548f831bb600cc740836906ce3d9c7ef9551047207ec0618e2b01e2074c1c181a70c52402c38b872d04b6178c71d40c39f9614cc0198e8106c601d47c1836906ce0c0c039955102a201c46ed801f00420d340618129270e177413540c39ece3c8c7b79111259d00ce0388ddb00ea3e0c0398ea9003e3f2c1a693a701ee1c1c38a80331c56030c1b28fdf23d2072c0e790571dd5030e0398ea9274e1c3486c87070dd2444c0fc80f700ee3fe40388ddb00ea3e0c051806700423d9c18090d11ede099c8dc82cd1aba0aac06187d308ea446a019c34d00e63aa49d3870d21b21c1c37480f700ee3fe40388ddb00ea3e0c7e581d300661fa48b190012aa20d947b38f971c760f8c2f1859f1fd504d64f285e50bce17cc325865513c2170c2fb86ad0856276409a89dd282a415419e843c8857171c3f7878f085641ec4ed413593ca171c2fb834d0be6196c3f787a3085604d44ed45f793ca179402189de8be7338c4f245e78b8e1fb480f89e52a5a278a2f2c5e50b8e1fbc3c7842b13b6103483d89d88bcb015c4f2842b11aa276a215c42b13ae02dc2e3d0af13c910ae4f2842b25ca278a215c42b13be16f42e389d913ca42bc0c38a2b13b9171e215840f13bd10ae39c89e501ea42bc3f785c713ae1cfc4ec89e5008642bc3fb87b50fea1b4c41184e3098253c4a89864b00ae10ac4f045c793ca42bc3f786970b8e10243ad80568b8f03d43dd89d90b0e09749b194388b730e3c2c045b7875e266202bc0f513ea015c4f985b708b20e9c1ab89d48b6f0e9c4ea805713e60eb41d789b91e0a265202bc0f513ea015c22c85b3240e09742c3405793ea0eb44dc8057009e54a44f34111876e4252087c10f0222044c50a45878ade26c407a83a7135226d41ab80430d7226cc95b87ef054a2cc22b7c9b50ade))) (q (ReplayFast.packedGroup 6 0x236c04b91ad078657fc77c40238a1a427402f81210046100c20383eb1ebe1a2c35594510be618742b284c7024d072683e864f0cf620aa032c0090a1a1aac4448345048643fa02fc05f00ca035c0f540b5816a078c0908073001214340e486ab0db222240e9834504860ed20e9c0730d564274472852f242907260a880b5005a14bc82780b50a5e01cc016934d2399054684e80090711049e6ea8150816b143405a83eb080e100c013802d0a62427400495cb024e13fc87a820b191a06dc2d0815b817a4ea40f94127805a02d420184ed213a101c004815109ca049a0abd04900ca035c0f7415188b20b7c63e843f05020fc205ac02d0a1a14c484e80092b9601cc0a8815702b6104c27680b504ca37d42ef85dd020e018c1c488890a7e0a440b4d3b92a1211aa05ac2f505de078491c80b482b742740168009065e43ac209838909da0f7c1ea81ef19d60bac09a8f4d00360aec7d64157a56a0f7c045804f0ed1054603981b302a2022c95a8a8f07be032a0a8c1571e0a05420abc1b300e600b4209802b1bea0ad4310815587aa0bba0a8c02d0825052e82e85cb2b01049e31383891f8900b6004802d243e1034016856900120e2430f8fca8197457417a40a58052172c052402d805a0ffc2049023023e12ac0658e350056034603a8080819700b41ff909d08120adc87b86470102123c57c86ab104d029615b8080805b427420480a5006229d42b4909d08120294018802d07fe103428680092a8e236c4b788e519d2514c15282b526c2280456e836b0cca27ac30f94871eda0b4c58f40a5805a0ffc20680a5234625ba052d09d001210340658a74812f00ac472922a805b42742b48409001200b490580d1014a446404b40a581a2408c20688e307fe427420480a51a4103462b4802d24160ffc28680d10d5617bc5ab905d029638d482f85a081a30344206861e81a3408c2b4802d24160ffc206850d213a102408f894f0d1609ac9a4824101a2016c6de805d0aca4b2c093831105e1049e00483cb017e48742ff40d1881a14342b4802d023e4d244a7868b07a210242388d4f01a215940cf918d10e90346206826b0482047c2b4802d241610240048d2d17f246346ab40cb80861c92016c02d08a210342b49349019634a480440cb8a1a301a016d3530012102484e8433005a025c5338409213a029615a9454812f4334959808f10ee0bb2016c409006210cc21b95b508a61144a4c83ff0ad200241018211041a496445e81990bfe27ac2f38df6804b032c0688d3a80130024052802d0d5e143482e93491d463442004c025001214340a880970bde1abc01680a5024e0e1c2184097812e002405291c31d4234ca04bc0090ad605442868409012e14c2093d55b0d2500260049023004a049c052802d270e556c004856908121abc286871b165e4cac95b815521aa23846b1939b0b2e4f120aac50d0d5e009409380a5005a4e1caad80090e362cbc99592b7049642442b48409166e05541c2856313760f1cae484332285055601286af001210240168b370a1a049c05293872ab61c6c597932b256e092c0ab81c91d26017430f81550866255405f83c506410556204803102d1049e00485690a1a4d840aa802d26a64e0a004c15b03a6049c01680250a1a018c0ed80090062471c21f81e509da0da47e241e589da389c6ac8e7b200e059c6f2400983a6076c144815b005a00942019353005605540f2815306ca022c004860483cb00b4012928507aa0d6c17741db83a600b4357850d26a6076c59f88aa83b74d4c35783d1230622aa008c6af02aa29dc008838483a7029401680250d5e14340e98403270e1734995824b05de0f6c1ea804a83a7029401680250d5e52e49c341c58a5e37520b4c66515ba27ac6f9847f1c49049e0938097a6a600b4357850d0a5e158c4dd83eb2b6614349c3938311ae025a093d353014a00b4357850d02aa45bc209802b2656206c093415b814a189a0a9c3db05e902960ad9353014a05540e340a5805a4e1c0ad81530b8214343ff86af22f602920adc02d0bba4e1a0a9c40d0d5e00b428687ff0fe605549c385c10b7e009431281530a5634d49ac8e951286096c7ce4127812e0492019c665200d00b6016833f067a0094494803300e200ac0e3840307d60ffc6b893bf0a66291c01884ed0c4e049c21f836306c20d7c6ac8ff51fb23f9c7738e7b1ec2032c03784bd02d24402093c4ed0c4e4ee409380ea80670cf419f815b0056009419d8033148e585a0adc033004a0cec19e833f038a00b4750815b267e0494811415ba6b202b4328403382b60cfc19e833b004a071cb0b85df00650716547840f2692585a0adc33d06760094b0b815b081e100c9a488fc82b70cf419f892906761a3c357802d0a5e07bc6ce80252c2e094c0ad81c71b22212c1d38323124e5324490415b867629d419d872520524382093c96b2c92353480a40eb8c3a37c2016c02d11fa0f7c425402d867a0cec01280231a660f7c0168403279236d4602402d87ae0f7c19e80231a660f7419d80250a1a2cbc116802d0a62100c20383eb01d636641bd40eb80ca0cfc19e833b06e6151c0ed801d1f3e13b41748f550062500421f8298805b0f741ef821d067a0f5c19d80250d5e14340f2920f05e2452c8e480bd06f60fac01685471166450a016c50d0a5e1572012c025067a) (q (ReplayFast.packedGroup 6 0xebc1d389c1134204d40a8c2b9126a4224129806f16962b72037c2b91e0101b62e1804c80d733fc5b187af24b500e601e8039054101a61f2860a80cf054435c818f0fde076c0f2815100861fb480f87870eba019c0378069033623bc4bc869d00d6246c15c81f300da0ecc4a3808b248e24fa036c6bd2542078a035c06b00da48f20f9c855075e23320f1c64b272224da0cdc1db0fde07943f6901f0f0e019c0f9864b033610b44548111115e1b3463f961b117237d40f184011169066e0f9821b03b61fbc0f2878700de01a41d3819b009e083478292471289066e76d949100ce066a101c2b90d9a073a0f9c21b03b61fbc0f2875d03e6080a10dc7ef03ca1fd43e385af0b7a16ec47c89370caa4d6c43e420380d601b421688a91eca48f445741f38fde1e1c0378069074e491c10183af03e5080e027820d24ae25120f9c8591eca21220edc7ef03b607963e5806d00de49da0edc1db2652227a0edc1510086076c44c87ef0f4601ac03781e50b0222520f2c7ed203e1fbc3c381e5249a223a0f2d28102a1076e1d6815100861fbc46688a910ca16f43d1874302a201ac037853b03e6192c12986410036327c24488bf2476231a0c7c7ef0f96063c92581db075a07941d488ae83cb003c21641db8fde1f2c0c7924b0f4601ac03781e50406076c00794a312da48ec4a9802312b9076e3f7818f0f96492c0a887a30f0e019c035806f00d2076c10d83a7043a008c4898585248e245c0c18906843b0e9c947890c84371fbc3e5818f2496076c10d928f117d086e3f787ed203e1fd436987a30f0e01ac03780690046230c2c292472826231c45c8443126d080e3f7818f0f96492c420800f291d07960a8889f06ae222c1d38886831f080c0f2818f0fde079421687ed203e1e8c3c3815100d601bc03492470b0222e494088c6831f1fbc101821b001e0eb444f800f0f461e1c035806f00d2491c2c08945031e25b210dc3a70e8621bc10d888b04aa07ca10dc3a70f0e08341d78848841b013c9268906840723341d3891b001e07944bc41f380d201b417141e582a201bc03691cf215d078e0378069094507864ac8f9c83b7204c48f41d3891e09e481e82f082d312ac04c4159a22a055e15c8a4482a32374037806b02a225c40ac895724761ea44058157106a074c49281db12c613bc47f86a30d76192c85383b302d2589c95d898a83b70544037806b12e205644ab923b0f4a1e4483d41d3874e23720acc8dd02b205440ab883511ba25c4035806f0b020e9c49287a910161e9c3e4806d213a258c16883ad282649dc32588a3126e06144c5415782a225c4033806b00de01a403688dd02ae085410d885d0b021e9c3d487890f92202c1d38925249a0eb4a0992771292228c49b898b0116061415c8947072636e20abc15112e223740e9895700de055c993896283a7044c932415782ae23720acc3af10b9055e1d7885d004605a20a8c8dd02ae074c4c5815110ba005ca5188ff0d4606dc035806f00d201b4327815925aa25241d9808b034a0e8413c8d9683a723740a8885d00ce074ca2e81b7075a228c472927883a7055c46e4169875a228a0acc06f00d201b4941924682af0e9c4924151875e23720a5c5130a1e1444052802a824f049c01882cd0b9e09ba093c043075a049c85787ed203e0b342fe9419001e2a4a093c043075a049c166814507521a5c3ad84091759049e02183b1059a173c09383ad215e1fbc2fe87bb001e199c061412780860b340a290af0fde4a3c1a740eb878a24ca05ac07500ee02bc058964480cb58146fa94d10055017e052826a8047017c35580b5004607b4045802d213a1434298815703d24d9c0e5800902a203ac2dd84ed1aa60f7c44483d700ca040c093843f08363eb46ec89d2824f14cc00d82e90bbe351c70c83911d3e4b5c73240eb816a008c0f48225005a017c35581ed01164274004841319f208c41f5815921ea44a4313842480bf42740048389016a008c0f6808b005a4274286853102ae07a4004805f09da1894af383df05225424235858709ca4ee42a5841a80bf008c286802d016a07b4045841307d6017c84e853102ae13b4a0580ea80bf1434011802d016a07b404584af235e4274298815703d200241ee84ed00be24d431294e727c5017e0168023016a07b404584ed03d20f741ef850d095e46bc84e853102ae002417486470c86294c46085df02d1008e84e800900460e240e94023801214bc011805f024212ac09386ab02962dcc6bf89aa83a700b4297904f001214bc011805f024e473413294e68297002428686ab27e6052c1a2405f804614bc016909d016a017c00481d308062dcc20383eb0d5620b430e84ed1ba9074e004852f0046049c05a8e930a1a048484e802d0056074c3fe8d2326564dc4646938f2932579c00d82ef098a10fc1c483d51f7a3ddc7d6838d0539074e35580b5024200242978023024e00ac01681db02de074a0edc6ab016a0484004852f0046049c015802d03b608940e9ce0503a5076e05a8121001214bc01181270056076c99693970116255406541db8d56143409080090a5e008c093802b005a078481b855f03b5078605a8121001214bc011812700563a4c01690592086076ea5a81d3a69a470a093c50d015a4d6499d87f90d5655aa011c50d0a5e048405a909d005a002474988eb0046) (ReplayFast.packedGroup 6 0xaee19d91c71ba10ab6272846a83c3078493a423d84de08f2087c12d0b0e043c66e42a7a38a078a150c05b07110a7607093b8810b029c9b58955010a032c20e4299815a02c42d1428f975609ec56d428b88c22e72141c28b0d721fb480f8283179213940a1928108590a2e35c87f70f6a0a02141c6b90fee1ed420582819dc62f5a0efc40715fd06865f48add034232f41d68b8303be139c35b83af0fee2a643da804f1dc632620efc3ad17061ae41d787f515321b4c0278c99074e315c0078c7b1985068656e8be900861ae43f787bb162209741d392fb18ae003c66140cf82ce16ec19d91e7096e033a03dc07b0779062e0c58d5c82bb07dc17e81df0e46025209fc13f0b761ab419d869302ba06848f381f982ce21a20d0c13f0d5a03220aec6ad027e033c064c0c90a41033e35685bb027e479c19d816706aa00640ae80ce82cf09942ba415d809e0cec35c815d075e2a342848a9682bb1a6c19d86930d721fb480f86bf07660e7c0848d9a819f1ab409f833b019e481209fc019074e00640ae8167027e1ae43fb804f075a0d3ca388b4c82cf04fc00c86b90fee0e9c97c8c4128e2310a0aec13f0d721fdc8be947114d504fe09f85fd00320e9c0ae86b90fde1e8cb02840f122a24849ba8fef1211057664f8265231504fe067813f009e327c13280190d720e9c3fa86d32316241448482f709c20c8c33c413f827e033c2dd8c9f0d5a51e482d88210c7a101c5ca840f010104fe00c86b9074e1fb480f83ad169a4b045aa40cf881a033c69f803f00321ab409f80c986760e1c00783bf019104fe35c87ef0e9e094c1d3878f070e18c409a868329a60d3a067c0190d721fbc1d3878f081a033c8f3891520f6243a067c61b0d5a14d42dd84011a7e09942068019074e00fc67381950636414c6f08109070e52a409a857325c5006600c840d2b6e103c00cc0cf081615c435c87f70f6a1fb480f813f0b52085400c904107c20ecc81a8fc12262530a00cc6b90fee1ed4067840b0b52085409f85710b761ab400c819f0d5a16ec067840b0ae204fc00c8d43034204343f2804f028a05747e0941b1f121cec2088ab482bb530c27286d51781006607a815d0032083c7e4415d82ce586209fc5bb019e102c1c3806301ea15c4356813f02ba0f746778167a7b604a20aec387081616ec3568de106d2057400c96a712b61bf405d94a925da58442e288330a3d04fe1c380f50d721fdc2b887b5009e472c031813f07ba12d400c96a723d638a43b09531021d04fe6f092a719dd04169608c7b17a1033e35c87f70f6a1fd4369810517a2033c52d41059dc6507c5e740cf8b5a2f42064d46d1ba101ee3b3807a80cf019cb2e40a180ce359a04ac067014101ee03386f880e3019c3a2404999d6065c03e403f9d6e22342dd861b050257ac04180491f76141c141803f08e10126140861b0092494a01fc61b0106351c22e8fc5007e3efc2678a78807f033c25c861b001a00fc22385e31b9e0f8c3b887750ee61dfc374906300e20cec38e8d8706de01cc7bd8fb3012a3a7a038c40d0c3616ec35686fd020a22146cd80710af6372423d8d9500f60322082c34d01da041408493db1cca3a7c70c81f902ce04fa024c61b0b7657ac0418d470516141c20584470d5a581472584010e3a01244428355020a04249ed84930102399474f8e192b1e45640b382cd1bda3722140c61b05010a0e30d8def0503113c7e5427d8e7e30da136c577001215e212dd4490cca329426496b92239095e12e859d0d021a0c2ea87c10a4d03f64a08da501fa24a2125d39115b908ee13d825684633e1c5e5421da26e15f210dcb7d157908365f883af154107d622583a7075a2d3a0f9c327228e405a0f2cdb30de20b5c77f418b9f4e0a6c7b3417f87e60fec30c40e180c63f2c03080df1dae03849ca817f1cca07d40c58f8d1b920b3416e937322ae3c420f1c6ab27b1076e2b98e16800f46a403190eb20e2028c06581db000e078c63694ac83c710342f241dba352076c838915e83b746a417a832f21d5062e0b1939503163724982841f1c31033633291bd063e283c88c4059aa1200047c682fb1f1a351c066832b220e01620cdc6a90bc1063e5878ada826f30a409b8b128237193c558407d81ea063c03e811b0336143c1d783a7134204d47678939195d066e0c78a11023627f4a918a0a823703d419b811b141a063c6f28a11135e005c60482a70f85046e0c782cb009e0d7203ec0f5066e0ab403e8473031e066c02782c71af6046c09a81b7148206920cdc07d08e628140c78a11106e28340cd94b50d6608940ed82a50c5a234411d832d09d227d20edc19b00fa11cc3598215141a52d426c818f14221b8487285aa833701f4239818f2a1e0b1c08d8135195e06dc92e8f310a2a0644aec96a90ae642c203ec19b055a03d419b80f5031e2844152858703b62834027807c83b748fc4bf940480fb063c50882a513fa076c03e863483b7063c6f2419b81ea066c18982ad0336094c17982ef00f20c8c165804f13fa491c3c587df1e29066e15680f503360cdc0c78a11009e03d41d38135256e274c0ed83232a1e37943518b671f2a0ecc27d8a0a83b74adc4e9804f13fa063c17880790d46379492392af0f09066e0c78a11141a379447d418f81ea11d407a8337031e283407a8f0506e1063e07a8837075a))))) (q (q (q (ReplayFast.packedGroup 6 0x498a187c0b302a2010c35c87f70f6a170c1878ce30c963b8c87b864117a6121c80e430f816605445c08bdc85b302cc2fd815084e302cc0a880430d721fdc3da87ef0f96006400791e7256e52a415282b5056206cc0d786e1155e3b8c65041f38166054435c87ef0f762fc4a0283a7199e0d5c62e415182a20c4419081f3001e2ed20f9c31d05b20c3c05990af03e61fd459e8adf0da6135c2058c1a83e70c8418e82d903e610345ee41f386560c8416c80b3063a34fc129830f066e507c5f38b2d17e207cc13883a4866f0c84569432b86422b4c16c80b30caa0c84187869729be2cb2190c3ad05b20c74187832109c6102c5b64321a81a02ca18ec0b3062b4504009431186220b62189d0c70b7a020498484291abd0c461d3830f1bc5054616c8151061f0064027830f24c60e9c059830f215e1fb480f87f50da60064027801b04ca1a5c1888c45127a328494890970766079c6374311a5f202ca187c0b30032013c78290af061e0e9c2d68c44861f006402785ad17a50bfe56983a715d50b665c382ff18b602cc34b86b50fda407c16c80b32a5a332a16cc0b312ca006415c908900de332416c901b07010bfe1d38bee85bb407ca1742d9805202cc00c83570a0233240fac3b328ad054600c801703e902ce5fa80b3199a0dd416e8ca3016633345fa83a718be054466984e3114d054600c82d9016633344b9815085db41ec94b8d8481670b6400c8cfb1e0a334c16e8ca309c6425c05987de85c7186c23e42dd85ba333400c804f05b10b7616e87bb1b06317c17185d10bae16bc12995972b4a2e32171cd8318be006413e8cd285bb33ec3eb801905ba0b8c04582d885c70bb400c8973120212cc66982e312ee0bfc15f82e9017d0bfe176890119a625dc25982e3090e25cc5b042f78cc6190a171c4db171a006417b8b1d04960b8a17bd08d03664e82176c4d92066425c339881119a6192c9128adc85d30894a37424b8c96195412542dd80321f5c2e7897305ba2e3400b90a9137a23941d181b31a72192c171d517162d0b764b98019011626bc66982b921de26f419188e50cea49e432585c885a7138400942cb965a049c5f742c98816004a106c40d0025006651882cb041a00641d78bf505922fbc16982d5a5ca10b2169c8c905721b34052961b27c10b262e782cb041a0b241bc4019954a006452f885305960834518869d06f22a7c9728aa31eca1b342de864b1506253435a84010fea0fa40094019859608340078aa3154a006416442cb874e51a2164c2c9149a2a7c1ab8aa30d2e16cc8ca8a1e85931ae43f787cb075e2fbc1ab92b7085a0a94370420d94da0ebc5da401994621ae43f6901f0fde1f2c19d91e7257e006410682c9019d0066518826500320ebc55085bb06a204fa00ccbf10b760d4400c428ba722170ca5b427d935e005a110c64f18d5085615995d305e1080e1d981a32b2507f605a8f05040502de05a820280af1a7c327822127f24c4a009c01305a61a5c17182dd00ae11640278f050d6a1fdc3da95ad074e02dc61a405785ba0b4c1ab86b90fde015c0fe83a704f907f61698c8700af004c171802305aa0b4c34b82dd03fa22dc794805720fe0e3c9228bc5030655620fec3a700af0b8c01182d505a61a5c16e8ce31e5241fc32583b3102a43dcb138215120a3884027961d160a203495a401385a61a5c17182dd103a0d5c22c96050b7a0a2c1d6801316be42bc83f8801030e138c1d98b5b150a2d62009c2e305ba0b4c40e835708b216f4b028561036e5174167954d0026140401584ad0596047407c85f907ae0f44090854500ae07f413f428b85c6207416e82d3215e1fdc3da828b0ac23b8c5df428b85c6207416e82d306ae116485787f70f6a1fb480f85bd2c0a003c1458bc5214e061c1d995ad150a2f02171c2d305ba28bc532835708b20b7e9788f6485bb0b7c63882d305be299416e8043256e0a9435c8b310fdd0b7e16982dd0d721fbc3dd938105a61a5c16e80430d7210b41d383ad187a2d94a51833b1906097c16a802309de31e485f805685bb0b4c22c82dd05be10b41d78a7f009e4be463942dfa5ca0b4a16ec77710390b5e32787cd100e2dda169cbcd1502531461f82d708b20b746488017135e531461f82dd002e324416b8c752a4632141698ecf08310b7616b8459298a30fc5e6893b02a2553a16bd4c5187e2f3416b8c911e0a553a16bd4c5187e18a400b804f05ba0b5ca628c3f0c52005c1698f13172e3cc216ed4c5187e1f2440482d7294650bc60a42d798ea548c642415782ae170c88a42d3979a0b4c2cb8599150206dc0c88e93168d0b4e16a82d306821a3c3458691127621440db8caf03223a4c1238e05087e0b2c1bb8c9085a736dc5e68851036e49e4a1b84f905ba145416b82d3009e2a0216ed5dd1922193c16a86a10d7620143e5880709f20b7456e85b52aaa540415292b718290b76648864f05aa1a8435d88090da61a44346868905ba1bdc33a832305be0e7c2c4859a85bf0efc17f42dd8d2218da16bc45905ae341c56e42d78a2a153c2a8869112760b7426a82d705be5774aa786910d1a28b216fcebf0cd6455418e839d205a20b216ec68d0c4e527216bc69105ae143420c42d7aa8a36dca6742d3990a522c9bc8c9081eb16dc07a42cf868239d2165d45d11ca0d52034c6cd00d10b1e3ed8017147d) (q (ReplayFast.packedGroup 6 0x192c8128f35244a038c00c8473202106ee021862304c2003c7a986b90fda407c4b093908357163c00c41a99b5e00620ced4a514a905a6619952318410546ac58cc6828f36240a88bfb0e4e0b845fd816900fa00640ce8023028e32cc08990ab035254ca0b4cbfb0e4e05a40ce84ef185e006484e822b196613f400b8cd900320daca178e05100a068c89e4169803206742ab909d196613f411584ef185e1a8c0b982e10572092c35d8169100a11cc9e0419d85c205440ce8cd917f6330400c836b0e4e25f404582e9027a193c7ca801305a211cc0d1819116b906765fd8cc1001e30bc19a815100320ae4350819d0c96191423992570b5e32020cec5031afa0b4440281a30f46284c6c5415197f61c9c170819d1b12022c0db8ba31c0a05441158a0c833f06dc9368caf032e06447498247262d06760cf819d18c906a65fd872717f625f4a638935032e017a0cfc3a717f5067665384e312fa06dc0cb8cd906ee33043c184730391065e0db82b907424224324890a82a325f40a3808b00320ba40db81911d26381405f83d7090206920a3ccb30a6e01ac555413d89ca0dda07ed1e7067607e437e40ed81160ba41ce89470c4208a2073c67127a10396204801281bf044c5ea40cd8f3629a40898a4281870d844b540b387b60dfa04dc18700310236089808387ce4662030c4e50025014e2768013053a3f2c7788fcc807310b41d7945f155900be2de8d93229a0062006c019007216f4006864324a602342008241005e339498580610c82123c206960507c24eb4041858b040a3dfc4918dcb01364c2405f8e9300a5026e92985bd1bfa190a041c5bd0c82123c321925308020904672930b07c24eb4b02831b28ee12b45cf8083201e099a041c5bd0c86494c985840d0c06014e11780df01c900beb02808d24a616f400686430482221418d8641091e10342008061062e026c98483d722f2014ca3b84ad1fda48e408091d1230a15cc0f0802e80a7084402980828137494c2de800d0c8607f48ab4053a30a168a006c00d0b7a46f4ab680e70186014a006d449011a103420080610b7a494c5bd80b3089e114cb7484d30a2a21fc81e886b2a1225bc00685911bf6371c0e9855b2b8e026c094920f033d026eb0c819d0b0d003620096e9001a114c22785bd24a6581469486cb0aaa22149ed809b2c3215ba059c08d00c202cc06680e7891e13542c940cd8b7a100446d925316f6512481e886b09e60f84066822b039e17f2066c40d24a658142de90eb1e0654242b992950a8e14f42a2888527b63a2a059c0c3011a018405940c3a4a6581434486910a3a1634126958e8167494c2de8b7b28921004b028053091e18f46e38e4d0cda40f45b084f30d1637ec05c821507c2483cae381c104563c0c32e91d32a123a2a046c06109da16f48d780ec810758140668211219a403c05f40618b7a494cb028489171e0134120831b295649ca01cc5bd2c0a006401c80b32bce0c6c0308405000a12245c7804d078249cc4c880c300b6078c7f040618166043cb0285bd2bce0c6c9298083004e41e4030808d0b1e164424790671b8d02368ea8ef106a2008c07e4061816658142de95e70636494c04180271322016c83c86131ca6078c33084ed011a004c2d190ad041e420403081c4811b58142de80b32bce0c6c929810f010641e4013899100b6184c33193d90b1e16447f688cf03760404897944d09fe08bc07340838636004c0158929011a0fac09e95eb0106503a09ed1871c223f82087c46907c902ce2de8baf05f202cc20382af00b6563c89695d507ee13b4076c29d0025039e1f084ff2082065a059c5bd24a60be44a8898f24ea476c2c7859528f21984727839b0d5618da01cc03f0802103400c92532c0a016c1d28039086a113c22684530166090418d802b01863d6c07394770c6e4c2c9de40e7a58606fc07d81b526160674072d509021d030e31e83f7020e1652059c019007e016c01c8453089e10d41d284010816103422382730cc6181c8ed80190b7a494cb0280b301ce030c3498dc720ba23941a2947727b63dfc6a18e9b03b606a476940c3a3b616f4348836d1f4a58642e340b38b7a494cb02809b0d221474126959d0fca43c4496931a81371a4c82e88e5068a239c8a7405b894a544201cc03f1ca6494c1a387ff08161034b0286130cc2198c01c80b3206a52b40b1805b1196089c04d83e104622f64363819501da051c7e08e611f6e04f47d78f7912ce12e40d5409b813608242c840b388e24c74a849521275a39b498d842a8073184c01f9253068e394c3ff866100723f3401f8e5324a60d1c3ff840d0ae6058c309827908ca198c33084470b16168c04d8f7f041e08c45e582cd17b23ecc00080b319ee34046978d0b22ca3382059cdc901ca1faa01ccfe10b1d00d600982a709da4714a2c40198166517c01a821b0166054400c8039162a0d5c17f40358166054434b801903e6030c01a8039108e10b201cc6b90fde1eec97d89af178500d605981510b9e189c06186970032093c1ab82cd0d721fd436987370d2e00c4860849d01160c8c1ed83df1b924e4c33a8ed500723c4401a81f10cb61ca20f9c0b302a207cc13880c385961ae43f787bb15864beca8680c2859702cc0a885cf06ae049c5b482ca84e309c416c88c9074e246216cc15100320b64187842d135e) (ReplayFast.packedGroup 6 0x292a025d2b726620efc04d8095070e012c1bd80d125620f840bd904d2b7d0346068803081cf00fc046d2e521c100fe35c87f50da6026c04a803f070e06840a681430136025401f83870342053435c87ef069e0234129801b0fea1b4c3e3878f04aa0d241d3914d01ce1b545a680190b7606ec9c2408d8d721fbc3fa86d302860e9c0468134828710b40a18c7b09ca0b24329414d83421ae43fa86d30fde013c00d82530b8e069409f81a7085a053445d90970c0255620a6c6d30ef613046cf864b0299069e1d3808d188231ec62841a58d721fbc3fa86d3034a023416a41a1802e528c19d92b729523be402780cf00320ad40d98f7306761ae43f6901f0fea1b4c3f787cb04be06848db8e31193500fe01f81a70136005c19d92b70a860efc60f8235009e20c4172801a807f026c01f8314837758ec5bc809a834f338c54986550c9e0e9c63341a5996a19cc972951a81cf1e3c1a785250cfe19f48fd838125ca1954339842d01ce46620a6c7b10025052e1d78a92819f03f4067413b88120c52076c09b01cb103418a40cda15e1fb480f87f50da60334b1a83271e2a2a22066ca35258228f204dc09b25ca010c924409ba15e1fb4066809b01ca52a4a5181a3003203b409cc64f0f4103b685787ef0f46010c9229303197e008c65840e580864b9421683a718c5033602192d100860c5485787f70f6a1fbc97280cd003233fc6588409132d033602192e5019a318c40083b301c2517c66a40e1836e064425381a50c420e84348868b0d1e09e4146926d0dee40940bf8f7f1c0a4b2a066d0af0fda407c0218bb31859026e02192d0812b025406680e50d2e038416f8ce30c9e1d6c1068b0c812b033407280e1215e02542de810f0135025604a90af0fee1ed49728ee3160d025685787ed203e03940708095075e034c00c846914b9034e85787f70f6a1fbc3d1878f0399025606680e5009e42bc3fb87b50fda407c3f787a30f1e03841c5883901da006492192dd26065034a0c85a9216612fc87981fb0616034c04a40ed819a039402790af0fda407c07084692a5a2892072c0e101ca03b400c82c5245903b693480e524460334070838b215e50344008ce30fde1fdc25d83b30c960c2c3d187b50b52034c0fb80ed08e601dc2be85810a16069c879809510e62b0441c40ed881e49d400b8a1c81cb033400d95c701c20c54916801701c605e494540e3836e46ea066d0af0fee1ed402180cd1dc62c0a066c043215e1fbc3c780e3003245048a680cc81c7010c0718a2101c21584a518b1926862b82071c04323c90336066801281c3010c071872b01c6077407080e30d721fdc3da83a71dc62b9a071c04315aa42bc3fb87b501c63b8c56640e395922854070c04f1569034657685e0819b102458540898a1e144434680d10295010e35c87ef0f7613dc018808901c203b402180e30b9e52a407280cd157604ec95a40e5877e0cec85e85710c4e127a044c0e301c2010c8f3808901ca1ae43f787bb2702176cb108253297a206c15a811d88062bfa070c6b90fde022407287bb01c24cf41d381bb2c41038635c87ef0112039424d83a7273206ea044ca1701c603b407280430d721fd436985cf0c4e022407090c0811303b42e7862701c6039402186b90fea1b4c04480e181c209b41ed8fca81c30c8c009849d059a058c1c38f1101c2097427582e70cf226f409c84d924e20a72044c0ed0b9e189c07180b500860b3417a82ef01124e5415982b7023a058c1c388711e223e346a380bf223e001417d917b00010476071835701da010c13680cd13fe00242cd900881db03b40e0804301c60e1c0e280b506ae04749c68183289e0ee40a6831b224904761ab811c838b03b407286b90fde1eec9c085db2979047600c840901da039435c87ef0f7607748bb8ec70b5e061a076c1c101c6520c071840901ca010c35c87ef074e0704086811d0936094c12e90c126a64d541ea8ae9067603b20e0c40901ca1ae43f780e3038207140e7810d0936094c8608abb07be38120e7c4092682022c95a81ed07be07260d781b3011623440658228838b038c20481c101ca1ae43f783a72682022c3d181350d2e4bfc0e2849b021a044c95a81ed18a2068c0ff83df11a2032c1598aaf16ba0c3423985810031071607181c1081203941d3869725fe04d49a0825304ba206c0dd8ae9217e00641fe82b7061a00aa0e0c409019b039407181c1074e4ba44cf83570199070607286b90fde126c12e92870d72499c3f740cd819a04d20ddc25d15e1060e15b85a481cb06ec1ab86b90fda407c3f787a30d2e2004a2f80e500325064325875b002610240c185c3244a061c23985b91761060e67f8be081cb06ec07280b5030503960dd80e3016a0d5c35c87f50da6517c3d585c301ca0ee479a80130c96508a072c6970032061c3ad80e522f906ee35c8439085905363438d92809b01340a6801881c74b940714127802e2d52071c6b90fde1eec2eb80e30b9e010c51181270d720984a2f800f15ae1ab42e181bb06c23d4c349806d09f20c1400c41bb84c2049c021945f15ae173c071838704de06ec0e0862708c60f6c2338d1a83831ae43f6901f12c222420ddc00f224e3ff2071c5cf0086049c311826128be003c7fe8ad703760004893812728be2b5c2e185cf14461ae43fa86d30fde1e8c12e82970cea))) (q (ReplayFast.packedGroup 6 0xbc04d8025003600d400680b72bca1ae2017c01b0136103c01a800d0d721fbc3c780b7005e45f204dc03500860094006801b0e4a0ebc21381f5154d01369ca904122bd0096021804d001a2fdc01280350036515c1d9962b0e490136026800d0d721fdc3da87ed203e504c140404d803616f435c800d081e364c00c818728be2f82012c00d003600d4012804d016e517c5dc404d801a02543a5835905b5009600d804d0062094c01a800d012a010c5fb8ba51d4600941ac8323176e43bc15c808f289234e2026c035001a006c04a8043009a026c5fb8ba508d20d645db409b803600d400685bd105d013600d8019009a16f409d800d0136294452481872169026e00c804d0276006401a801b05be034c006809517422ec41ac8be0809b010c52783150812034c5ef4035806a0034a2f94f8806b00341d683af28be28ea012c27b228e42d2006c00d009a00d2006c043001a00940268b50804b026c01240a18b86590c05480b9057e2ae204dc01b0b86141404d4025801a010c18a84090036170c00c8025215e0c140c38503195900960128315003610dc35590af0fda407ca0c864b08ad026e0268043001a28e2040c8790b86291c4a681970572061488a806721de3e7c6de824312de02041e885f52a11019e19781ad12a9013600d8a7b00360034012804d25e20a2a026c00d0086006c18a804d081242bc3fa86d30fde1e8c03380191c4611cc559406790f2110c1dc404d809a010c006802524d6200435a87f70f6a019c1db8ee31839019e0218ee3188d013600d80670062003401285c30d56145482e804d0135019e00d800d004a170c052804d00ce026e978902480cf006404d800d0086019c85d8c5480cf0064021800d004a49ac00d85c300cd026e021800d004a49ac00d85c3184a019e35a8503060901362e1897b05ee0a32012c01b009a009418a85c32c861a441fe8990809b009419e800d08790096006806714461ae43f6901f0036170c01289612829009602684090036019c01285c30d5a1a4c27c86b90fde1e8c00c87990afa15fc23981a329524fb2026c025001a006c2e1800500ce1ab41fa869309f21ae43f6901f0fde1e8c313800f0c22141c77a804c81071a4c88a80992b86020604c82b91f49019e00d86b90b861ab434984f900ce14743f6901f2832192c87b824880cf1fb480f87ef0f4600642be847312c2489202cc8790b86060c1aa404ba58e02fa01fc5c32c8602a405c82b3157100d60068a22804b006c2e1938500321ab434984f9060a1ae2006c01b2c0a003409f86010d721fbc3d191850a661ab41a685c30bc6009492981c7006a10141e0863916f22644491958f22ae08cc144861509f23e0400c84731d023e0c7b3858306021c2a01ac6ad006a48141b082a6801b003418a40258bbe0332006c01b0c360034066808300b6009432582730c260b9421a844d24624ef2012c01b019a1a5c35b87f50da6581430d800d032a102cb0d826500b60254339867509b20c8c1948325004a0e240b1803f277a3d9c0c586610cc6267422982a1031205f47f580bf2c0238ac74084b903e2082c897806706a63f7201fc38902c60c8c00d8095089e11940c98181031a218c309896b1aa24edc0858e511bd2198c25c912f03b20574aaf40259f961194a84400d8036103406680830d2e170c30d84010816111c02d809522ae099c1398081057a192c35b87f50e6e1b4ca6f800d089e15cc2328163004a19d41918058804b1a5c35b87f50da619cc0b181930302063472888671aa24edc6f480250842076425c815d07a2557a006c253003618a404a800d0712058c7b38f8305561cf436f803f06464a3419882a31bb603046d6403f831657f40c4904b007d00362bd800d003500fe7d38f671bb63e0c77589f11c55006e076809b007e006c02592e50141033675b831481430c5421683af0d2e1ad43fb87b50fde1e3c20580a11dc63252050c40b0c3618ac8a6907b00322a6c4af8b928097012c046c42d074e529c1d68126809742bc3fa86d300965584009404ba15e1fb480f87f50da6012c00b809b003600fc04a840b1a7e020c06683af0209020e95c823f0749012e04d8095215e58d432787f50da6012c63d942305922d22025c64f012a58d401f83a726be2c8200dc03f012a006c041804b0d721fb4161901f2c6a193c5a981111681012e041804b0036026c02783670f55020e025801b007e026c04a8083009e0232041d51925ca2d0c4568b548097006c35c87f70f6a0b541d3803925ca039c62540399dc6312200dc0a1013600e4027801b04a61ae43f7804b25ca10b4041804b0136028401c804f021a0344a1c40e78fea1b4c71840d189f213f400c963b27ca08ac0cf4039a5ca00e2067d4230591028600b92e5294d012e02580170f19012e35c87f50da61f1c01f809b012a32d4050804b009e13046498eb51929012e04a803f014232d435c87f50f8e012a050d2e51845012e90b8eb5294100fe04d8095069a1ae43fa87f70da61c4401f80e707164adc1df82a5019e1994998804b01a204b41118cb51c3e382c01e80f50cea19cc14d84dd014205b2067c33b0b7604fc06793850611034607392b706763be401f809b2662012c09a80d10d0e1d5a09ac2a5044604b435c87ef04a6090409a80111ee504d636a812d0cca15cc0418e2d0296) (q (ReplayFast.packedGroup 6 0x18a413e833b008614dc1df94a900fa42f40d182d102690446021804b004a019c072853700fa2a4c2bd81110472039a088c06701ca1a8ca1788050f464c0c0e893ee80cf548c0828409002604f409a800901ce1a8c956404b80ce003c0738041009601be0c584f1084d012e15c81ad001e039c35185c3013211cc02588050d75019e0a182b91e0a051c844893500de094c5a5818a80971e8c0338019202204d4025802323fe0392025c7a30f0e050c03380190572010c2c081a303aa49e41d08191248e1a3c1e18105222a012a033c46900cd043e270936d0faa407c3eb878711420094408818b1ac2094c2e7849d02c203ac08880e70d5a111c3138e4b021d058615c893528a9043e00984e11222189c19784f507b63f12033c06709b64d4c0cb958519e5019e15c80670d1e076c2554067816a065c0f8800f0a1e043c15c925701324454033849116c20bc46028ce911ca029ca2480dd1b7a0f441d181e107ee379c0df8161273a01220f8c1f1021e0264248841683e3094c08781470d1e170c928818b076620ea033c0b50572445403341e38c664af494841e18a2a53920eecd7d2582031c32581850049076e0df83a283b348940c541d781820e9c0a141d3a842004a0e7c0d301a2562409d41cd84f60ebc01841c981a60e9c082419f833e038a08cc105075a04620e3c3ab01d507161d7800c83830ebc07841b58b660a949ab40a9874e02a20cec1b500310036006819c82d300340b441bb801a51fa0a3c00d028d00ee006803a835b003412541a7801a08820d2c00d051d0686006823c833f00349b24195801a0b1a09bc00d026d012600680488237003408d418f801a063a03ec00d00f9064e0068258831b00346fb418b801a2b720c4c00d07a5031e00680c6830f0034a9e4183801a1f6a0c0c00d147d05f60068a7482f7003421f416d801a397a0aec00d13d505460068284829b0034131414b801a252a0a1c00d11bd04fe006885e8277003462c4135801a2fb2097c00d192d049e0068c20823300345ba4105801a2f6a07ac00d193903c60068a2681db003454540eb801a2ef2073c00d175503960068be481c700345bf40e1801a2292069c00d189903460068c0a819b003462940c1801a249a05bc00d168902a60068af2814b0034584409b801a2e1204ac00d162502360068ac48087003452a4041801a2b6a01cc00d15c500d60068a9c80630034531402f801a2a52012c00d004a00340178019011a00c401a8cab0072004c26f92411972008c2768cc70b363ffcaab8a030aed00e60068035195600bc00c808d006200e4216804100fa138c06f8cb900460c0c6634041801a00c41158035195600bc00c898d02e6010402181a3012a4b8465c409589c601ee93793028087003401880351956138c115802f003207a4850810d17aa32e2020c00d005e00640468031007226340148621012e0ecc0d181512b26008c65c4035801a0234018898d01160ba4020803500fa477c1158e0503920cb41ea8621155d01060068031011a013c0a3802f00720d3400993d519725874011838929b900e6006842d287e0034619803900fa52a40d1842d071600bc00c808d0082008c65c80df00d6138c6554041801a00bc00c8989198e05445b782d1043e086432c865b00f500e600694a903460efc19d802f00320e1c2778cc712061a84356837f025e1e7201ac00d005e00640468409197201ac29b8ab0805f10b4006943f001a00bc046898d006a03c465782b5063500d6006808d005e06dc0c880411d26528c01a898d099a091c4858e051956138c7f280e115b900d6006802f011a263401a80311af606dc74988eb0a36025a01ac00d011a10b4027943e806300346088ab0805f0034012c81318d5007694e80188037143c00c400d803a00c4017801b006a1ae43fa86d3001a2f84012804f1c622f3a01ac0e5006100be01880e5001a1ae43fa86d3003600bc012801d0062013c1d38c411c62313a00dc6970d6a58e43fb87b5003a00c4012804f005e003400d83a70071006e018801b0b7a00340c38283003100c6006802f008600c41d3945f18c100c6006804328be2fda00ec02f00862d4400d800d003a1ae43f787a303ae00bc18c80191abe11cc8ff801d005e04ec1a7401d801a1ae43fa86d30d2e00bc04a801d0752135ca6f86551891007600d800d0d721fd4369801d0b5a2dc200ec02f0caa00742608b48803b007404a84c116750076017804316a200c40178025001a006cb0285bd03ae0a1c6af80350b8a0c6424195c7013604a400e808722b223f40758f370172431438c91208137207c41280bf01d6574c4184035805e006c00681d7062600bc00d800d03ae357c2de96050922248c4ac848f004a00c48ab82731736512418f903d106246342b990eb023100c60188043005e2d42018c01b193e455c430402f862a00bc205803100360c540178d3f004a3c14b02928b0582571c442403180360c540178d3f004a3c14071402f801a00d401793372a7240f41378025003600c468183d50a0100be0068025005e017c30f8035062a006c04a826f144602d47a583d101b1017e4bd829105264dfa01ac01b057200940e5800d012a187c05a81970d721fd439b8935006a234402f403584a60ae4166862906460cb4175829f0546261c1e686ef1ef500be007801a804b) (ReplayFast.packedGroup 6 0x37c26681f9032e059c04b40df844606c40c88e93017a0a642f9869106860d0449481f8817b06fc0e38b46805300fc7828025009e00a40e18023017a05ec06f847729b2062c31591e703e5037e0a581f30c9e062c06385b50d3e201411a87cb112d02f601481c30046013c7828025007e02f423b812f0c9e037c03e84ef024e1a8c110818b0b6a08d205ec02903863c1402780bd29520cec8f3854303663dca05ec025017a53640c540bd8c56548c11440299e0a009402781e70046077c075821d081a13b40bd822908ee3fcc1028201044e02f4014828d02fd08a60bd8228844f133c102421d83ce013c782818b02ba1994206823c81d74adc07e933101d629ba0efc1e700461a2c77c81df0aa61ac20efc68b1df209440ef41e7809e00fc7828025044e1a2c34a8ef9045e08ec11c862b04a2053411981e708ee0ecc10e86be847300940c585b5047208d211dc543047d08d6093812f066a13f43f18805018d08be0bd8025045e1aac0c5815d0cca08f2113c04f046a2b6402782350476062c113833b24fe1bf2113c04f046a05ec2768f05004a089c1158173125208a423b8ff2846b08ec0c585bb009e3c140128eb70802186c1328201046a11dc7fd423f877e479c0f3423b8bc608ec95b94a90676479c2a1846d266206bc7b9951c847b13b40bd85e30c4a401a11dcf05004a013c11c80a50476049a11cc47729b108d60a58a7d046704bc07a864f160108be117837701e908be0a69232845350d40934227871215e47e04223836207ec00e801900ee0fe404b42218296070c0f9817b210507ee0d881fa843f02ec05580b1099506d60da80248437128475e9096831f063c0784219874e069a10ac14704ba00fc0c440138892004a028c051002508462118012841b15ec28f42098af61682102c57b092d08062bd84988033164400c41fb8b2600620fcc595003107de244801883eb123c00c41bd837a00620f8c49100310796245801883c3121400c41c78b2e00620dfc599003106de0df8018836306dc00c41978a3600620b3c51d0031058628a801882af21e40ab414380f20792034d60500d1045e26196ce821f21e4100405b80b653fa083c6ab088903ae1df8c38810b590c296406baa8e28da033d643157d0166aa3894680975814366403f807e006402c817d009604142718fe50316019c01280eb00d611cc912864b010a1f542604085a03e1e841c786c080db138c2609083150e1f5a035c10509c60064035802301ca47fc92787ce80d70064a92813480b3059c025c03f0032016402580670049016601f801902fa019c012804300d6039201fc06d028e050c0428105032e041c2448469007e05f408b804301ca01649ea8691002650c45ae4107810a04140368147004a05840128197010a04140368147028606c408381bf03c204d43558515021e1a8c073833b1a123442087c10f00da051c0e386ba83c30214082810f00da051c6be81c79d122022083d25d0f061654a548aef09f2227408380e48363043c036814708e62e2c3e48809036252a4a1780e6836312042428473028e050c0de81bf0361065e042810500da051c0c58197004a206440494128363255447d8253046d065e244846902fa4324a5a410f8c9619545498f35031502160a1849d032e059c075817d021e192c549939121ee0acc9128491091e021447680bf026a08940d881e9063600ac4c880e702420bb40724085891e3a4c6868084821f138c0368147021e004c0e380e51dc61ebc3d6878f2ca1071e01685410269065e082806d028e062c271881082cf01b40a381050096009427188a0820f16cc29186850f220ccc16b406d828601b40828107032e012c0128a9303c2039c0e3816703e20c6c00c41f1828611dca9b813503e6004c9b68ebd2ad10786082814303c211f409a84e30a81078635181050c36004c2709082832f041c036810503fa0094020818b0b6a19543ec8c7b01ce1f5c3ea833b2981041e0368105032e05f4083818b09c63f92083c0eb0b76041c0728023026a07c420383b7055e039a083c0410b7604142718143027a1e1c3c781f521aa07840f9801309da55a4254852908e601e4086921d0f0607bc4aa8107045608b4ab780cb05e20d1413685390e8d07d683d813483e7180431541f1907e08320cbc1970031071e2dd86ad1ad101b60368025038e139416441c7a91a425a036c04f02861b340be40438812004c2728fe5031601b40f88019008604d441f955700960e3c07540438046010c1d581c683e3170c244850f08d22bdc01186ab1b3901b6204801309ca3f940c585c303e20064244806d0a1e3a1447b8af70d56393a0f8c409002613947f2818b0b86050c0c1800f01ce1a8c841864b035a340c91282c108e65494783813483b7138c08241d58aee2c120e8c03b0119071e02580ea832f04440e380e700ce0094027810509c6065c0728023026a150481d9524838f019c01286a302223c1402780eb020a0edc27193e8832f4904009819723fe11cc93a864b038e216c40441c78286504c6be818b0c0204d20cbc7a3027b1ebc7714067aa460414033804f0223010c08881c680cf019c07284fd028e16cc09e80e70d4650bc86b8805054a1e8c3f1833926060ccca6d80ea827b051ca918105027a058607583ab135e010a09ec06701ca051ca9181050c9e)))) (q (q (ReplayFast.packedGroup 6 0x39bc00fc02326b9005e016840d000b00140c140098012065404e800903060024002c0050301004e0f8901c80174b2c00c4003800a000c205804500a2010419380612761000e022803b008a000c1d6810480070014041800b0026000c00f84fd008a005c3eb87d50f46407c1d680e70afa1a8c81d86ba802f135c022400b8052005a001c0050052004c02283ad0006005c02180170b7a06cc0518407008d001602283ad000a04d4005805f00520514002805d004e002c0ed40278052005c02285a70f661b4c033803927a60c0c27c802700ee07e201cc12709ae00e2033c1a32aae06c202ec07d0456048ca6a81e92bfa017496183070331017e0058005026a0394082907b00b71e3c09e400b800a00a40a28017008a004c00181a3008605342bf87a50e6a227409a80e700820624ac5879d064e03a2002c029002e051402f805b00ce00144bd86ab0b860a2c32386630cc23a649d44005805205144bd80170b8609bc1158045010a0014b2189bd0e0a14045b083d5010e002a033c029002e017c2e1805b04de1fec0339643000624bc77d839b1379019e2e190250c9606240a3806d023101760bd805c80bf00a40a2805f0316062413780450c3e01ac77b405b8052051402d861f0712068202dc029028a019c00195cb035e028c03e8017008a02840028277018a021c13781890712016c6d183d50732050a033c029028a0e24033406b875a0692033c02900ce187c0d040678052005c2e1807d028a004c00180a3035e572c14586631caa1984116805b072e0e64aca90e30c8d016e1f096b504de062403f4051875a0112023c02b058234e432384cf21c501160238029002601140718017001e02dc070815100c203641018002808f00a4009804501c6000c0d1807a808b004c014808d002e003c07080470812000c03081a3035e06ccaab809b213a01f41c4806300a201140338d4509aa0822023c029002e003c05b8151008e016c03e805d00d60c0c04d406b8052023400b800f016e488403584f10315017631384ed031209bc78f405b8456048c84e81e90136068caab40478052054400b800f00b6000c0d1804700fa4274aab809a808f05440468163081a13b41c4806329de4ec2013c1b101be0b3c63b954c803f00a40cf401d8c96195423981d8802706c400e4003a95200a400b80eb059e007405180030156004c04881eb03d24d74002818b052a1a7c052839f07460f541e880ad003e24bc1fe84050c3a42a47a581d0803f001403e91ad003e1a1c10f8a1b0aca14bc2bc846308ca509a00fc07d235a185c002818b0176011c3498027024216f497e80af00ba007c9df40af88661052056c029002e001405181c30d62011c09081730ae63f22023c02b07de011a052c005031600a4051869106661a2c34788e5043e286c1fe84050806051c38185b10ace053486d40918052028c00980bb2952005c07582cf03960e2c1eb822b07be0f741cf8a290d1e190433084d5052a398c7c58fb11d3a4f2c07b82fd22b5004e0558029002e120c246935d07ae1402001c029002e03ac00e80a3018a07ac0098003010e11e202ec9e9000203bc2f493df1cb9004e01480a3002e03ac06281e903d6007400981c30412029c1e18db7041e02445548501068621fc20181070252495411840138052005c07580a3018a07a40f594a9059e0074009808701b6035c02e83d1014a21a430b80ff07de0832052c029002e03acb228395076607ac03c81e90146029407c8173026201f2052c047008a21fc32085f50c12542401c80a5214e138c76284a880bb00a4051801701d603140f581e9002603740439645059e0e7c1a1805d2ace14bc88480ac80bb0e7c0f580db07c20d0c014801701ba021c167925504ce01740bc80ad82f63ffa02ec1891e41004e01480a3002e03ac06280bf012217cc485834311ca084c1fe840309ea04a402e8175080a45c47f48fff0026356a051c0b5002d007600e8077014602b405780b1168e07ea00ec029002e03ac00e81f503f607e426a8f9081d71d941d183a10d1e55d200ec029002e037c16780c503d607a449888e500560e8c00e816701f205cc70790ad03f201f406b863f27b615141e8827e818b089406240df832e07c40fc40838052051202cc0f50c9e0b42014c0df00b200a4045942d109603aa014c059010600943278029028e16cca91810f01ea008c09784fd02ae0a9486b958302be049a0abc3a107460ecc199833b118a1a8c0b4410faa46140c35081dd100a1f2c3f187930c65020e02c82b924f202d41d0868f02b10166014814703460164041802504fa043a08ec023081258740ea410f804a05a4a91864f285e0b4440280f50f46008c981812e810706bc0d182b901061d7cb1384730c9616043d4880b0d761a7c0c59089021d020e02c83b30052051c49a815704a635b4b10880480b300a40a3805901061e9c3e492b7001e06d2063d5230049020e02c81a3023a003c0124059834601cc02c8023010603d40ee9137213d020e20492b72c3a2c741368b0480b3068c01481470106016413e802481070cec09793030f4e1ea43e4880b018e1ab40bf80250b86020a0bfc64f0dc24af4360411d88ee1602075c08b1c0a07b4a16822b07ae032c1cf8343023a04a202cc2b9011623441ea8058805300a406fc1b10446064474980bd0532) (q (ReplayFast.packedGroup 6 0xde1c383c906fe05247034027803e001c00086ad077e52a442680270282054a013c00f077e00043568007109a3744a54895b059a011400f91e7001a00fc19d80271ce20aec22d80350023070c17a807d2352004201ac07d07b241c40b24027800e256c01f82cd008a029c105961100fa43ac008401f800203f495b82b504d500461d7811b055100061668045256e0ad41df94a923ce00441c39331000245b41bd81491c0e00341358407102d00060088387077e4adc007815d0cca0b3402294a923ce4cc48b6837b00020524703800d256204ac1f08e1b02ee03cc0c74011877e4adc007815d0cca0b340228025056a0a94a5481a30676009c9988011000e070c3e2805908122bb4599401182da04b400f86af00220e141038e06804f4adc007815d0cca062c1668045056a52a48f3833b001a06dc015802708063c2c11e4027824a05b41358f73003f15cc7164019a56e0ad401494a923ce0cec356801902da04b413585bb096e0fb42b98e2880331ab495b92b100520ad41df94a9067621c41c3837f0292381c40b8197158d00560128029027e046c00a94a90346007c01a800709de00bc03e803f004e051c00c8253001a152421d4027867600ea00fd2b7054a35f400f88051662051a00ac029023600940188027006e00d46be88050f761f2c01c81470dc200f4a91801501da1024017403d805204fc006825325f500e62068b01005d009e01480310d46046c01280390d76201c40487bd0da6009a00ac0291f2a13f43178014807300940148007005e00c40a385b3007213f400ad42f002a044201cc0250052046c09f800d04a6051c2d9802900621a8c2e992af0f71009e014813f01e255dc339818b05c6018200cc029023604fc012833b29524adc0d182a5003e00d400c87510e9a1f2409c95550066062a00fd2b7054a52a40d1833b05a235f400681b7100a37d43e58197259a55540c54019a56e0a9400384ef005e05b41a586810d064bcc319400d803e0f0c0de83a10572009405d9155054a00fc05385f306821a3c34586912952486c05c802903f2006405e8473004e051c2d9923f0f9a0ebc3db800d0ba5009e442819b04d24b7a00fc01f065a0ac4177401f803e009c472400b801607e2013c01f0d1e009c4aa91150079009e00f8cf3004e101401c402799e6009401f8027028e0bbc3488029054a0e6c0fc8473247e0ebc3e8805501d900f600f803f0676009c1a1868b0d2200a44aa81e5028e06acb54815b02ba187c0e28f2a8073007c1a1833b0d161a4447281e103f206ac1cd96a905de4b1c1ed895527ee02f40ad84d10316057430f8ff107fa084409b4027804e10144724027804a0d041a1888502f60cec01f8029212e0ebc3ea82dd0061007e01f8027004a00a4327801f0072051c1d7803b8c9e03c400694050f861edc15282d7256e1a8c01840399d6e00cc1d78037806a01842a0403382c21ffa00fc0250c9e00a4166818b0b6a1a7c00f8033028e0ebc63d80cf01d900ce0c585b50d3e007c327838b05ae1edc3de80570bda4bec75286751d8e17ac01e82fb28ce035425c874900e21cb41dd8dbe804f0ae40aa925080470ae41ce834106861d7c05a8023013e023a011c2b9073a0d0c1d0875f014e381c010c1f111c9007e3eb87d50f96407c0f1401780060602004c12f022a03b2003c00900660e240038039002e00fc0198023003e051c0048021080632ec93e802720de00949f9904e8043001c019801f002e0024276817b08263f142fb861c800f00cc00483890a5e00cc01c80370042012423780068043007c010850d0a9a39a201bc01f028e008412996210f5e4a9a019c56b0a1a14c4010801f002e291c9a480390c4e00fc2b58023028e0024690824504860904444804d004e0094321825b03a5009e9c0817d075e1edc47280310d460b5a010c01700c200cc0108027006e12c400b8cbb23ea00e417982b502f900e600f8004806f009c01984b1003e005c01b96cb05ea001201bc017004e007c00484c70712189c7e64033804e005c27640278066427400f8147006e0624013800c806f007c00b86271e3d00ce00483891f8a007c00b8626805b07fc703401f803e09d40048389005a005c2078052805b007c13a80090712007c13a807d0bb249f400b840f02f613b400480631c2a106c6a0957f02d6040c7684027875e00fa00fc40f003e005c0048389004d007e00f80170a1a4274207811f080e00b41328df500ca24a4039814b004a07e4169821a805b42740c0401f881e005c286801f09da05ec3ff94e70c4a0574019401f803e00b403e856b117a00dc268840700425904472817c805b005c01680278a5e009a016c16300120e22013c4ed02f63f02010c0230006060a00fc01f0006007c07c8009080e0084b02821700550086013840f004217040164021803e009c203814f0ad6103c07c80170a1a008403988e51a7a1ffc2ac8bf9092a045c267815d02f6400a010c01f004e101c20780f9005a008404b8180805b101c8f78075027e0ec4a2a80e0804f03e4092401f80124cec07c80170a1a103c203802b004e007c84e8171005a024c3ff94e70c4a05743328ddd0bce061a016c0172bce4c64312401f801205bc07c95cb233a0494053801e804f103c004933b01f22e24013919d213a05f2013c68b001205bc0538207029e) (ReplayFast.packedGroup 5 0xbbc0a8400d802a00640118019001a009e10a818c801b0034009c03f030500361d380090032006c0028d09002a051c06080d3114e01b401285c300260032011c1470012001c0e181c9031a085478e826f007e0e9c09d95370a0601b4012801d1855006600a80050012001c2dd840d09da05ec2038021038600641c38b288043001c00d8ce700e60a640d440198012001c0e18fc2802b002420780090812001c3138015031209bc0d083870aee3c8a00ac0090812189c003801500fa018c2bb8fcb07ba4c3c69391d716650056004961d02f9003e1d78014800b00240028019007e10340c58009000e18945c8800f09da05ec7f382110caa08f41d3866503fa04ea00cc009000a103400c401f803606aa00cc0050012001c312801924a6103c332815d1e562e440c586250012001c00f8ff1042204d412a809a803300140048007218e11040078018803f062c3128009000e19540c982ad1fe20e0c7f3401983161894004800709da05ec7f38211026a0eb404d400f881e0022002c18b000a00fc00c800f000207040a38215039a33b200cc005007e000c007c18b028e341405440098012060c00b8009801200fa006c64b0caa0762004c00f02fa006400783af005e04fc00f80150042012c0048893001900860108019075e005400782b9035a000401886a3003e00bc0c7806f030a170c33180991d9611cc040946b03ed008600c83af002a003c15c81ad19e6136c191802307661cc200fc0190002003c1d78031027e005415c81ad003e0cbc078806f030a39541e1802307420bcc0d181bd04a61e843a6947a803f006400a800f057206b400080310d460bc4679802304a60ecc7c240198302003e1d380190052003c08680cd022601f411592b50022034c03e822b03de01e425487890f663b8a007c019005202a400c8029074e06ec00f813b254640343c7864b0caa069c3d7818b0b4e489426c800f0021007e00c8029074e06ec00f802104ae051a010c029009e00440108fe5031500865ea852900661e5c1998754803f006401483a70376085402780d300b614a200cc0510305004627180d2801f2d8c0fb400d8b7a01a401080988003003c000801f00320b3402280010d5a479c0068027077e0ceca5480111c0e081c0594027a9520b3402291e7001a00447038207005a007c00086ad004e04b403e833b05ea46a467785732b2a08da008c2cd008a003c00f80010d5a479c0068027025a00fca5483bf0676040408481b9070a0dfc22d91c70c1a00d401b801120d208249be403780fa0bd48d48164804f0efca54833b006d007e00086ad077e52a4166804523ce0cec00f800d004e))) (q (ReplayFast.packedGroup 4 0x360048005001a07c40fa80030016102400d800f1732075c000803f000e23cc1d3813b0022150432581ad21ee0acc01580c5278e0674090810a801f000c0be400b8006060c0048003000a001c01f817d074e002c09d8e2101a615042d381a70f5e00343c388d2801b006c003801f230e3f82005c009000e013c65d961d011604742bb80cb07b6363a001c0050012005c00184091976002c2e1883c8007005c01f80030012001c000889d000a002c0c2864b075e4aac076400b802e003c01f4001800a002400386ad00160004064400b802a002c27181c880170024002801500160034009801b1a12006413580271e19004e00d8d09000e13b47f1918d2a4204cc00f81a901f64e8468b400d802a004a005c015000a0024003800b001a13b47f1801d0027004c0e4401d8036007c0d4813308be342403b88cf01f6115406193828027004c1d380c70012001c09d9525003a1502005c0150032051c004800703b6002c0e181c9004213e4011808907b6062413781511e120632011c0250b660864ab940218032005400581c90012001c0e1817b000a0ffc684826b004221e44c840218012001c012820108ee3c5c10a95370129002e004801900360014684826b07b60f4400a81db02f60e1c356800707fe008434785c30016256c1c291c9075a) (q (ReplayFast.packedGroup 2 0x3400480070016000c002813b00c21504a92864b266a069a006c00303060004006800b000600fc05a80090812001c0be83a714ae04ec0688011060601f2006c0090812002c0018001000e00940c1803f081a051c2d983a7034e073a005c003030600240058409000600fc003800d074e04ec0d380110a81) (ReplayFast.packedGroup 0 0x1800d0012001c000889d074e039c0308fd48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39766 : (runProg 6 (evenMask 217) (s39766,get4 s39766 0) p39766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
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
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2878 56)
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
  have good : Claims4 f s39766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R (R Z7844 u44 44) u52 52),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z4863,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1741 98),(R (R Z5413 u90 90) u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2651,Z7096,Z2651,Z2651⟩⟩,⟨⟨Z270,(R (R Z4182 u84 84) u124 124),Z270,Z270⟩,⟨Z940,(R Z5000 u124 124),Z940,Z940⟩,⟨Z1899,(R Z5678 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R (R Z7288 u44 44) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5140 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z6769 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3415,Z7515,Z3415,Z3415⟩⟩,⟨⟨Z582,Z4696,Z582,Z582⟩,⟨Z1391,Z5277,Z1391,Z1391⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6898 u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3665,(R Z7671 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z779 u32 32),(R Z4915 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1770,(R Z5462 u124 124),Z1770,Z1770⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7155 u47 47),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4246 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z5031,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5728,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7377,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z473,Z4408,Z473,Z473⟩,⟨Z1177,(R Z5193 u90 90),Z1177,Z1177⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨Z3471,(R (R Z7561 u44 44) u47 47),Z3471,Z3471⟩⟩,⟨⟨Z598,(R Z4749 u124 124),Z598,Z598⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5317 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6942 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3733,(R Z7723 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R Z4937 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7205 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4278 u90 90),Z334,Z334⟩,⟨Z1067,(R Z5068 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z5805 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7421 u52 52),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,Z4535,Z515,Z515⟩,⟨(R u121 Z1279 121),Z5217,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6843 u28 28),Z2219,Z2219⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z646,(R Z4782 u124 124),Z646,Z646⟩,⟨(R u96 Z1581 96),(R Z5353 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2542 121),(R Z6988 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,(R (R Z7759 u28 28) u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4125 u84 84) u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z882,Z4961,Z882,Z882⟩,⟨(R u98 Z1857 98),Z5572,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2863,(R (R Z7253 u28 28) u44 44),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),Z4314,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1093 30),(R Z5096 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u56 Z2042 56),(R Z6721 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3355,(R Z7472 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z545,(R Z4614 u124 124),Z545,Z545⟩,⟨Z1369,Z5252,Z1369,Z1369⟩,⟨Z2238,(R (R Z6881 u47 47) u52 52),Z2238,Z2238⟩,⟨Z3608,(R Z7625 u52 52),Z3608,Z3608⟩⟩,⟨⟨Z680,Z4821,Z680,Z680⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5377 u90 90),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7043 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3833,(R Z7821 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R (R (R Z7849 u44 44) u47 47) u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z4878,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1749 98),Z5427,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2657,(R Z7105 u52 52),Z2657,Z2657⟩⟩,⟨⟨Z289,(R Z4192 u90 90),Z289,Z289⟩,⟨Z958,Z5008,Z958,Z958⟩,⟨Z1905,Z5694,Z1905,Z1905⟩,⟨(R u121 Z2956 121),Z7300,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z6782,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3425,(R Z7519 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z586,(R Z4713 u124 124),Z586,Z586⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5287,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2334,Z6912,Z2334,Z2334⟩,⟨Z3675,(R (R Z7693 u28 28) u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z795,(R Z4921 u90 90),Z795,Z795⟩,⟨Z1787,(R Z5479 u124 124),Z1787,Z1787⟩,⟨Z2719,(R (R Z7167 u44 44) u47 47),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),(R Z4255 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5043,Z1044,Z1044⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5745 u124 124),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R (R Z7393 u44 44) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4470,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u56 Z1201 56),(R Z5198 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z6815 u47 47),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3498,(R Z7565 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4754 u84 84),Z621,Z621⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5323 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48) u64 64),(R Z6957 u52 52),(R (R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨Z3739,(R (R Z7730 u47 47) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,⟨(R u65 Z851 65),(R Z4942 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5537,Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z7220,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4284 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1074,(R (R Z5074 u84 84) u90 90),Z1074,Z1074⟩,⟨(R u71 Z2013 71),Z5823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,Z7437,Z3321,Z3321⟩⟩,⟨⟨Z522,(R Z4547 u124 124),Z522,Z522⟩,⟨(R u30 Z1305 30),Z5224,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2223,(R Z6847 u28 28),Z2223,Z2223⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z651,(R Z4791 u90 90),Z651,Z651⟩,⟨Z1591,(R Z5358 u90 90),Z1591,Z1591⟩,⟨(R u121 Z2550 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3801,(R (R (R Z7763 u28 28) u44 44) u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z913 u66 66) u84 84),Z4969,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1861,(R Z5579 u124 124),Z1861,Z1861⟩,⟨(R Z2874 u120 120),(R Z7262 u47 47),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4330,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,(R Z5105 u84 84),Z1108,Z1108⟩,⟨Z2057,Z6737,Z2057,Z2057⟩,⟨Z3373,(R (R Z7483 u44 44) u47 47),Z3373,Z3373⟩⟩,⟨⟨Z551,Z4631,Z551,Z551⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨Z2270,Z6885,Z2270,Z2270⟩,⟨Z3613,(R (R Z7630 u47 47) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4839,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1680 u34 34),(R Z5385 u90 90),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,⟨Z3840,(R (R Z7827 u44 44) u47 47),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z4899 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R Z1760 u66 66) 98),Z5449,(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2661,(R Z7124 u44 44),Z2661,Z2661⟩⟩,⟨⟨(R Z296 u66 66),Z4218,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z967 u84 84),Z5016,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,(R Z5703 u124 124),Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7325,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,Z4386,Z453,Z453⟩,⟨(R u71 Z1163 71),(R Z5160 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z6790 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3437,(R (R Z7529 u28 28) u52 52),Z3437,Z3437⟩⟩,⟨⟨Z590,(R Z4735 u90 90),Z590,Z590⟩,⟨Z1461,Z5299,Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z6926,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3710,Z7698,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z806 u112 112),Z4926,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1793,(R Z5501 u124 124),Z1793,Z1793⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7171 u47 47),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4260 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1051,(R Z5052 u124 124),Z1051,Z1051⟩,⟨(R u98 Z1963 98),Z5775,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7404,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z497,Z4490,Z497,Z497⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5203 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6829 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3505,Z7581,Z3505,Z3505⟩⟩,⟨⟨Z629,(R Z4762 u84 84),Z629,Z629⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5330 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6969 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,(R (R Z7738 u28 28) u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,⟨Z859,(R Z4947 u90 90),Z859,Z859⟩,⟨(R u98 Z1847 98),Z5547,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2828 56),(R Z7225 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4296 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1078 30),(R (R Z5079 u84 84) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2021 71),(R Z5830 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,(R Z7448 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z529,Z4571,Z529,Z529⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2228,(R Z6867 u52 52),Z2228,Z2228⟩,⟨Z3568,Z7612,Z3568,Z3568⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4797 u90 90) u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5364 u90 90),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7020 u52 52),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3808,(R (R Z7768 u28 28) u52 52),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,Z4974,Z917,Z917⟩,⟨Z1869,Z5658,Z1869,Z1869⟩,⟨(R u56 Z2888 56),(R Z7276 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4348,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5111 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2079 u120 120),(R Z6746 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3382,Z7494,Z3382,Z3382⟩⟩,⟨⟨Z574,(R Z4643 u124 124),Z574,Z574⟩,⟨Z1379,Z5263,Z1379,Z1379⟩,⟨(R (R Z2289 u112 112) u124 124),Z6889,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3644,Z7636,Z3644,Z3644⟩⟩,⟨⟨Z705,Z4844,Z705,Z705⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5392 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2642,Z7076,Z2642,Z2642⟩,⟨Z3860,(R Z7832 u52 52),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z765 48),(R Z4909 u84 84),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u98 (R Z1764 u66 66) 98),Z5455,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2665,(R (R Z7135 u28 28) u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z973,Z5024,Z973,Z973⟩,⟨Z1922,Z5720,Z1922,Z1922⟩,⟨(R u57 Z3020 57),(R Z7357 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,Z4392,Z461,Z461⟩,⟨(R u71 Z1171 71),(R Z5179 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6800,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3446,(R Z7555 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z594,Z4741,Z594,Z594⟩,⟨Z1487,(R Z5308 u124 124),Z1487,Z1487⟩,⟨Z2440,(R Z6936 u28 28),Z2440,Z2440⟩,⟨Z3716,(R Z7715 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4049 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5523,Z1805,Z1805⟩,⟨Z2757,Z7195,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,(R Z5062 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1984 7),(R Z5784 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7413 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z506,(R Z4506 u124 124),Z506,Z506⟩,⟨(R u57 Z1248 57),Z5210,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6835 u44 44),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3517,(R Z7586 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z637,Z4772,Z637,Z637⟩,⟨(R u63 Z1571 63),(R Z5335 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2525 57),(R Z6979 u47 47),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3775,(R (R Z7751 u28 28) u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z166,Z4107,Z166,Z166⟩,⟨Z877,Z4954,Z877,Z877⟩,⟨Z1852,(R Z5557 u124 124),Z1852,Z1852⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7243,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4300 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 Z1084 30),(R (R Z5084 u84 84) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2030,(R Z5858 u124 124),Z2030,Z2030⟩,⟨Z3341,(R Z7452 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z540,Z4602,Z540,Z540⟩,⟨(R Z1363 u28 28),Z5247,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2234,(R Z6876 u52 52),Z2234,Z2234⟩,⟨Z3575,Z7618,Z3575,Z3575⟩⟩,⟨⟨(R u30 Z664 30),Z4816,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1649 96),(R Z5369 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u98 Z2589 98),(R (R Z7031 u44 44) u47 47),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3828,(R Z7789 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z247,(R Z4168 u84 84),Z247,Z247⟩,⟨Z924,Z4992,Z924,Z924⟩,⟨Z1883,Z5668,Z1883,Z1883⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7284 u47 47),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4355,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5130 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z578,Z4679,Z578,Z578⟩,⟨Z1387,Z5271,Z1387,Z1387⟩,⟨(R (R Z2294 u112 112) u124 124),Z6894,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3651,(R (R Z7648 u28 28) u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),Z4853,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5404 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z7084,Z2646,Z2646⟩,⟨Z3864,(R (R Z7838 u44 44) u52 52),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7845 u44 44),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z4864,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1743 98),Z5419,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2652,(R Z7097 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z271,(R (R Z4184 u84 84) u124 124),Z271,Z271⟩,⟨Z942,Z5004,Z942,Z942⟩,⟨Z1900,Z5683,Z1900,Z1900⟩,⟨(R u57 Z2947 57),(R (R Z7290 u47 47) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5142 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3418,Z7516,Z3418,Z3418⟩⟩,⟨⟨Z583,(R Z4702 u124 124),Z583,Z583⟩,⟨Z1392,Z5280,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6899 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3670,(R (R Z7683 u44 44) u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3996,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z785,(R Z4916 u84 84),Z785,Z785⟩,⟨Z1773,Z5469,Z1773,Z1773⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7156 u52 52),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4247 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z5032,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5730 u124 124),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7378,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z479,(R Z4414 u124 124),Z479,Z479⟩,⟨Z1182,(R Z5194 u90 90),Z1182,Z1182⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6812,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3472,(R (R Z7562 u44 44) u52 52),Z3472,Z3472⟩⟩,⟨⟨Z599,(R Z4751 u84 84),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5319 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6949 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3735,(R Z7725 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),(R Z4938 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z5533,Z1816,Z1816⟩,⟨(R (R Z2767 u118 118) u125 125),Z7210,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4279 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1070,(R Z5069 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z5807,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z7422,Z3317,Z3317⟩⟩,⟨⟨Z518,Z4536,Z518,Z518⟩,⟨(R u121 Z1280 121),Z5218,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R (R Z6844 u28 28) u44 44),Z2220,Z2220⟩,⟨Z3528,(R (R Z7593 u28 28) u44 44),Z3528,Z3528⟩⟩,⟨⟨Z647,(R Z4785 u90 90),Z647,Z647⟩,⟨(R u96 Z1582 96),(R Z5354 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2544 121),(R Z6990 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3784,(R (R Z7760 u28 28) u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4126 u84 84) u90 90),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z887,(R Z4964 u124 124),Z887,Z887⟩,⟨(R u98 Z1858 98),Z5573,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2864,(R (R Z7254 u28 28) u47 47),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),Z4316,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1099 u54 54),(R (R Z5100 u84 84) u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u56 (R u48 Z2044 48) 56),Z6726,(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩,⟨⟨Z546,(R Z4615 u124 124),Z546,Z546⟩,⟨Z1370,Z5253,Z1370,Z1370⟩,⟨Z2239,(R Z6882 u47 47),Z2239,Z2239⟩,⟨Z3609,Z7626,Z3609,Z3609⟩⟩,⟨⟨Z683,Z4822,Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5378 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z7049 u44 44),Z2613,Z2613⟩,⟨Z3835,(R Z7823 u44 44),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R (R Z7851 u44 44) u52 52),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z4881 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1750 98),(R Z5429 u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2658,Z7106,Z2658,Z2658⟩⟩,⟨⟨Z293,Z4199,Z293,Z293⟩,⟨Z961,(R Z5010 u124 124),Z961,Z961⟩,⟨Z1908,(R Z5696 u124 124),Z1908,Z1908⟩,⟨(R u121 Z2957 121),Z7301,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4382,Z436,Z436⟩,⟨(R u7 Z1149 7),(R Z5151 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),(R Z6783 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3427,(R Z7520 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z587,(R Z4715 u124 124),Z587,Z587⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨Z2336,(R Z6915 u52 52),Z2336,Z2336⟩,⟨Z3677,(R (R Z7694 u28 28) u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4014,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u96 Z796 96),Z4922,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1788,(R Z5486 u124 124),Z1788,Z1788⟩,⟨Z2731,(R (R Z7168 u44 44) u52 52),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),(R Z4256 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R Z5045 u124 124),Z1046,Z1046⟩,⟨(R u98 Z1951 98),(R Z5748 u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z3058 121),Z7398,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4474,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R Z1203 u32 32),(R Z5199 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u98 Z2164 98),(R Z6816 u52 52),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3500,(R Z7566 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z625,(R Z4756 u84 84),Z625,Z625⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5325 u90 90) u124 124),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R Z6961 u28 28),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨Z3756,(R Z7732 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z155,Z4068,Z155,Z155⟩,⟨(R u65 Z853 65),(R Z4943 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z5538,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨Z2825,Z7221,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4290 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1075,(R (R Z5076 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u71 Z2016 71),Z5824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,Z7439,Z3323,Z3323⟩⟩,⟨⟨Z523,(R Z4548 u124 124),Z523,Z523⟩,⟨(R (R Z1312 u28 28) u58 58),Z5225,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2224,(R Z6854 u52 52),Z2224,Z2224⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩,⟨⟨Z652,(R Z4793 u90 90),Z652,Z652⟩,⟨(R Z1605 u127 127),(R Z5359 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2551 121),Z7002,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3803,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4970,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1862,(R Z5582 u124 124),Z1862,Z1862⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7263 u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4334,Z386,Z386⟩,⟨Z1114,(R Z5107 u84 84),Z1114,Z1114⟩,⟨Z2069,(R Z6738 u28 28),Z2069,Z2069⟩,⟨Z3375,(R (R Z7484 u44 44) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z557,Z4632,Z557,Z557⟩,⟨Z1376,Z5259,Z1376,Z1376⟩,⟨Z2272,Z6886,Z2272,Z2272⟩,⟨Z3620,(R Z7631 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4840,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5386 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2634 u52 52),(R Z7064 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,(R (R Z7828 u44 44) u52 52),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3927,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,(R Z4904 u84 84),Z754,Z754⟩,⟨(R u98 (R Z1761 u66 66) 98),Z5450,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2662,(R Z7126 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R Z298 u66 66),Z4222,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z968 u84 84),Z5017,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7341 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z456,Z4387,Z456,Z456⟩,⟨(R u71 Z1165 71),(R (R Z5163 u84 84) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z6791 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,Z7547,Z3441,Z3441⟩⟩,⟨⟨Z591,Z4737,Z591,Z591⟩,⟨(R Z1473 u61 61),(R Z5301 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6928 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3712,(R Z7703 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z4927,Z811,Z811⟩,⟨Z1796,(R Z5504 u124 124),Z1796,Z1796⟩,⟨(R (R Z2741 u54 54) u61 61),Z7181,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,(R (R Z5057 u84 84) u90 90),Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5777 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7406,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4492,Z499,Z499⟩,⟨Z1235,(R Z5204 u90 90),Z1235,Z1235⟩,⟨Z2189,Z6832,Z2189,Z2189⟩,⟨Z3506,Z7582,Z3506,Z3506⟩⟩,⟨⟨Z631,(R Z4764 u84 84),Z631,Z631⟩,⟨Z1553,(R Z5331 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3761,(R (R Z7739 u28 28) u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z162,Z4092,Z162,Z162⟩,⟨Z864,(R Z4948 u90 90),Z864,Z864⟩,⟨(R u98 Z1848 98),(R Z5549 u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2829 56),(R Z7236 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4297 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R (R Z5080 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5833 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,(R (R Z7449 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨Z531,Z4575,Z531,Z531⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2230,Z6869,Z2230,Z2230⟩,⟨Z3569,Z7613,Z3569,Z3569⟩⟩,⟨⟨Z657,(R Z4811 u124 124),Z657,Z657⟩,⟨(R u96 Z1640 96),(R Z5365 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7027 u44 44),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z7776,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4149 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z919,Z4975,Z919,Z919⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7278,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4350,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5113 u84 84) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6749,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3384,Z7496,Z3384,Z3384⟩⟩,⟨⟨Z575,(R Z4644 u124 124),Z575,Z575⟩,⟨Z1381,Z5264,Z1381,Z1381⟩,⟨(R (R Z2291 u112 112) u124 124),Z6890,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3645,(R Z7639 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z707 7),Z4845,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5393 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z7078 u44 44),Z2643,Z2643⟩,⟨Z3861,(R Z7834 u47 47),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z771 48),(R Z4910 u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨Z2695,(R Z7136 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z314 7),Z4234,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z976,Z5025,Z976,Z976⟩,⟨Z1923,Z5721,Z1923,Z1923⟩,⟨(R u57 Z3021 57),(R (R Z7358 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,Z4399,Z462,Z462⟩,⟨(R u71 Z1172 71),(R (R Z5181 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6802 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3447,(R Z7557 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z595,Z4745,Z595,Z595⟩,⟨Z1490,(R Z5313 u90 90),Z1490,Z1490⟩,⟨(R (R Z2448 u112 112) u127 127),Z6939,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3718,(R Z7716 u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z825 1),Z4932,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,Z5526,Z1808,Z1808⟩,⟨Z2758,Z7197,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1060,(R Z5063 u84 84),Z1060,Z1060⟩,⟨(R u7 Z1987 7),(R Z5794 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7416,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z509,(R Z4508 u124 124),Z509,Z509⟩,⟨(R u121 Z1274 121),Z5211,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6837 u52 52),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z638,Z4774,Z638,Z638⟩,⟨(R u63 Z1572 63),(R Z5336 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2535 121),(R Z6980 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R (R Z7752 u28 28) u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z185,(R Z4114 u124 124),Z185,Z185⟩,⟨Z878,Z4955,Z878,Z878⟩,⟨Z1854,Z5560,Z1854,Z1854⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7246 u52 52),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4306 u90 90) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u48 Z2035 48),(R Z5864 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3351,Z7454,Z3351,Z3351⟩⟩,⟨⟨Z541,Z4606,Z541,Z541⟩,⟨(R Z1364 u28 28),Z5248,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R (R Z6878 u44 44) u47 47),Z2235,Z2235⟩,⟨Z3579,(R Z7621 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u30 Z666 30),Z4817,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5371 u90 90) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2590,(R (R Z7032 u44 44) u52 52),Z2590,Z2590⟩,⟨Z3829,Z7790,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z267,(R Z4172 u84 84),Z267,Z267⟩,⟨Z926,Z4996,Z926,Z926⟩,⟨Z1893,(R Z5670 u124 124),Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z7285 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4356,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z5134 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z6760 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3390,(R Z7508 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z579,(R Z4686 u124 124),Z579,Z579⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨Z3656,(R (R Z7650 u28 28) u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z719 7),Z4855,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5406 u90 90) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z7090,Z2647,Z2647⟩,⟨Z3866,(R (R Z7840 u47 47) u52 52),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R Z7847 u47 47),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R Z4866 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1744 98),Z5420,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2655,Z7102,Z2655,Z2655⟩⟩,⟨⟨Z287,(R Z4190 u90 90),Z287,Z287⟩,⟨Z943,Z5006,Z943,Z943⟩,⟨Z1902,(R Z5685 u124 124),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7291 u47 47),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z5143 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z6779,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3422,Z7517,Z3422,Z3422⟩⟩,⟨⟨Z584,(R Z4703 u124 124),Z584,Z584⟩,⟨Z1393,(R Z5283 u124 124),Z1393,Z1393⟩,⟨(R (R Z2321 u47 47) u61 61),Z6900,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3671,(R Z7688 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z787 96),(R Z4917 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1779,Z5475,Z1779,Z1779⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7163 u44 44),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4248 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z5034 u124 124),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z5739,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z7381 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4415 u124 124),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u56 Z1189 56),(R Z5196 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6813,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3489,(R Z7563 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z609,(R (R Z4752 u84 84) u90 90),Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5321 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2453 u127 127),Z6954,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3737,(R (R Z7727 u44 44) u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R Z4940 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,Z5534,Z1817,Z1817⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7213 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4282 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1072,(R (R Z5071 u84 84) u124 124),Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R Z5809 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,Z7427,Z3318,Z3318⟩⟩,⟨⟨Z519,Z4539,Z519,Z519⟩,⟨(R Z1282 u90 90),(R Z5220 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2221,(R (R Z6845 u28 28) u47 47),Z2221,Z2221⟩,⟨Z3545,(R (R Z7594 u28 28) u47 47),Z3545,Z3545⟩⟩,⟨⟨Z649,(R Z4787 u90 90),Z649,Z649⟩,⟨(R u96 Z1584 96),(R Z5355 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2547 121),(R Z6994 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3787,(R (R Z7761 u28 28) u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4127 u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z897,Z4967,Z897,Z897⟩,⟨(R u98 Z1859 98),(R Z5575 u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7255 u28 28) u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,(R Z5103 u84 84),Z1103,Z1103⟩,⟨(R u56 (R u48 Z2047 48) 56),Z6734,(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,⟨Z3359,(R Z7479 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z547,Z4628,Z547,Z547⟩,⟨Z1372,Z5254,Z1372,Z1372⟩,⟨Z2240,(R Z6883 u52 52),Z2240,Z2240⟩,⟨Z3610,(R (R Z7627 u44 44) u47 47),Z3610,Z3610⟩⟩,⟨⟨Z689,(R Z4824 u124 124),Z689,Z689⟩,⟨(R u1 Z1674 1),(R (R Z5380 u90 90) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,(R Z7051 u52 52),Z2625,Z2625⟩,⟨Z3837,(R Z7824 u47 47),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R (R Z7852 u47 47) u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R Z4892 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1752 98),Z5443,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2659,(R Z7114 u44 44),Z2659,Z2659⟩⟩,⟨⟨(R Z294 u66 66),Z4200,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z964 u84 84),Z5012,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1909,Z5698,Z1909,Z1909⟩,⟨(R u121 Z2961 121),(R Z7303 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4383,Z440,Z440⟩,⟨(R u71 Z1158 71),(R Z5153 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z6788,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,(R Z7526 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z588,(R Z4716 u124 124),Z588,Z588⟩,⟨(R u30 Z1449 30),(R Z5290 u124 124),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2339,(R Z6922 u28 28),Z2339,Z2339⟩,⟨Z3707,(R (R Z7695 u28 28) u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4018,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z798 96),Z4923,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1790,Z5495,Z1790,Z1790⟩,⟨Z2735,(R Z7169 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4258 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,Z5047,Z1049,Z1049⟩,⟨Z1954,Z5755,Z1954,Z1954⟩,⟨(R u121 Z3059 121),Z7400,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4478,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u96 Z1210 96),(R Z5200 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u98 Z2171 98),Z6817,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z626,(R Z4757 u84 84),Z626,Z626⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5328 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z6964,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3758,(R Z7736 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,⟨(R u65 Z854 65),(R Z4944 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1845 98),(R Z5540 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 Z2826 56),Z7222,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4291 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R (R Z5077 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5826 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R Z7442 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z525,Z4566,Z525,Z525⟩,⟨Z1341,Z5226,Z1341,Z1341⟩,⟨Z2225,Z6864,Z2225,Z2225⟩,⟨Z3563,(R Z7601 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z653,(R Z4794 u90 90),Z653,Z653⟩,⟨(R u96 Z1637 96),(R (R Z5361 u90 90) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2556,(R Z7007 u52 52),Z2556,Z2556⟩,⟨Z3805,(R (R (R Z7766 u28 28) u47 47) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4134 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z915 u66 66) u90 90),Z4971,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1863,Z5653,Z1863,Z1863⟩,⟨(R (R Z2876 u120 120) u127 127),Z7273,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4338,Z387,Z387⟩,⟨(R Z1123 u94 94),(R Z5109 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6743,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3376,(R (R Z7486 u47 47) u52 52),Z3376,Z3376⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4635,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1377,Z5260,Z1377,Z1377⟩,⟨Z2277,Z6887,Z2277,Z2277⟩,⟨Z3627,(R Z7632 u52 52),Z3627,Z3627⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4841,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5388 u90 90) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2635 u52 52),(R Z7072 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3858,(R (R Z7830 u47 47) u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3939,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z4905 u84 84) u90 90),Z758,Z758⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5452 u124 124),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2663,(R Z7132 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z969,(R Z5019 u124 124),Z969,Z969⟩,⟨Z1920,Z5713,Z1920,Z1920⟩,⟨Z3018,Z7346,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4388,Z459,Z459⟩,⟨(R u71 Z1167 71),(R Z5168 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z6796 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3443,Z7552,Z3443,Z3443⟩⟩,⟨⟨Z592,Z4739,Z592,Z592⟩,⟨Z1484,Z5303,Z1484,Z1484⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6930 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3713,Z7712,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4043 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4928,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z5521,Z1797,Z1797⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7186 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4267 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5059 u84 84),Z1054,Z1054⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7409 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z500,Z4494,Z500,Z500⟩,⟨(R u57 Z1239 57),(R (R Z5206 u90 90) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z6833,Z2204,Z2204⟩,⟨Z3510,Z7583,Z3510,Z3510⟩⟩,⟨⟨Z632,(R (R Z4766 u84 84) u124 124),Z632,Z632⟩,⟨Z1564,(R Z5332 u90 90),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6975,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,(R Z7749 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,⟨Z875,(R (R Z4950 u90 90) u124 124),Z875,Z875⟩,⟨Z1849,Z5553,Z1849,Z1849⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7238 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4298 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1081 30),(R (R Z5082 u84 84) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2023 71),Z5853,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,(R (R Z7450 u28 28) u47 47),Z3337,Z3337⟩⟩,⟨⟨Z535,(R Z4582 u124 124),Z535,Z535⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2232,(R Z6874 u44 44),Z2232,Z2232⟩,⟨Z3570,(R Z7615 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u30 Z660 30),Z4814,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5367 u90 90),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7028 u47 47),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3826,Z7777,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z921,(R Z4977 u124 124),Z921,Z921⟩,⟨Z1874,(R Z5661 u124 124),Z1874,Z1874⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7281 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4352,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5127 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6753,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3385,(R Z7497 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z576,Z4675,Z576,Z576⟩,⟨Z1384,(R Z5266 u124 124),Z1384,Z1384⟩,⟨(R Z2292 u124 124),(R Z6891 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3647,(R Z7641 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z710 7),(R Z4847 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R (R Z5395 u90 90) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R Z7080 u52 52),Z2644,Z2644⟩,⟨Z3862,(R Z7835 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3986 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z773 48),(R Z4911 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1767,Z5458,Z1767,Z1767⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7143 u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z315 7),Z4238,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z982,(R Z5027 u124 124),Z982,Z982⟩,⟨Z1924,(R Z5723 u124 124),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z7359 u28 28) u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z467,Z4402,Z467,Z467⟩,⟨(R u71 Z1174 71),(R (R Z5185 u84 84) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z6804 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3469,(R Z7558 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z596,Z4746,Z596,Z596⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5315 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2449 u112 112),Z6940,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3719,Z7718,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z827 1),Z4933,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1813,Z5528,Z1813,Z1813⟩,⟨Z2761,(R Z7198 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4274 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1062,(R Z5065 u84 84),Z1062,Z1062⟩,⟨(R u7 Z1990 7),Z5802,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7418,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z4524,Z512,Z512⟩,⟨(R u121 Z1276 121),Z5214,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,(R Z6839 u28 28),Z2216,Z2216⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z641,Z4776,Z641,Z641⟩,⟨(R Z1574 u32 32),(R (R Z5338 u90 90) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2538 121),(R Z6982 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3778,(R Z7754 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4115 u124 124),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z879,Z4956,Z879,Z879⟩,⟨(R u98 Z1855 98),Z5561,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u63 Z2836 63),(R Z7250 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4307 u90 90) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,(R Z5091 u84 84),Z1088,Z1088⟩,⟨(R u56 (R u48 Z2038 48) 56),Z6713,(R u56 (R u48 Z2038 48) 56),(R u56 (R u48 Z2038 48) 56)⟩,⟨Z3352,(R Z7459 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z543,Z4607,Z543,Z543⟩,⟨(R Z1365 u28 28),Z5249,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2236,(R (R Z6879 u44 44) u52 52),Z2236,Z2236⟩,⟨Z3591,(R Z7623 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u30 Z669 30),Z4818,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5374 u90 90),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u98 Z2596 98),(R Z7036 u52 52),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3830,(R (R Z7791 u44 44) u47 47),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z268,(R Z4175 u84 84),Z268,Z268⟩,⟨Z935,Z4997,Z935,Z935⟩,⟨Z1894,Z5675,Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z7286,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4362 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R (R Z5136 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z6762 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,(R Z7510 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z580,(R Z4688 u124 124),Z580,Z580⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6896,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3661,Z7667,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R Z4857 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1739 98),(R Z5408 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2648,(R Z7091 u44 44),Z2648,Z2648⟩,⟨Z3868,(R Z7842 u52 52),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7848 u52 52),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z4874 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1746 98),Z5426,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2656,(R Z7104 u47 47),Z2656,Z2656⟩⟩,⟨⟨Z288,(R Z4191 u90 90),Z288,Z288⟩,⟨Z954,Z5007,Z954,Z954⟩,⟨Z1903,Z5693,Z1903,Z1903⟩,⟨(R u121 Z2955 121),(R Z7297 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5144 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z6780,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3424,(R Z7518 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z585,(R Z4704 u124 124),Z585,Z585⟩,⟨(R u96 Z1426 96),Z5286,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,⟨Z3672,(R Z7692 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z790 96),(R (R Z4919 u84 84) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1782,Z5476,Z1782,Z1782⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7165 u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4254 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5042,Z1032,Z1032⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5741 u124 124),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R (R Z7392 u44 44) u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4416 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u56 Z1195 56),(R Z5197 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z6814 u44 44),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3495,(R (R Z7564 u47 47) u52 52),Z3495,Z3495⟩⟩,⟨⟨Z620,(R Z4753 u84 84),Z620,Z620⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5322 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48) u64 64),(R Z6955 u44 44),(R (R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2475 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨Z3738,(R (R Z7728 u44 44) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R Z4941 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1073,(R (R Z5073 u84 84) u90 90),Z1073,Z1073⟩,⟨(R u71 Z2012 71),(R Z5812 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R Z7434 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z520,(R Z4546 u124 124),Z520,Z520⟩,⟨(R u30 Z1294 30),Z5223,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2222,(R (R Z6846 u28 28) u52 52),Z2222,Z2222⟩,⟨Z3546,(R (R Z7595 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨Z650,(R Z4788 u90 90),Z650,Z650⟩,⟨(R u96 Z1585 96),(R Z5357 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2548 121),(R (R Z6997 u28 28) u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3789,(R Z7762 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4128 u84 84) u90 90),Z194,Z194⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z4968,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1860 98),Z5577,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7256 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4326,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R Z5104 u84 84),Z1105,Z1105⟩,⟨(R u56 (R u48 Z2050 48) 56),Z6735,(R u56 (R u48 Z2050 48) 56),(R u56 (R u48 Z2050 48) 56)⟩,⟨Z3372,(R Z7481 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z548,Z4630,Z548,Z548⟩,⟨Z1373,(R Z5256 u124 124),Z1373,Z1373⟩,⟨Z2241,Z6884,Z2241,Z2241⟩,⟨Z3611,(R (R Z7628 u44 44) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R Z699 u94 94),Z4838,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5382 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,(R Z7058 u28 28),Z2629,Z2629⟩,⟨Z3839,(R Z7825 u52 52),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z4896 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1755 98),Z5448,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2660,(R Z7118 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u66 66),Z4211,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z966 u84 84),Z5015,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R Z5700 u124 124),Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,Z4384,Z452,Z452⟩,⟨(R u71 Z1161 71),(R (R Z5155 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z6789 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3430,(R (R Z7527 u28 28) u44 44),Z3430,Z3430⟩⟩,⟨⟨Z589,Z4734,Z589,Z589⟩,⟨(R u30 Z1450 30),Z5298,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6925,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3708,(R Z7696 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z801 96),Z4925,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1791,(R Z5497 u124 124),Z1791,Z1791⟩,⟨Z2738,(R (R Z7170 u47 47) u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1050,(R Z5049 u124 124),Z1050,Z1050⟩,⟨(R u98 Z1957 98),(R Z5759 u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z3060 121),(R Z7401 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,Z4482,Z493,Z493⟩,⟨(R u96 Z1222 96),(R Z5202 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u98 Z2177 98),(R Z6819 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z628,(R Z4758 u84 84),Z628,Z628⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5329 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2507,Z6966,Z2507,Z2507⟩,⟨Z3759,(R (R Z7737 u28 28) u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z158,Z4082,Z158,Z158⟩,⟨(R u65 Z856 65),(R Z4946 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1846 98),Z5546,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7224 u47 47),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4294 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,(R (R Z5078 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,(R Z7446 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z526,Z4570,Z526,Z526⟩,⟨Z1352,Z5227,Z1352,Z1352⟩,⟨Z2226,(R Z6866 u47 47),Z2226,Z2226⟩,⟨Z3564,(R Z7603 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z654,(R Z4795 u90 90),Z654,Z654⟩,⟨(R u96 Z1638 96),(R Z5363 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,Z7017,Z2560,Z2560⟩,⟨Z3806,(R (R Z7767 u28 28) u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4135 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z4973,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1864,Z5655,Z1864,Z1864⟩,⟨(R Z2877 u127 127),(R Z7275 u47 47),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4347,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5110 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2078 u112 112),(R Z6744 u44 44),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z573,(R Z4642 u124 124),Z573,Z573⟩,⟨Z1378,Z5262,Z1378,Z1378⟩,⟨Z2283,Z6888,Z2283,Z2283⟩,⟨Z3642,(R Z7633 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4843,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5391 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2640,Z7075,Z2640,Z2640⟩,⟨Z3859,(R Z7831 u47 47),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3967 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u48 Z762 48),(R Z4907 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u98 (R Z1763 u66 66) 98),Z5454,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2664,(R (R Z7133 u28 28) u44 44),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z305 7),Z4224,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z971,Z5021,Z971,Z971⟩,⟨Z1921,(R Z5715 u124 124),Z1921,Z1921⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7355 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z460,Z4391,Z460,Z460⟩,⟨(R u71 Z1169 71),(R (R Z5170 u84 84) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6799,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3445,(R Z7554 u47 47),Z3445,Z3445⟩⟩,⟨⟨Z593,Z4740,Z593,Z593⟩,⟨Z1485,(R Z5305 u124 124),Z1485,Z1485⟩,⟨Z2438,Z6931,Z2438,Z2438⟩,⟨Z3715,Z7713,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R Z4044 u124 124),Z88,Z88⟩,⟨(R u1 Z817 1),Z4929,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z5522,Z1799,Z1799⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4268 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,(R Z5061 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R Z5781 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7412,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4495,Z503,Z503⟩,⟨(R u57 Z1244 57),Z5208,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,Z6834,Z2209,Z2209⟩,⟨Z3512,(R Z7584 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z635,(R Z4768 u90 90),Z635,Z635⟩,⟨(R u63 Z1566 63),(R Z5334 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2524 57),(R Z6978 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3763,(R (R Z7750 u28 28) u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,Z4102,Z164,Z164⟩,⟨Z876,Z4952,Z876,Z876⟩,⟨Z1850,Z5554,Z1850,Z1850⟩,⟨(R u56 Z2832 56),Z7241,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4299 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,(R (R Z5083 u84 84) u90 90),Z1082,Z1082⟩,⟨Z2024,(R Z5855 u124 124),Z2024,Z2024⟩,⟨Z3339,(R (R Z7451 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨Z538,(R Z4583 u124 124),Z538,Z538⟩,⟨Z1361,(R Z5233 u124 124),Z1361,Z1361⟩,⟨Z2233,(R Z6875 u47 47),Z2233,Z2233⟩,⟨Z3572,(R Z7616 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z663,Z4815,Z663,Z663⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5368 u90 90),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7029 u52 52),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3827,(R Z7780 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z922,Z4991,Z922,Z922⟩,⟨Z1879,Z5667,Z1879,Z1879⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7283 u44 44),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4354,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6754 u28 28),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3386,(R Z7499 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z577,Z4676,Z577,Z577⟩,⟨Z1386,Z5269,Z1386,Z1386⟩,⟨(R (R Z2293 u112 112) u124 124),Z6892,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3649,(R Z7647 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z713 7),Z4850,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5403 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z7082,Z2645,Z2645⟩,⟨Z3863,(R (R Z7837 u44 44) u47 47),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 Z776 48),(R Z4913 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1768,Z5460,Z1768,Z1768⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7144,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),Z4239,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z5030,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1928,Z5727,Z1928,Z1928⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7360 u28 28) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z470,Z4407,Z470,Z470⟩,⟨(R u71 Z1175 71),(R (R Z5188 u84 84) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,(R Z6808 u28 28),Z2131,Z2131⟩,⟨Z3470,(R Z7559 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z597,Z4747,Z597,Z597⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5316 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6941,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3722,(R Z7721 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),(R Z4935 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5530 u124 124),Z1814,Z1814⟩,⟨Z2764,(R Z7200 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),(R Z4275 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1064,(R Z5067 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1993 7),Z5803,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7420 u47 47),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z514,Z4531,Z514,Z514⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z6841 u28 28),Z2217,Z2217⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z644,Z4778,Z644,Z644⟩,⟨(R u96 Z1580 96),(R Z5352 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R (R Z7757 u28 28) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4116 u124 124),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z880,Z4958,Z880,Z880⟩,⟨(R u98 Z1856 98),(R Z5564 u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u63 Z2842 63),(R Z7252 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4308 u90 90) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1090 30),(R Z5094 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u48 Z2041 48),Z6716,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3353,(R Z7471 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z544,Z4608,Z544,Z544⟩,⟨Z1368,Z5250,Z1368,Z1368⟩,⟨Z2237,(R Z6880 u44 44),Z2237,Z2237⟩,⟨Z3594,(R Z7624 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z679,Z4820,Z679,Z679⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5376 u90 90),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u98 Z2602 98),Z7042,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3831,(R (R Z7792 u44 44) u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z269,(R Z4176 u84 84),Z269,Z269⟩,⟨Z938,Z4998,Z938,Z938⟩,⟨Z1897,Z5676,Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R (R Z7287 u44 44) u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4363 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z5138 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6764,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3413,(R Z7512 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z581,Z4695,Z581,Z581⟩,⟨Z1390,(R Z5275 u124 124),Z1390,Z1390⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6897 u44 44),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3663,Z7668,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1740 98),(R (R Z5410 u90 90) u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2649,(R Z7093 u52 52),Z2649,Z2649⟩,⟨Z3875,(R (R Z7843 u44 44) u47 47),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39766 ok39766)
