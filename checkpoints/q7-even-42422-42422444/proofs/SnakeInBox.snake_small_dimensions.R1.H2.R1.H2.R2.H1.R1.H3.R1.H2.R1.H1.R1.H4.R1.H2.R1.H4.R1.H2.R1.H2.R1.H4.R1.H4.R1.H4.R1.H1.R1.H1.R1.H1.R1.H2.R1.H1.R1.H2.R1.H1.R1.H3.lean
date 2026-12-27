import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40915 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408201) (lf 909831590682116158) (lf 155653)) (node (lf 10994736881380318601250) (lf 9372062976718496792620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 58829979639883) (lf 138004682096662) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755045) (lf 936849886958714892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 8633995070778330677320) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 1130512369530224682) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 8191291198819703324692) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 48930482233353) (lf 116559775957036) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 9371972926716181774420) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1130534363923857512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105589) (lf 909811793030365210) (lf 2105589) (lf 2105589))) (node (node (lf 1008911880453079192) (lf 125359358771296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14161633475) (lf 1130517864806744072) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 792708307113869320) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178773) (lf 828755801064947750) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 1071971072872398928) (lf 1409359877)) (node (lf 1417261) (lf 8412670162993851039802) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 1130494776672829472) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080093896) (lf 720657306387398676) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805715085) (lf 7084324427007554584600) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 8486529204579442917448) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 1130514568956166192) (lf 1745107) (lf 1745107)) (node (lf 1007667) (lf 101166210138134) (lf 1007667) (lf 1007667))) (node (node (lf 1270064574955216914) (lf 126456320278586) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 140200686117039) (lf 9371999951612480929882) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956382669815962) (lf 8559955857719852957704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529118) (lf 828759099197227040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476983971) (lf 2080894) (lf 11476983971) (lf 11476983971)) (node (lf 15369609349) (lf 1103478675124649996) (lf 15369609349) (lf 15369609349)) (node (lf 7181475939) (lf 8560181037701221892104) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 7453340380972290916390) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 8560199086184591867974) (lf 1677860873)) (node (lf 97318390243469) (lf 9150639005135377612858) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1130496975964553252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411962027) (lf 7453223277486374420500) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 9371900864724097204300) (lf 12819308711) (lf 12819308711)) (node (lf 1531274456747122708) (lf 138003608961118) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2040053) (lf 1044943972181000214) (lf 2040053) (lf 2040053))) (node (node (lf 2080595991) (lf 112163608428616) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 136354743648356) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690034767) (lf 6051252706886319079432) (lf 53332690034767) (lf 53332690034767)) (node (lf 17248821441) (lf 936836689329520672) (lf 17248821441) (lf 17248821441))) (node (node (lf 125355869642914) (lf 9371846803936382615596) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486189767) (lf 1130496974890811412) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568226422340206628) (lf 6493920523659648335884) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309867) (lf 8560081977201117233194) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1207006484530069517) (lf 3449251) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7449485359) (lf 116561118134336) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1130507971215212582) (lf 13893198023) (lf 13893198023)) (node (lf 15906726093) (lf 8560081965106489327636) (lf 15906726093) (lf 15906726093))) (node (node (lf 116558434312324) (lf 9371900836136794882072) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909018) (lf 136353133035596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865689) (lf 1130531063107223622) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 7453232287984164061210) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293657) (lf 139651667968076) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 1130488177992351752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202833862815) (lf 8560027915313891016712) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211529) (lf 7453277329477995986980) (lf 3211529) (lf 3211529))) (node (node (lf 7046750217) (lf 9150566939844758159404) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485877768) (lf 137999446966294) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61029808136231) (lf 6125057699778824273932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 101166881636400) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 936857586492899398) (lf 548883)) (node (lf 102815948431523) (lf 9150449853951027707962) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328519692063703115) (lf 1130496975293464602) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8121032807) (lf 855760900920426508) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 8634031099575349706824) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 1130525563669954602) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983758) (lf 855768595756695574) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 101715094446217) (lf 126455380754476) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705583) (lf 128657088397396) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350171) (lf 7453115184498247565320) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007277) (lf 1071941381092212762) (lf 2007277) (lf 2007277))) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 15369576643) (lf 1103509461182251016) (lf 15369576643) (lf 15369576643)) (node (lf 141302345490641) (lf 909828288926007304) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 7305703377987562766374) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1071984267011932264) (lf 2483200005)) (node (lf 59926403964941) (lf 9371900854828492554298) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921869) (lf 1130507970812559392) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084363) (lf 81369766215700) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 11879456905) (lf 8412490000317058220056) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 9371981927318366765128) (lf 417811) (lf 417811)) (node (lf 1794259) (lf 138000521166896) (lf 1794259) (lf 1794259)) (node (lf 13651140118577370775602) (lf 891809487940616214) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 9371972933313251541088) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 747672307484508168) (lf 6241869901) (lf 6241869901)) (node (lf 141304358756543) (lf 101165807894560) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15235113123) (lf 8633913990591875072044) (lf 15235113123) (lf 15235113123)) (node (lf 1026932878649868420) (lf 1130512367516958732) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15772459235) (lf 8560199052099731406856) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 7674755353052736733222) (lf 3244321) (lf 3244321)))) (node (node (node (lf 84122371432581) (lf 3457387) (lf 8560289158177139441734) (lf 84122371432581)) (node (lf 103915460010125) (lf 9372062984415078187066) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1130514568150859812) (lf 6376005711) (lf 6376005711)) (node (lf 9224444023324234498218) (lf 6494001592850987663380) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161240211) (lf 8265060162915189489688) (lf 14161240211) (lf 14161240211)) (node (lf 12349489318) (lf 9150566957436944203852) (lf 12349489318) (lf 12349489318)) (node (lf 1098999269653364884) (lf 1130512370872401982) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147495) (lf 114355115524118) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 136354877866086) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825364451359) (lf 7305631303900850290696) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139))) (node (node (lf 125355869642884) (lf 112161729380396) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177416278210) (lf 1130512368053829652) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 128108474425509) (lf 7453151215494289850380) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178801) (lf 7453340383171314171946) (lf 3178801) (lf 3178801)))) (node (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243495) (lf 9150566950839874437184) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 909818392448942118) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 999900282278887444) (lf 15906480301) (lf 15906480301))) (node (node (lf 152834129723415) (lf 8634085116382599184408) (lf 152834129723415) (lf 152834129723415)) (node (lf 105015911276699) (lf 8634058127770183745620) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 1130525565817438282) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007675) (lf 7453277323980437848090) (lf 1007675) (lf 1007675))) (node (node (lf 10625756967207516225552) (lf 126458065109076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 1103473177297993736) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 7453232278088559411208) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 909828290805055524) (lf 3178765) (lf 3178765))) (node (node (lf 7046832137) (lf 9150593961442522431532) (lf 7046832137) (lf 7046832137)) (node (lf 13490512009) (lf 138000118136854) (lf 13490512009) (lf 13490512009)) (node (lf 131407277777095) (lf 828753600296828940) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 855780692129726512) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 936859785516154954) (lf 1335429)) (node (lf 129204361715875) (lf 7822338323837052616762) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410282221763) (lf 1130512368456482842) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032777) (lf 909804096448970764) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957261) (lf 119856968712216) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 8634058121173113978952) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 134702523875376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144045712428351662) (lf 738678302235164694) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 101165808427156) (lf 139649520484396) (lf 101165808427156) (lf 101165808427156)) (node (lf 11732696719070832476190) (lf 9372062998708729348180) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066955) (lf 5903624711100845686792) (lf 122610245066955) (lf 122610245066955)) (node (lf 1941693) (lf 738678305724858400) (lf 1941693) (lf 1941693))) (node (node (lf 6644080675) (lf 1867876) (lf 6644080675) (lf 6644080675)) (node (lf 14295867593) (lf 1103463281961631756) (lf 14295867593) (lf 14295867593)) (node (lf 1153045214564942032) (lf 1071957875511640072) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122437) (lf 3211615) (lf 8560181067388035842110) (lf 1122437)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1130517866417356832) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076801067) (lf 6051252713483388846100) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14027202705) (lf 7527109335172172431384) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 139651399532616) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1103512762401538096) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 111063023042582) (lf 2007219) (lf 2007219))) (node (node (lf 119859250970779) (lf 119859653066816) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325151) (lf 9371999954911015813216) (lf 17114325151) (lf 17114325151)) (node (lf 15101305051) (lf 855758700152012808) (lf 15101305051) (lf 15101305051)) (node (lf 1153061709118423230) (lf 855771896036704288) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 3020202019) (lf 9150449846254446313516) (lf 3020202019) (lf 3020202019)) (node (lf 1630279) (lf 1103509461450686476) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 999873890375893000) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 8781559997477323096102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900803498022609028) (lf 3482023) (lf 999910174259609674) (lf 900803498022609028)) (node (lf 8707655931444491223180) (lf 9150485886046581620800) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1103509463061299236) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 747678907909849108) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 9371864807339775852568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 125358016593996) (lf 16711688377) (lf 16711688377)) (node (lf 1720518) (lf 1130525565012131902) (lf 1720518) (lf 1720518)) (node (lf 206716307161192) (lf 1044957166320730134) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 9372063010803357253738) (lf 106115557171361) (lf 106115557171361)) (node (lf 12913288357382577569822) (lf 8560009900915381501960) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260675) (lf 747687704002871332) (lf 3260675) (lf 3260675))) (node (node (lf 15503515811) (lf 8412670155297269645356) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1130517865612050452) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 8559955859918876213260) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8191264189316566958122) (lf 3391797) (lf 3391797)))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 134701315194918) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 8560145015501272629268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13745439023113) (lf 9150611964845915668504) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 8412724220483030745172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1130531063778312272) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 101165405241370) (lf 2056379) (lf 2056379))) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (node (lf 11880144581317376917571) (lf 1130500272620437512) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 53332690051105) (lf 6494019600652427411464) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293453) (lf 1071957877390688292) (lf 3293453) (lf 3293453))) (node (node (lf 25841543503907) (lf 9371972904725949218860) (lf 25841543503907) (lf 25841543503907)) (node (lf 15638077641) (lf 138001460477974) (lf 15638077641) (lf 15638077641)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522881) (lf 909823887658270768) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1071967774337515594) (lf 1597603)) (node (lf 1053937981860438178) (lf 8633995063081749282874) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 981897982156300482) (lf 1130531060154433562) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835899593) (lf 936825694213242892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288604689) (lf 128653061865496) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 8634085142770878251080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 1103490772168654896) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 1044923081459761174) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 126458467762266) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956933029675210) (lf 7010429355525432049672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826975227999) (lf 747685504979615776) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (node (lf 14295834757) (lf 1103472078054785036) (lf 14295834757) (lf 14295834757)) (node (lf 1153045214564843680) (lf 855758701897170952) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162395) (lf 101166210547750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 936853182003937342) (lf 11074183301)) (node (lf 103915460059301) (lf 125356808634426) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513101) (lf 1130531060557086752) (lf 15906513101) (lf 15906513101)) (node (lf 131407546245291) (lf 7674566191972782178324) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812111379) (lf 7822320290746845429784) (lf 1812111379) (lf 1812111379)) (node (lf 20669939732) (lf 8486457149184428113996) (lf 20669939732) (lf 20669939732)) (node (lf 51133264076821) (lf 134703731900490) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 104459510726678) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 128655746220096) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 126459138850916) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 6051225685288554807304) (lf 15101305037) (lf 15101305037)) (node (lf 17249067233) (lf 8560181050895361425440) (lf 17249067233) (lf 17249067233))) (node (node (lf 6778363941) (lf 8265042159511796252716) (lf 6778363941) (lf 6778363941)) (node (lf 1468229558850879559) (lf 1103472078591655956) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8634112179769926238370) (lf 5903624713299868942348) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162411) (lf 1044926379995103270) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1071978764487606360) (lf 1155085)) (node (lf 1433647) (lf 8633995066380284166208) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1130500274633703462) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 765693306419363860) (lf 7315693645) (lf 7315693645))) (node (node (lf 954846693886673028) (lf 8486457120597125791768) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1130514570432561222) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200461544) (lf 8560009910810986151962) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 999903581619609754) (lf 125358016593996) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197695649) (lf 1103463281693196296) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321423) (lf 7305649318299359805448) (lf 15101321423) (lf 15101321423)) (node (lf 3449251) (lf 765702102512386084) (lf 3449251) (lf 3449251))) (node (node (lf 2617548809) (lf 9371900847131911159852) (lf 2617548809) (lf 2617548809)) (node (lf 57730333810761) (lf 1130531059751780372) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 7453178237092054122508) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 1044928579018358826) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1216014783430770704) (lf 3539325) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1130534359494672422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503584176538181550126) (lf 8191264177221939052564) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 48929945346057) (lf 136349643374616) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559227) (lf 9150593983432754987092) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 138004682096728) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105595) (lf 8191210137324945391642) (lf 2105595) (lf 2105595))) (node (node (lf 123708011454617) (lf 128657491050586) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 1130512367248523272) (lf 1859779) (lf 1859779)) (node (lf 53332555800609) (lf 828759097586614280) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 8560199067492894195748) (lf 3244303) (lf 3244303))) (node (node (lf 58827831894059) (lf 9150638997438796218412) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044949476249747592) (lf 16845045782) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166999206) (lf 7453277316283856453644) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 936845485422542896) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 104465953390654) (lf 286725)) (node (lf 96218878664867) (lf 8043645209526441345082) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829979607107) (lf 1130491477735243802) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731273498697) (lf 101164465717260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1130514568553513002) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 8560226080294565445652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573015638421438472) (lf 119858310889516) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823350956091) (lf 126458065109076) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 5460866824533992112136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105581) (lf 8560199061995336056858) (lf 2105581) (lf 2105581))) (node (node (lf 1008911880453079184) (lf 126458870415456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 134699301928968) (lf 15235375299) (lf 15235375299)) (node (lf 12986944727638820388896) (lf 8560081958509419560968) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195157) (lf 7453250308979743342630) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 122058139484248) (lf 2483101701)) (node (lf 26941055131685) (lf 8634031091878768312378) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1130496975696117792) (lf 1679437) (lf 1679437)) (node (lf 136355080077512) (lf 101165002047508) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879456909) (lf 7379472332187444281368) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 125357748158536) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1103496269726875696) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 909818389160312854) (lf 811091) (lf 811091))) (node (node (lf 1270064576834289691) (lf 128655343566906) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 140200686117023) (lf 136354072559706) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 693629111150755848) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 7453277327278972731424) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013854883) (lf 139654620758136) (lf 12013854883) (lf 12013854883)) (node (lf 15369674885) (lf 1130500272888872972) (lf 15369674885) (lf 15369674885)) (node (lf 7181492323) (lf 7674755336560062316552) (lf 7181492323) (lf 7181492323)) (node (lf 3326235) (lf 855775194571587622) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4899086345) (lf 3391845) (lf 936857580050448454) (lf 4899086345)) (node (lf 130304007577765) (lf 9371999934020294885434) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 7674584206371291693076) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 9150485864056349065240) (lf 12013707411) (lf 12013707411)) (node (lf 12819259559) (lf 8265123241897275113548) (lf 12819259559) (lf 12819259559)) (node (lf 14832804051) (lf 134705745166440) (lf 14832804051) (lf 14832804051)) (node (lf 2007269) (lf 936859778536783894) (lf 2007269) (lf 2007269))) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 139653278580836) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701915) (lf 6125039683181291503624) (lf 69825498701915) (lf 69825498701915)) (node (lf 1157564758855778496) (lf 8560226086891635212320) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1026915284114751620) (lf 7822338316140471222316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 1103478675661520916) (lf 15503794375) (lf 15503794375)) (node (lf 1603338648727339044) (lf 828743704692031500) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3326251) (lf 909828291207708714) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 9150539929242110165056) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1103490771497566246) (lf 14966972619) (lf 14966972619)) (node (lf 15906726061) (lf 855785094202769428) (lf 15906726061) (lf 15906726061))) (node (node (lf 1252017190694215698) (lf 8634058094784834912280) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 105016045559979) (lf 139651667968076) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 1130534361642156102) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 747682206444732442) (lf 1040507) (lf 1040507))) (node (node (lf 53330676293649) (lf 119860995244116) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595480224) (lf 1130491476527284232) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967070927) (lf 6494001586253917896712) (lf 14967070927) (lf 14967070927)) (node (lf 3227913) (lf 792723700276658212) (lf 3227913) (lf 3227913))) (node (node (lf 3288637449) (lf 8412724198492798189612) (lf 3288637449) (lf 3288637449)) (node (lf 12101532535098593320968) (lf 134701180551190) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407277777123) (lf 7453223273088327909388) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244351) (lf 1044936280431722544) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 108863999901766) (lf 548899)) (node (lf 129204227498147) (lf 7822320309438543102010) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328519692063694914) (lf 1130500273828397082) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66527500738633) (lf 7453376395475658784780) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 116561655005256) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556881) (lf 1103509463463952426) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983726) (lf 909811792090447894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715631349897) (lf 128654404042796) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732417495893935505438) (lf 9371999948313946046548) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 121510733439179) (lf 630578720528236552) (lf 121510733439179) (lf 121510733439179)) (node (lf 2007261) (lf 6125057710773940551712) (lf 2007261) (lf 2007261))) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (node (lf 14295867587) (lf 1130531058946473992) (lf 14295867587) (lf 14295867587)) (node (lf 123710025113761) (lf 936849886690279432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 7453277330577507614758) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 7453376422963449479230) (lf 9463472261)) (node (lf 26941055082509) (lf 8265123232001670463546) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 1130512368859136032) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030211084331) (lf 7453178241490100633620) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14026940553) (lf 94568200896536) (lf 14026940553) (lf 14026940553)) (node (lf 1532083) (lf 128656283091016) (lf 1532083) (lf 1532083)) (node (lf 1728707) (lf 1130525564072607792) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 909823886718533654) (lf 2056437) (lf 2056437))) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 126458870415456) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321749) (lf 765686706262425608) (lf 6510321749) (lf 6510321749)) (node (lf 140203773386943) (lf 1044936279357980704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696379524) (lf 1130514566540247052) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15369789635) (lf 8781559980984648679432) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 909818390100131878) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 8781695123058330501190) (lf 110511187370117)) (node (lf 130303739076749) (lf 7822320312737077985344) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1103496268921569316) (lf 7449747535) (lf 7449747535)) (node (lf 9224444023324234301610) (lf 828753600833699860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 945853788618653843) (lf 8412634115505134338072) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12752191654) (lf 9371927886321861476428) (lf 12752191654) (lf 12752191654)) (node (lf 14967005383) (lf 1130514569895690302) (lf 14967005383) (lf 14967005383)) (node (lf 8523800679) (lf 1044949469739221014) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 139653412798566) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 7453205256490795139080) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1103492969312894996) (lf 1646665) (lf 1646665)) (node (lf 15906676963) (lf 7674512144379207122956) (lf 15906676963) (lf 15906676963)) (node (lf 3211569) (lf 8560181056392919564330) (lf 3211569) (lf 3211569)))) (node (node (node (lf 112161729937549) (lf 3219847) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1130514568285077542) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 1044936278552674324) (lf 1957999) (lf 1957999))) (node (node (lf 152834129715218) (lf 123155503644696) (lf 152834129715218) (lf 152834129715218)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691792317210304249880) (lf 1130534361910591562) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 792718202718519322) (lf 2089211) (lf 2089211))) (node (node (lf 87046201075363972919787536) (lf 128657088397396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1130494775062216712) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 7674593206973476683784) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 936849888569327652) (lf 3195149) (lf 3195149))) (node (node (lf 1333122667527847944) (lf 9371954890327439704108) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 128107132035271) (lf 134701985955862) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777063) (lf 7453232280287582666764) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 7453376415266868084784) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 111063023157322) (lf 1597573)) (node (lf 129205167055019) (lf 8265060181606887161914) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 909811795379175450) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835916005) (lf 8191264172823892541452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 123155503644696) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 119860189937736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 138001058758704) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9372022478413690945710) (lf 101165807435798) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101165338624136) (lf 105565599039546) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575611) (lf 8634085152666482901082) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 6124985639985762959368) (lf 122610245066907) (lf 122610245066907)) (node (lf 1810621) (lf 8560027928508030550048) (lf 1810621) (lf 1810621))) (node (node (lf 2886000675) (lf 136354743648356) (lf 2886000675) (lf 2886000675)) (node (lf 15369609417) (lf 1130484879725854732) (lf 15369609417) (lf 15369609417)) (node (lf 1013431976714698912) (lf 7305766411889671651336) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 7674755366246876266558) (lf 10000375941)) (node (lf 103915728511147) (lf 9150566947541339553850) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832738507) (lf 137999447425056) (lf 14832738507) (lf 14832738507)) (node (lf 61030076604459) (lf 6493974571253223391252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 9372062992111659581512) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1130534360165761072) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 12348751894) (lf 2056419) (lf 2056419))) (node (node (lf 119859250946194) (lf 123158187999296) (lf 119859250946194) (lf 119859250946194)) (node (lf 9371810785588751483038) (lf 136354475212896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832853205) (lf 909801896485765128) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099197104318) (lf 8191210140623480274976) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 368677) (lf 7527172396562072010796) (lf 368677) (lf 368677)) (node (lf 56630151012419) (lf 1130534357749841932) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007331) (lf 1044909887320686600) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 936839987864404006) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109960827576452) (lf 3359091) (lf 1044946171204403274) (lf 109960827576452)) (node (lf 8707709976289488486540) (lf 7822338327135587500096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1130534359360454692) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 8560036929110215540756) (lf 7315742821) (lf 7315742821))) (node (node (lf 117108257235091) (lf 8043735262827291246616) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 9150611993433217990732) (lf 16711622809) (lf 16711622809)) (node (lf 1818822) (lf 1103509464806129726) (lf 1818822) (lf 1818822)) (node (lf 206716307161176) (lf 828750302701420570) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12819095707) (lf 116561923440716) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 139654620758136) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321435) (lf 6125057697579801018376) (lf 15101321435) (lf 15101321435)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 15503581351) (lf 8634031084182186917932) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 134700107235348) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 8781316788803793485836) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 8560199070791429079082) (lf 3424565) (lf 3424565)))) (node (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 9371981922920320254016) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 137999850078246) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 7674737328758622568468) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 48929945346069) (lf 126454038577176) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150619963546) (lf 8486511196778003169364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52233044189211) (lf 1130534362313244752) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007725) (lf 1044936278955327514) (lf 1007725) (lf 1007725))) (node (node (lf 123708011454623) (lf 123159932829786) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 138001058430984) (lf 1630403) (lf 1630403)) (node (lf 53332690018385) (lf 828755799051681800) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 7453340379872779288612) (lf 3326221) (lf 3326221))) (node (node (lf 32438747504683) (lf 126455380754476) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 138001997414422) (lf 14027399305) (lf 14027399305)) (node (lf 127008828350631) (lf 765688908372852748) (lf 127008828350631) (lf 127008828350631)) (node (lf 3547567) (lf 8191264192615101841456) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 106663500726404) (lf 3490133) (lf 114361558040656) (lf 106663500726404)) (node (lf 1053944579064430763) (lf 112162668904506) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576194228418) (lf 1130534358689366042) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136355080093924) (lf 999876089399148556) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436088337) (lf 1245208) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 123158724870216) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 1130512369932877872) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 909817289648668694) (lf 974899) (lf 974899))) (node (node (lf 50031738740763) (lf 119859250413626) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 9371981937213971415130) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956933029675162) (lf 7453151213295266594824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826975227967) (lf 8560036935707285307424) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11476967587) (lf 1917034) (lf 11476967587) (lf 11476967587)) (node (lf 15369576581) (lf 1130493675819008012) (lf 15369576581) (lf 15369576581)) (node (lf 1153045214430625952) (lf 7453376393276635529224) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1220741) (lf 3408225) (lf 8191291221909447508030) (lf 1220741)) (node (lf 95119232770189) (lf 8634112156672061128762) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 1130534359092019232) (lf 14027432077) (lf 14027432077)) (node (lf 130307900334283) (lf 720657310145576980) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1812127763) (lf 8265042148516679974936) (lf 1812127763) (lf 1812127763)) (node (lf 20669825044) (lf 8634031101774372962380) (lf 20669825044) (lf 20669825044)) (node (lf 1531274456747122770) (lf 138002266783818) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1859763) (lf 999903577189629974) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 1572928) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 9371981942711529554020) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832804045) (lf 6272586614173472079880) (lf 14832804045) (lf 14832804045)) (node (lf 17249067201) (lf 7674755349754201849888) (lf 17249067201) (lf 17249067201))) (node (node (lf 125905692565667) (lf 8633977040986658373676) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229558850871362) (lf 1130493676355878932) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 828759099868315690) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1206988890464952324) (lf 3375481) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3288719403) (lf 9150503900445091135552) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 134702523793446) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 7453277320681902964756) (lf 7315693613) (lf 7315693613))) (node (node (lf 116558434312338) (lf 8634031073187070640152) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576050203) (lf 9371981929517390020684) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 1130517868967493702) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754200461496) (lf 7453223280784909303834) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1318945) (lf 128656551526476) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 1130484879457419272) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114603743) (lf 7453223270889304653832) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 8560054952304818077732) (lf 3514795) (lf 3514795))) (node (node (lf 7046750245) (lf 8486484153190006341676) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852041) (lf 1130534358286712852) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 693631314334793740) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 1130500274902138922) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773485287) (lf 8560199058696801173524) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619751945) (lf 139648178307096) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107373) (lf 9371954912317672259668) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 1130531064717836382) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056429) (lf 7453376403172240179226) (lf 2056429) (lf 2056429))) (node (node (lf 123708011454609) (lf 1785946) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 1103492968507588616) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 7305703361494888349704) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 8560226089090658467876) (lf 3260687) (lf 3260687))) (node (node (lf 10994520702001000833058) (lf 9371999926323713490988) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1663051) (lf 138003608223766) (lf 1663051) (lf 1663051)) (node (lf 1044962122311188646) (lf 792710506137124876) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227975) (lf 8560226095687728234544) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 1044939579503476798) (lf 548869)) (node (lf 102816082665643) (lf 8633941019886220738618) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500821782594) (lf 1130493676758532122) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7047274597) (lf 1044936278015803404) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695919) (lf 94568200896536) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 8265096218100487585864) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1130517867088445482) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 8781587009179482718228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954912905) (lf 123156845821996) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956079) (lf 9150621005030519259220) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825607806998102042) (lf 6051162634893771505672) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105565) (lf 999883785980543002) (lf 2105565) (lf 2105565))) (node (node (lf 8265006124671624741008) (lf 128657893703776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758963907) (lf 137997836812296) (lf 13758963907) (lf 13758963907)) (node (lf 123710025212113) (lf 855785093397463048) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 765703202024013862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 127555697705048) (lf 1409392645)) (node (lf 26941055131661) (lf 116560715481146) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140427) (lf 1130500274231050272) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925227) (lf 855765297221779476) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 7822194189957278826520) (lf 14026940557) (lf 14026940557)) (node (lf 483379) (lf 9150611991234194735176) (lf 483379) (lf 483379)) (node (lf 14295916739) (lf 1130517867491098672) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 909820588183601174) (lf 811059) (lf 811059))) (node (node (lf 10404369013426501148690) (lf 1523770) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819325103) (lf 139652607492186) (lf 12819325103) (lf 12819325103)) (node (lf 6510321755) (lf 720650709317632008) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544902398014) (lf 8560081971703559094304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964864194) (lf 138001058463756) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 6913024067) (lf 909801897425715208) (lf 6913024067) (lf 6913024067)) (node (lf 3178785) (lf 7453376409769309945894) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4899151881) (lf 3424613) (lf 8560226107782356140102) (lf 4899151881)) (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1130500274499485732) (lf 5436465227) (lf 5436465227)) (node (lf 129207851638955) (lf 738671708655091732) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 9371846792941266337816) (lf 14161191059) (lf 14161191059)) (node (lf 104465954128038) (lf 8486484170782192386124) (lf 104465954128038) (lf 104465954128038)) (node (lf 14295916693) (lf 138004280049768) (lf 14295916693) (lf 14295916693)) (node (lf 2007253) (lf 111056580591638) (lf 2007253) (lf 2007253))) (node (node (lf 6375596059) (lf 119860189937736) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 128658296356966) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701903) (lf 6493974564656153624584) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 1044923081460219936) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 8043699245025388494892) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503777987) (lf 138001058529300) (lf 15503777987) (lf 15503777987)) (node (lf 1603340847750594596) (lf 7010429357724455305228) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3391789) (lf 101166478983210) (lf 3391789) (lf 3391789)))) (node (node (node (lf 94567664820356) (lf 3506553) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228243499) (lf 8265123235300205346880) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1130512369261789222) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 909828289731313684) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252017190694215698) (lf 8412724187497681911832) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 105016045559963) (lf 8265123246295321624660) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287234073) (lf 1130517869235929162) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007723) (lf 7453250302382673575962) (lf 1007723) (lf 1007723))) (node (node (lf 10625612834976808763408) (lf 123159530176596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933327044768) (lf 1103472077786349576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114587355) (lf 828753600028393480) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681))) (node (node (lf 7046832165) (lf 8634085127377715462188) (lf 7046832165) (lf 7046832165)) (node (lf 14027399367) (lf 137999715434518) (lf 14027399367) (lf 14027399367)) (node (lf 128108608643271) (lf 738667310608580620) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277119) (lf 1071957878195994672) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1161964990027153412) (lf 3211601) (lf 1044943977549987910) (lf 1161964990027153412)) (node (lf 129205167038635) (lf 8043681238323460374586) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 138001058578458) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032805) (lf 8560181039900245147660) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731789) (lf 112160387203096) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 9150539933640156676168) (lf 3288702993) (lf 3288702993)) (node (lf 123709085524113) (lf 1130531061228175402) (lf 123709085524113) (lf 123709085524113)) (node (lf 1076488969238724782) (lf 84668301131798) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828750302635262088) (lf 1409068) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96114251527134608856825886) (lf 136353669906516) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 121510733439131) (lf 8559919828922833928200) (lf 121510733439131) (lf 121510733439131)) (node (lf 2007229) (lf 6493992592248802672672) (lf 2007229) (lf 2007229))) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 15369609411) (lf 1103512759717183496) (lf 15369609411) (lf 15369609411)) (node (lf 123709890896033) (lf 101164197281800) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227927) (lf 792724799788285990) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 7674737351848366751806) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 8486484160886587736122) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551710733) (lf 1103492970118201376) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930565173291) (lf 693635712381304852) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 11879587985) (lf 9150359763266782461976) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 9371999941716876279880) (lf 1466531) (lf 1466531)) (node (lf 1728659) (lf 1103509463866605616) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 96762929217558) (lf 2007267) (lf 2007267))) (node (node (lf 102265185853586) (lf 112163071557696) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866527) (lf 9371981940512506298464) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 792708304429301768) (lf 6510321741) (lf 6510321741)) (node (lf 1153061709118554334) (lf 7453340377673756033056) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 1026937276964814980) (lf 1130517865075179532) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15369789603) (lf 936823495189987336) (lf 15369789603) (lf 15369789603)) (node (lf 3326241) (lf 8191264187117543702566) (lf 3326241) (lf 3326241)))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 8191291228506517274698) (lf 110511187435657)) (node (lf 6936768500368374268044) (lf 8265042170506912530496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1130517866685792292) (lf 5302214727) (lf 5302214727)) (node (lf 9224435015574619766954) (lf 7453232284685629177876) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 12752142502) (lf 8634085144969901506636) (lf 12752142502) (lf 12752142502)) (node (lf 14899888326) (lf 1130517868430622782) (lf 14899888326) (lf 14899888326)) (node (lf 2039929) (lf 122052099637270) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 1638472) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 136355146301546) (lf 141300197744817) (lf 141300197744817)) (node (lf 105785658228184424664121374) (lf 7674566185375712411656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 1324114368627269666) (lf 9371864818334892130348) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 48933703852103) (lf 1130514567077117972) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789605) (lf 666609716570521612) (lf 15369789605) (lf 15369789605)) (node (lf 3309873) (lf 7674755355251759988778) (lf 3309873) (lf 3309873)))) (node (node (node (lf 112161729912964) (lf 3375485) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449600047) (lf 9150593972437638709312) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1103496269055787046) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324327) (lf 1071957876316946452) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 9150566961834990714964) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987481624) (lf 1130525566220091472) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2056427) (lf 909828290133966874) (lf 2056427) (lf 2056427))) (node (node (lf 10625756967207516176400) (lf 1736788) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5570650179) (lf 1130496974085505032) (lf 5570650179) (lf 5570650179)) (node (lf 9371954918371161129118) (lf 747672310840082440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244301) (lf 101166076330020) (lf 3244301) (lf 3244301))) (node (node (lf 1333122667527831560) (lf 125355869110316) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114912455614601) (lf 138000520839190) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608413863) (lf 747674509863337996) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 8560181059691454447664) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 999910180299456586) (lf 1335443)) (node (lf 129205167022243) (lf 8412634134196832010298) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 1130514567479771162) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608659657) (lf 8560199054298754662412) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473609) (lf 125354526933016) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 9371927884122838220872) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 1103486374122078256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007735) (lf 909815090625380374) (lf 1007735) (lf 1007735))) (node (node (lf 101165808427144) (lf 109963645616186) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115691405487) (lf 9371954915616207143002) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 6493920521460625080328) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445858999802391134396) (lf 828753601639006240) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 3422904355) (lf 139653278580836) (lf 3422904355) (lf 3422904355)) (node (lf 13758963845) (lf 1130488178260787212) (lf 13758963845) (lf 13758963845)) (node (lf 1153045214564941984) (lf 7453340364479616499720) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408153) (lf 909828290939273254) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 909831584239665214) (lf 11074117765)) (node (lf 97318390292621) (lf 9371927876426256826426) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 1130525562998865952) (lf 13758980237) (lf 13758980237)) (node (lf 58830516477995) (lf 828750302298767380) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 8265006119719660945432) (lf 1204243) (lf 1204243)) (node (lf 3422855189) (lf 8043735291414593568844) (lf 3422855189) (lf 3422855189)) (node (lf 48933972369429) (lf 138001461477438) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056403) (lf 127555697704982) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 74772696449032) (lf 14832853197) (lf 14832853197)) (node (lf 1148555359906676926) (lf 7674737335355692335136) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6778363941) (lf 7822320301741961707564) (lf 6778363941) (lf 6778363941)) (node (lf 1468216364308684866) (lf 1130488178797658132) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15772442819) (lf 666609712141336588) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 8560226090190170095654) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109961364447364) (lf 3391859) (lf 1071967769371279434) (lf 109961364447364)) (node (lf 8707709974640019669132) (lf 8265060184905422045248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1130496976098770982) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 7453250299084138692628) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108257235077) (lf 8265096191712208519192) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184537) (lf 9371972922318135263308) (lf 136902151184537) (lf 136902151184537)) (node (lf 14899888326) (lf 1130531062570352702) (lf 14899888326) (lf 14899888326)) (node (lf 206716307046488) (lf 7453205266386399789082) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14966579355) (lf 119860458373196) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 1103458883646619656) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 6493992579054663139336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3318163) (lf 828755800930730020) (lf 3318163) (lf 3318163))) (node (node (lf 126455515504802) (lf 116559775957036) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166964745) (lf 1103509461987557396) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041039229092) (lf 909804095509020684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 8781559999676346351658) (lf 3473717) (lf 3473717)))) (node (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1130525563401519142) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291503) (lf 8560181044298291658772) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619768329) (lf 9371981900930087698456) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 8634085149367948017748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398212635) (lf 134705744511064) (lf 51133398212635) (lf 51133398212635)) (node (lf 893021) (lf 7453340374375221149722) (lf 893021) (lf 893021))) (node (node (lf 106113677861009) (lf 125358956118106) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663171) (lf 1130507969201946632) (lf 1663171) (lf 1663171)) (node (lf 53332690018337) (lf 7453250292487068925960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 7674755351953225105444) (lf 3162383) (lf 3162383))) (node (node (lf 32438613270563) (lf 9371981911925203976236) (lf 32438613270563) (lf 32438613270563)) (node (lf 15638012041) (lf 138002265882646) (lf 15638012041) (lf 15638012041)) (node (lf 131407143297191) (lf 8560054939110678544396) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457347) (lf 8560199074089963962416) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 999913478834339920) (lf 1089541)) (node (lf 1053944578930204834) (lf 9371864826031473524794) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173398221003) (lf 1103472079396962336) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 128108541542600) (lf 1044912086343942156) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 136349643374616) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 9150593976835685220424) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 1103492971191943216) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 90165859352598) (lf 1007715) (lf 1007715))) (node (node (lf 50031738707987) (lf 123157785346106) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575583) (lf 128657491050586) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956933029609626) (lf 7674512142180183867400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975096895) (lf 7453250305681208459296) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013838499) (lf 139653681234026) (lf 12013838499) (lf 12013838499)) (node (lf 15369674957) (lf 1130494775330652172) (lf 15369674957) (lf 15369674957)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 1044936279760633894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1351813) (lf 3440993) (lf 999903577189843006) (lf 1351813)) (node (lf 103915460059277) (lf 126456320278586) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 1103473179177041956) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900137643) (lf 8560009907512451268628) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3422773267) (lf 8412616101106624823320) (lf 3422773267) (lf 3422773267)) (node (lf 12819308723) (lf 116561923440716) (lf 12819308723) (lf 12819308723)) (node (lf 12544200349672429731860) (lf 138002669437008) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1728691) (lf 1044939574134423574) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 128658162139236) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008927827197329612) (lf 7453178234893030866952) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17249018081) (lf 909815091565248544) (lf 17249018081) (lf 17249018081))) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512067) (lf 1103473178103300116) (lf 13490512067) (lf 13490512067)) (node (lf 59930162520101) (lf 6124985642184786214924) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244331) (lf 7453277332776530870314) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1207006482650996740) (lf 3408249) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3288719399) (lf 8265096213702441074752) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 101166210834470) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 7674638249566820237332) (lf 7315497005) (lf 7315497005))) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 32439015923739) (lf 128656551526476) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 1130525565549002822) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905574121656) (lf 738675007189975066) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 53330676293663) (lf 1671244) (lf 53330676293663) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 134699301388296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321375) (lf 7674584199774221926408) (lf 15101321375) (lf 15101321375)) (node (lf 3383707) (lf 828759099465662500) (lf 3383707) (lf 3383707))) (node (node (lf 3288653833) (lf 8634058105779951190060) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874249) (lf 137999044263958) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 7453205258689818394636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 7822338331533634011208) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 138001058709546) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411994831) (lf 8781559987581718446100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48930482233365) (lf 109962706092076) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559213) (lf 125358553464916) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961290) (lf 1130534363252768862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056413) (lf 8560181047596826542106) (lf 2056413) (lf 2056413))) (node (node (lf 864779649745617040) (lf 136354072559706) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14161600707) (lf 909801899774525448) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 7453277314084833198088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 999889283538681892) (lf 3293455) (lf 3293455))) (node (node (lf 10994736874783114616866) (lf 136350985551916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 50032947060803) (lf 134705744510998) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071983720075411622) (lf 8560081960708442816524) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 999895880608448560) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 909835988728627270) (lf 286739)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328513094859710530) (lf 1130494776270176282) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 66527500755017) (lf 7453340366678639755276) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113261375897744) (lf 102264782405656) (lf 113261375897744) (lf 113261375897744)) (node (lf 35737416622125) (lf 8412670170690432434248) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 138000118513706) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1044916484390453268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349909) (lf 125355869110316) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956063) (lf 9371981933915436531796) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350219) (lf 6124949611188743929864) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105533) (lf 1044919782925336602) (lf 2105533) (lf 2105533))) (node (node (lf 1008911880453030032) (lf 1835104) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14295834819) (lf 1130525561388253192) (lf 14295834819) (lf 14295834819)) (node (lf 123710025212065) (lf 891813890416492552) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326229) (lf 828759099599880230) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 130854232637528) (lf 2483134469)) (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 138001058627616) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030211084387) (lf 909808493555531796) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 10805715081) (lf 8264916047727113371672) (lf 10805715081) (lf 10805715081)) (node (lf 417827) (lf 126457259802696) (lf 417827) (lf 417827)) (node (lf 14295916691) (lf 134701986283568) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 93464394285078) (lf 679987) (lf 679987))) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 125359358771296) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 738665108095549448) (lf 6241869909) (lf 6241869909)) (node (lf 141304358887615) (lf 909828290536620064) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013887651) (lf 8043618180232095678508) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611940484) (lf 1130507969470382092) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15504023779) (lf 8191264170624869285896) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 8560181054193896308774) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205143287027277828) (lf 3457381) (lf 1044943972181147718) (lf 9740205143287027277828)) (node (lf 130304007577741) (lf 139650460008506) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 138001058660388) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023324234498250) (lf 8560027921910960783380) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 12752191666) (lf 8634058123372137234508) (lf 12752191666) (lf 12752191666)) (node (lf 14832803989) (lf 138004682702958) (lf 14832803989) (lf 14832803989)) (node (lf 8523817079) (lf 1044946171204288534) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 9371999958209550696550) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364451407) (lf 828750301493461000) (lf 69825364451407) (lf 69825364451407)) (node (lf 3187075) (lf 8781695102167609573408) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 8265060173910305767468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 1130507970007253012) (lf 15503843527) (lf 15503843527)) (node (lf 15638241507) (lf 7305577262904345001996) (lf 15638241507) (lf 15638241507)) (node (lf 3457325) (lf 1044936280029069354) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112159850864772) (lf 3539321) (lf 112159850864772) (lf 112159850864772)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1103492970520854566) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 101165002588180) (lf 15906676909) (lf 15906676909))) (node (node (lf 152833727062034) (lf 8486511163792654336024) (lf 152833727062034) (lf 152833727062034)) (node (lf 105015911276715) (lf 8486484175180238897236) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 138002265997386) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007707) (lf 765696604954247194) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164884619280) (lf 125358553464916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602263833815416992) (lf 1130493675550572552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 891813892295540772) (lf 3326217) (lf 3326217))) (node (node (lf 7046733833) (lf 123156845821996) (lf 7046733833) (lf 7046733833)) (node (lf 15638012103) (lf 137999849668630) (lf 15638012103) (lf 15638012103)) (node (lf 128108608643239) (lf 8560027917512914272268) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309887) (lf 7453340386469849055280) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1071965575314260038) (lf 1204357)) (node (lf 102816082649251) (lf 8265042167208377647162) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 1130507970409906202) (lf 129206509478091) (lf 129206509478091)) (node (lf 7047258185) (lf 7674755338759085572108) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 9371900862525073948744) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322191048) (lf 1130534359763107882) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144045712696787118) (lf 999883785980035094) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 87971199090824) (lf 136350985551916) (lf 87971199090824) (lf 87971199090824)) (node (lf 11732696719620923834398) (lf 139652204838996) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 121510733373595) (lf 666607513118081032) (lf 121510733373595) (lf 121510733373595)) (node (lf 1941725) (lf 7453223284083444187168) (lf 1941725) (lf 1941725))) (node (node (lf 3422855203) (lf 128658162139236) (lf 3422855203) (lf 3422855203)) (node (lf 15369674947) (lf 1130534357481406472) (lf 15369674947) (lf 15369674947)) (node (lf 141302345375905) (lf 1044936277747367944) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277079) (lf 8560081975002093977638) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 891817185730150462) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 8634058113476532584506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027432139) (lf 1130514567882424352) (lf 14027432139) (lf 14027432139)) (node (lf 59930564976683) (lf 8559982885914686996500) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027071633) (lf 7379535382582227583000) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 136352864600136) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 1130531061630828592) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1044931877552914454) (lf 2007251) (lf 2007251))) (node (node (lf 119857371898002) (lf 116561118134336) (lf 119857371898002) (lf 119857371898002)) (node (lf 17114325167) (lf 128657893703776) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 101164196741128) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118554302) (lf 7674701306558673305632) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 303139) (lf 105564659515436) (lf 303139) (lf 303139)) (node (lf 1026937276964864132) (lf 1130525561656688652) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15772475619) (lf 8560226073697495678984) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 8560199068592405823526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 83572548509828) (lf 3342703) (lf 8560226109981379395658) (lf 83572548509828)) (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1130525563267301412) (lf 6375989323) (lf 6375989323)) (node (lf 9224444022773874507946) (lf 7674593213570546450452) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5704458261) (lf 9150503878454858579992) (lf 5704458261) (lf 5704458261)) (node (lf 12953526425) (lf 9371954907919625748556) (lf 12953526425) (lf 12953526425)) (node (lf 1818834) (lf 138001460691006) (lf 1818834) (lf 1818834)) (node (lf 1693419988264484952) (lf 127550328864790) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12819112095) (lf 136352864600136) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 139653681234026) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357932668928030) (lf 720650713075810312) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619))) (node (node (lf 11745419427) (lf 8265096202707324796972) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874311) (lf 1103496267847827476) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 8191020978444014092300) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 909820589123387434) (lf 3375413) (lf 3375413)))) (node (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 125357211287616) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 855765298966937620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143619768341) (lf 125354526933016) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029098) (lf 9371927890719907987540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987383320) (lf 1103509466014089296) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056411) (lf 936849887898239002) (lf 2056411) (lf 2056411))) (node (node (lf 106113677910169) (lf 136353669906516) (lf 106113677910169) (lf 106113677910169)) (node (lf 6644392003) (lf 1103478674856214536) (lf 6644392003) (lf 6644392003)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 1044936279626416164) (lf 3260685) (lf 3260685))) (node (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 16845832214) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526599) (lf 8560036924712169029644) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 7674755358550294872112) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1044946176573243466) (lf 1597587)) (node (lf 837765199746654370) (lf 8486421110491804434490) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314800843) (lf 1130517866014703642) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 8781559983183671934988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 8412724213885960978504) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 1130507971886301232) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 87966836064278) (lf 974947) (lf 974947))) (node (node (lf 828750302635262088) (lf 112162668904506) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691405471) (lf 8634112174264247173210) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 828743704423596040) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 7453232291282698944544) (lf 2089087) (lf 2089087))) (node (node (lf 6644129827) (lf 1884262) (lf 6644129827) (lf 6644129827)) (node (lf 15369674953) (lf 1130491476795719692) (lf 15369674953) (lf 15369674953)) (node (lf 9445746397716005126304) (lf 7674701293364533772296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490073) (lf 936849888703545382) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155205) (lf 3318163) (lf 8560199081786545356862) (lf 1155205)) (node (lf 130304007577771) (lf 123157785346106) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832771277) (lf 1103509462792863776) (lf 14832771277) (lf 14832771277)) (node (lf 109412288176133265261609034) (lf 7453205263087864905748) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (node (lf 20669939748) (lf 8265096220299510841420) (lf 20669939748) (lf 20669939748)) (node (lf 51132995624981) (lf 138001998348358) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056371) (lf 909831583300042774) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 9372063005305799114848) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 1044909887320145928) (lf 15101305045) (lf 15101305045)) (node (lf 17249067257) (lf 891800693055733792) (lf 17249067257) (lf 17249067257))) (node (node (lf 827429) (lf 8043681230626878980140) (lf 827429) (lf 827429)) (node (lf 12027736546106405347394) (lf 1130491477332590612) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (node (lf 3457321) (lf 999890383050309670) (lf 3457321) (lf 3457321)))) (node (node (node (lf 109961364504713) (lf 3506547) (lf 1044949469739286608) (lf 109961364504713)) (node (lf 8707709976289488437388) (lf 8486421113790339317824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 7674611227969055965204) (lf 7315742765) (lf 7315742765))) (node (node (lf 83572884127876) (lf 8412670144302153367576) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 8634112166567665778764) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 1130534361105285182) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956185273) (lf 720660608680460314) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966841503) (lf 123158993305676) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 1130480481410842632) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862875) (lf 828752500516749320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 3288653861) (lf 9150539918246993887276) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 1044916485665652756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 76971719704588) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 999892582073565226) (lf 3506485) (lf 3506485)))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 9150639008433912496192) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1103509463195516966) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 7674755343157132083220) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 48930482233367) (lf 128653061865496) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905947) (lf 138004279394392) (lf 52232909905947) (lf 52232909905947)) (node (lf 208915397443676) (lf 855768597501820954) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 123705863905425) (lf 126458467762266) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 1103490769484300296) (lf 1728707) (lf 1728707)) (node (lf 53332689952801) (lf 765686709349597192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 909817290588504100) (lf 3211535) (lf 3211535))) (node (node (lf 58827831877675) (lf 128654404042796) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035209) (lf 138002668584982) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071984270166999238) (lf 828759097855049740) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3162439) (lf 8781560002974881234992) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 872488965) (lf 3178841) (lf 1044949475108126800) (lf 872488965)) (node (lf 1053944579064422562) (lf 8265096210403906191418) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173263995074) (lf 1130493677161185312) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1117020816129425608) (lf 1071933684510818316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731940489) (lf 139648178307096) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 9371954905720602493000) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933443) (lf 909823890007081008) (lf 5704933443) (lf 5704933443)) (node (lf 1007699) (lf 1044925280483049494) (lf 1007699) (lf 1007699))) (node (node (lf 1270046982769172498) (lf 125356808634426) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 17114341567) (lf 9150639022727563657306) (lf 17114341567) (lf 17114341567)) (node (lf 9224362949183415074970) (lf 666607517547266056) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826438225983) (lf 765699903489130528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15235063971) (lf 2031736) (lf 15235063971) (lf 15235063971)) (node (lf 14295867525) (lf 1130496974353940492) (lf 14295867525) (lf 14295867525)) (node (lf 6913040483) (lf 891787498916200456) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1044939574134636606) (lf 1122313)) (node (lf 103915728511141) (lf 128655343566906) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1130494776941264932) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411962059) (lf 6493992585651732906004) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570256915) (lf 8633977029991542095896) (lf 5570256915) (lf 5570256915)) (node (lf 12416606375) (lf 9150539935839179931724) (lf 12416606375) (lf 12416606375)) (node (lf 1531274456545771540) (lf 16845832280) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1126034062429536434) (lf 909835981346619414) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 9150639028225121796196) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 693629115311538184) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 8560199065293870940192) (lf 17249018049) (lf 17249018049))) (node (node (lf 94569074278532) (lf 9150485875051465343020) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893181639) (lf 1130494775867523092) (lf 13893181639) (lf 13893181639)) (node (lf 1603340847951945826) (lf 6272559594774731063308) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3260715) (lf 792726998811541546) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9887797121270329483268) (lf 3424633) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259887) (lf 8412670166292385923136) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 138001058676774) (lf 16040730831) (lf 16040730831)) (node (lf 15906726117) (lf 792714904183635988) (lf 15906726117) (lf 15906726117))) (node (node (lf 116558232961156) (lf 9150539907251877609496) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 9150639015030982262860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48933972287513) (lf 1103509465343000646) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410180968632) (lf 828753601236353050) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 35736342700049) (lf 136353133035596) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545776) (lf 137997836271624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862863) (lf 738665111585325064) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761))) (node (node (lf 7046832167) (lf 119858310889516) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745161) (lf 134700912082966) (lf 57730333745161) (lf 57730333745161)) (node (lf 65428391780423) (lf 720652912099065868) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440955) (lf 936849889374634032) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8265060189303468556360) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 1130507971483648042) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994799) (lf 936830092259754004) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48929945329673) (lf 112161729380396) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565801365676) (lf 9150611997831264501844) (lf 105565801365676) (lf 105565801365676)) (node (lf 104576584825608357357961242) (lf 1103512766159634536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056381) (lf 7674755346455666966554) (lf 2056381) (lf 2056381))) (node (node (lf 1008894837821472912) (lf 139652607492186) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235342531) (lf 1130514566271811592) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 7674638242969750470664) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326223) (lf 1044925280483475492) (lf 3326223) (lf 3326223))) (node (node (lf 10994736881380318609451) (lf 139649520484396) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 58829979623499) (lf 138004279394326) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 909828289194442764) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1044931877553242160) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p40915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451404c9167010a46345c7918901da300467c912901c61e243a387a502ce15bc2ba9142a31f1d1c3c480e4a31b459c13e8c7922ae278412081dd196546268ab803522e6013a8b3c15b22ae27841208cb3006a45cc37f86f90de21bac1998367059e459c0278b8ea2af2ecc4f0918722f630ec04686ff0df64624647825522ae055c0a98cfd1802306c8c780ed01ea03bc8c6518f817644ec8a286ed0dd645ac03c80e30f121e2c3a3874b0f4a1e6c0b38121023e150c0fc899ca2af27848c382730de21bac8ab518d97b62e3c01c90daa2af455c199518b90d61e6a8c4cbb313c2461c8bd8c3b011a451413982210de21bbc37686eb0462087c62980150032009c8b08c1b00b61da43a3879923120ccc0418157084233f46008ceb017613e4090518993c2455c8c3c6ff0df61bc4376825304ae09e48c1517393c21bfc37d86f10dda1bac03d807d06660a5c8b98253230b095c8c1c19b043d45ce4f086f100f61bac03e8333052e32cc37f86f90142027c8b98366a30321a43fb517f8e9e1fec1da517d90d61dda8bdc14f0de21bac139917986960cca4f0c9e1198d45de3d28166a2d702ec8b5512f8dfe1be437886eb225d45d603c915fa2821e924f0c6f10dd6457c4f08cb3068a0ccc03d8298a2c71bc4375814f068e0cca4f0d155191e27841118c53044a2ecc8b19173a2ce2e3a8b8c0f522df02ec8b6c07922d71de48b4c74f0f1a03928b3c2c122cb077463c5163806a027c032516182a644928afc07d22aa323c4f082731966088c62982251766457601a8064a2b7042402751598f1e212c3d951518f1221a43af513f8f4e1e0e435878293c344fc6638345196627840e08c5303ae0b0463c513fa27e1bc4375833313c209f41398c791966075c0e08c52a27f1bbc37686b502ae054c67e913f22a1455e1a28cc6a2ab1bc43769148a2a710c420e5129816a02ec89447b58eaa1ed28a8cceb229f435c26a514d8216452e015804ea29309e410d41c1838200440e451478de21bbc0985145827630028a1c56d19f945064348774a27f306c37784f9120544f60198064a2771bbc3768453089e44e667190d719d544de0ab91358d6a133a897c07d015244b61b38332a2471b1c3919085a0c21b3a4f0c6fb0df21acc3558cf92246278489685d50db2340401e89bf07b20f7c6799085171d44b6896912313c2184c89789bca26709cc84d512f99f244bc67983cd19c60dcc88e512f99f244bc8448ce2a263004c00c81bea25f0f548958b8ea25b448c4fe512b80624212894d125183527864f0861913f9449e43d875d10db21b437b49e18df21bbc37686ab0db20e4c1c489f913c2272c20f83ff19d5449637886ef0269448e88c86fb0de21bbc37686eb0d6e1ad435986ab06020b2489185d50bf200f426784d102ae119c86b8373211215b467583c9211e33cc1c98347066601f40348bb308522722891c6e10bfe418c88f51218762134288fc6eb1221418e3639062a23b1ad488dc3c908ce133a88cc2c1198d445e35a84d0a22b020c1995113859e0ab416350fba1f61f6a888c1a3034a1afa887c6c10c2e1b62886c4bd10361b4c3adc75b10c9442e36486070d9d442636387d2a1eb43d43ed510790ba1f4643887d0a20b0a1419c46db8d821cfc16886daa20742dc00d510182c20cea87fc81710e220ea3e9c6e30e491d663e9833b0eb21fba87ec87b21f721f43e750f9857242e637b90b90fa5206643088188e5f1bac39750f7815e0d9a3cbc75b0f2d209e43e8826a1eb21f442d50f38de20bc417982b1043143c687686bea1df21843e950ed802a005c2dc50eb835209ec10c50e984f2085a873c277043112662be885f10c220f2247c48f00fe1262872c00f002e0e9a871c19d03364342870c2f121a2066c86fc279043108e60cd8239042d437626580caa1b702a402750d98186035a848c37b2121435e230837b084143565688ae10c022b626cfc609147936766ce8dad079e367a6ced0c91b5e0f4c6ce50d381ae00540e242f58de20bec17a50d18de20bd2867c6eb0e76433617e8714a19701fc041817ea1930f641e68da0a18f029c0828050a18b00140008447079a0ed407290c38ffa4306425878ea17f118485ec3c92177179435f48458dee211485cc86110e542de0ce819f0d7d42d63768b872167118c21050b188d6021a857c539088142b635c84ce8dbf1cfc36f482f814e042c027418790d220ba0c0c18700f60602855c3f700a542a636086daa14f162c852c45d092d428e14f90a18102060a84fc0a900a542761fa8052a13702b484cc355053d425e23c87f7212b21a4405509384ea1a42848c4610831423e37c86fd0b3516262c7858d0e2916162c485850e2942365bf84f9170d422e0a8817d02fe1d042c38714a0f70dd483d508988b60f94843c37307914216055908387e6014a840c1510b1611742b6507f88b60fb41e4507d81560fcc028507b885e116420c50798dee0ce443788710fd941de29486e707fe195483ac4fd0dee209c839c87d10d941c631c906f84f6086a836c1a1042d41ae36885c110ba210e4388842a0d308bc37b87c710a221d2833c5390e29419635e8153058d141637385470a0a11443904485890a123404350638da21c8c830c85b20bf21f443d505d819204ba253c61109c61b52252c4a5094e006a82dc69b056d) (ReplayFast.packedGroup 6 0x1d2e37586ed0d1507260e481370e962eec892800f105e072437789a92232072c8aa86b30dda1d3c319911f0cda2f7486b85fd13e52f76617813b17e92eee09b8ba5176b042c8f649a983921bbc37686f113ba26a40eb811b0de21bb44d483010dc20a9487d474b839204dc37786ed0de21d2c4ee89a903ba077c8f7811b17162d848928015001e17440e1474b839204dc3a58ba5224a005400781bf23dd2e968ec8bdd02722f823a7cc2302762fa23a5c1c9223245548b180850e96476c8ce474b8c66077409b86ef0dda2d7c5bf814108422d8400b912483930a1488c825d22aa1d2c076911f03ba0724085810716be2db45ad8193016e038c3c7884b0f7e47fc0fe91a523b907260ef81dd03ae44648aa91e303922db43a791f68393075c0ef91e3050a1d2c88f80ed223209748aa8109039231045f28bbb032602dc8d191fe8393075c0ef91e3050a1d2c076911904ba45540e48be9174a038c3c7884b0ef601e4228845523f5072601782850e9604240eb81df23c6447c076911904ba1bbc3788193039206fc00a813323fe212c3c78bb50ba22ffa5dac0e3017602dc5da51ff8ef61ecc03c86730399478e04491e3013a026461c8c312372307a8bec1fd00f245f43dd47b990d21ee23a5c74b222e00c48fec3e900a947061ba8420a35700c4027474ba23245340ee874b0e9f114422a91608e9744648a691ab03ba2d7c04c826113be47f45b680790eee1de43a5874f0f761ec48ff91c0a3ef446413080790ef21d3c3d887770e961eec0c991f6a383098490091c116fe18cc37688f7240703dc5c251c18dde1bb435983fb21ae45842fe85e1238148060c986ef0dda1acc0fe863316fe435c8b5c5fd22d547fe0c98261044247de0fe863323ee45828fec6f10dda09e410d9187047647ba8fdc6ef0dda320c86b8c80a357453488c91ab23f607745b151fb829e458c1a3807d02f947e60c991f78bc207328fac8590f6147ce05d91b497832fa45e08b6d23e303c407151dd812a47743198b7ea3df075c0ee8b66a35746ac0a791ed868e029c0be51ab84c21bc437591ed009e01ec03e809f01560ccc8c38b9718620cd48aa91ab044a308a8f6c02f03ae307a8f5c7a90ec721643b151618dde1bb45bf90d716f145364ef914d17ce458409b8141228e301a8a6c08901324534610516193be2f9c8b0911923ca47a613091b4a3cf03d40b251e58dde1bb4228845518d6435c632514d812a023c5b5914d1739458605a80bb22c143ee15b90fb05c11f6e43e87daa34b025404791a522a62d5a8b0d161180d2ea637786ed21ae10745d4843119b5478e04c809516c5478615b91dfa20e1b428eed1550112026404e8095011e308c6428b6d173e053c1a3810b0056014403484870309476e0a99146a3b304ec0a08c02a18f00b4863512798d6178466c476b90d61daa839c6a90dee41cc4294725a24e1c928ebd12722111d763ae887b0fa54756052915ca3a71ebc8e8c86b0f75470637886ed23822d128e7c13900f201748e6c77510d21da28a9c45922a5472e228845519b147263ff875780f21d5c3bf51c78ef201e28e2c8590ff5470e2f091bca2a71bbc3769152a38307dc51e51bf8d6e0b228dec36b077546ee00a821ea32b1bbc376845108aa462665090d7193545ae37686eb13e627dc33689fea253435c66e49dfa252461c8aa82c113be31f25e2c6ef0dd6112c22b8c85210232225d2c0b50176458460449dfa2320b0413e86ff0df21bc4375918913be0d9c199807b026e055c0a98bef184e46548b580ed01de013c0168bc493bf462488c91290582461c13e86f10dd6053c19989df174946e601790aaa357027422587cc93bf2fbc8d581410176023c112826713be021c22191b493bf1bbc375807f02f615b466089ff13be150c4f351aba28e30328c4c2c1192544b622c8086a2530b048c4827d223244b4894813702ae054c0a791aaa36f46b403c51b190b21e328d5cc93235600d402780ed232b09845f78c27181a02ec04c80e3232a46b63c688590ef146ae5f7916b96e6098404a8c27181a465407a916aa3474304071512984fa44b48c48199006a446437886eb0666021c19a9147234608840ea91ab1926110c35991290bee116c1e08053235944a60cc85ed225246c28dac0790ef246ce3a7878d01d546c622186b5235a46be22e84d4a35b09848d287cd80f21df43aac2930eaa1f328d5cbef028230328d4c141028a2fea894d12900a5469e3198bf4a34b027404a8b80a34706648d0c035037d467e605814117d94676604814117d146364348788a3130b048c4802b2319466e0158064a33303b4027519780f245068a0875ea32b330422b8078a3270b0463e519190961e7a8c4c6ff0df609f48c4824f058244b4032518d988e324c0f18b72a25b1bfc37c86f10dd601ec050912ca3131bc437681a1043d446688c8746a2e7175c1dd5157866a05923a3c74718a6455c8b986b518f207640ed8b8f1a0200ac029916787de13428a2c33313c30d141644747a2ae45cc4f0823b048200d46478cb304b61d1c09b815702a6053c67e8c01183630ec89d809900f2446463c81dd171e013c076916a8e8f455c4f0824119661d1c5c781dd223231e28a1c14101c5331e13e82c88e8f1d1c61d9157006a20bc66351298c2a07123a3d15713c2090465986ef0dd6)) (q (ReplayFast.packedGroup 6 0x484622a8151225129d686b8ce894cf4a746078cd117e202ec09b92ad23691f3637c86ff02b64a8c04186ed0dd6020434789df06c6490c5db86ef0de21f341458a67140e29d40fb8c09023a2fa45d4c0f524211f36951924301061bb437580810d1e277c95986f90dfe056c1b18bb7026e1bec3e68ba900b2094c48647cd8dd61bb437887cd14f6281c53a867124e2335a5d4c083066e335c95d844b08a211545d452bb866e2edc607813700f21de442c8bf10f1a4ae607a9250a397472c671844d19d54ade3ba8078a56b0cdc4d2c2db13494ace8ec825f18fd4ac665785e919354abe16d8a2aa55b1bbc376844f08a6332c86b8cc8a5574aac135826d18c14aae63c826919ad44a68948ce8a5531c7c27c8550a54f1c7c16d8310a54b18cc51752a3a26a1adc0ab82cca51b1bbc376845108aa4a3294ec15102ae30a242ac87110aa1aa294ac6b725230c04166527f85b60c2a920c083010243ea91cc0bb24ed482e023918f0ebd46f68b4879ca29f175c3494c53991e49746294bb781021bbc37686f125222edc94e8c55043e00540994bb78106020437586ed25464a545db4bdda29e320a5dbd243029a05540a98137176e31fc611809317ba46f403c4bdda486020c04086eb0dda1ad41368bdd191d46f6905814d248649046114bb7a41605348de923901ea2eda8ded27f2416054c09b808301021bbc37686f10266005400b80b50842038c3c7884b0ef61ff403c826504ce07546658cd70bae17d48de8cc8a4ff022c93f51d984ca096c64b4bb7a3b22eda93fd235029a020c04086eb0dda024c04b8c31172e454c93f8c2ea547490c905814d02aa054c09b8cd1186a32240498265254601e4920c77910b21e3492052a382aa020c04086ef0dd61bb49508ce921ae337422a868f19f94a8604180810dd61bb4226845119ba33f494fc5f50d254a7694892350106020437586ed253631ac319868f18f14a6e04192998dde1bb48e0529588ae1a3c89d528784da323a93fc633250d482e0aa8bfb24fe054c5f8929117ce490c5f48265029a2f84049813700f21dec42587e524162fb419b81e9061e2ffc38f92931801482e0aa8bfb24fe054c5f8929117ce490c5f48265029a2f84049813700f21dec42587e50106020437586ed252a482a94bc57708fd4a5609b807b01021c7c1878335053d4a4e04180810dd61bb42f58692a523054c35b81cb05994a3e22b913aa51b30bc86b8c2aa51703d4074528990961f92943c68f1875490609b86ef0de203d492080e2a2bf01e48af816aa50b01ec941c081053d4a0619a8221053149fe37786ed089e114c5fa90d717e549f62278078a4f7090415052798176050416d9277823e494493ad1b10f3949ce41b87c0988b1bb43788c45230631ea938d271183549760cd925ca4e30b6c64752678286499a937c19b04a51ffe3f487fea4db0d1414f526b8dda1bc411a821aa4d309d434752678616047c3f388370f4149968e68078a4c7066c0df52618eee01e284ac07908fe42543ba525f98f60b6c64b525d8dda1bc4118821ca47303c491c525b868a0b3292cc2c106c5495e16d811ea4ab022c02d804724a71d8c3b652518176038a927c2db03f549360a9924b84e60cca924c28b0679491e1818338a48b09bc10f52438dda1bc490f4bdd97ba1a4a920c0b5026548fe43f87dd90e21f72908c0930276484291ed1b10f5148ee42587bea47303ec5f0523780f60a7a91ac6ed133548ce2e881c4a42f028c90b5231815a0a7a3b9c8150fd21dca917c7c1106e1dc2916c089053d48ae0518241053148a6138829ea44f08841495225814609048ae522382f2166a910c85f0fdd1d5e3ab8814a43f068413b821ea43b301c0ee8c0aa4372264067896aa43315b423384d08ea71f0400688370ea5485e120829ca42b1b44909c6f710ba21c4437521182ca483e8b487a88f6f21443db520d8d6a13328a0c0792282011a5fccbf9186730cc5f0810116bd30ce07c80f716c52fe65fc8c3301ea2e12905c68f1801443624e84e10a4e44323adc75b1035482636386d0a40f45a43de52058b3615b28a6d14d18b120a6438882896b703e40798b5a90bf218442f52038efa01e240bc871102d480615282b8a3ef1bb43788a3ea3df1adc16651ed8bae1a228f1c2a5056d2ea65d48ccaa3bb332c2288cd6a24b1bb4378821d043600540409124a3b31bbc37891d8a3b71bbc3788021178e47660608132a34b1bac376828122d7117c347487b90fa21ec8844cc5981218cc60a41c9850a46944ef91190392317c0eb81dd03be311c5b98cc522d644be03d80a7225d45ae01786b300a60fbc8b551a583921adc8d282c8a11b42345b051a585021bac376868b0d6a17d48d1c4d522c71bac376846b0d1d310622f8086977f096c12e8c549777052407541c9850a07248a682811776458c5df82c117ce30846208b6b01ea2212620c02d18812efe140916305822efa5eec5f509a92efe5f38c2117ba2efa8cec1e3187d44de04f919aa23f0a0487dc6eb0dda1a3a5ddc1c9050a2eec8a649a9833206fa0e4c301039219ac4d482d30dc21bac488890f03be418a4d4c9a903920a040188c418dd61bb40278be580fe1a3a5eec0ef11092eee14086eb0de22eea4d4c1c905021bac37889a9177744dc167833293530724140916303ba2d8c5af92031109) (q (ReplayFast.packedGroup 6 0xf441dc52a180120ed294ec45f21f5495e11181c8a483087c63a819b03b2313a91cc2810d1d46860528256a2e31bc4376827b043e006437784650841307e22f8be18dd61bb45dbc27b0d1d29d623291c08f9b1bb43788c83248609ec1fec21f18d6066c0ec8c48832b1bac376808101062edc0ca808b012e0ff45ca8c1722a61a3c96243fd87fa054489a4753975e454c67643fd832a024c95183fd0582309a1fec1950126022c5cb80971862454c61792a32486308c9208c3b0c661bbc37686f118521d4c16d8a2f07fa4a723a9c1950126022c5cb80971862454c61792a32486308c9208c3b0c660254612807118520b6c5f080bb0ea6307c0cc824123411d4e011818d0ea608020cad2a3176e020c04086ef0dda06543e68c1121ae4a7c96247cd832a4a8c9218137010602043e69171029e054495f8a7500f21ddc435879b02424b3c96b51bd85b604928b8c7cd032a4a8c09b808301021bbc37586ed0de245c40ab92bf248246f486b92a1259e1e6c435877700f2495c8ee82db146a28bc91c867118754b3e090812301760b6c5f852a18102020c951819502ae4afc921813725364a8403c5171a546490c8b892410102020c0ca92bf2232099c8c95171a4824a8c0ca8a75176e05641609119026e01e43bb886b100e1f3437786ed22e24b3c86b92d1001202ec9608bf4a5a3309c09b80790ef221643c692d0a59f065465b5171a5462f169218c7c8eff1dfc03c47cd832a4a8c92181370106020437786ed178a053c0a8913b257e1f3453a82db00f21ddc3bd886b10961e6c3f2924122e2435c8d392118176047a8d3cbfb09f22fd28b8d2430f9a0b6c671921119b92f160ca92a3026e020c04086ef0dda45c40ab92bf234e4b3c8de90d7253e477416d925724722f1292bcc0108a22fd28dec157032a4a8c921813718562fcc92b80bb01ea46f2967d24319024a7c94d52bfa57e09941338cc9253e335a95fd24318fe320494f9286a34f45c40ab81952546490c09b808301021bbc37680790eee21ac3cd87bb24ae435c94f92a1257e047c00380bb0402469c60052bfa2e24a843bc88590f1a055c09b811d05b64b5461452a18ef221643c692a324864afa92bcbf31902332405d9256978b2f1461d529d8876286294dd1fb08a2323a949d28725b545c60ca8bb72546490c09b87cd14ea0564949911904ce01e43bc88590f1a45c45fd92b9186945c69519243032a1f345db8159252644641338a75026e1bbc37684f92536435c617917117e94a6e0ca8137185645c45f95293a5462edc0ac82c1032a020c040929f196d29d604180810dde1bb487d928f19ba4a8453a51398dde1bb489c513b8dde1bb46648cd121ae13e466547cda3f613e46444195a59e065492092a324861bbc37686f122761f349498a2f2552055c63f8cd7253618cc6655293a2761f340ca81372526055c94e923917e14a4e89d9293248204dc96992d900f14b5e05d8be8a5a744ec96947cd832a4a4c92092a3248604dc96b87cd00f24b7495447cd832a4a8c09b877710d61e6c09080bb0f9a2fc296bc195252649049519243026e047496b807925b24b760ab92db98fe099c66b52d9a546490c5db80830dde1bb40ac911904ce322427c91c119054b5e0ca81370ef221643c692d302ae4a7496ad2c917e14b4e3bc88590f1a4a8c5db813702b20b0461392b901061bbc3768bfb09f247045fa52d1a5922fba2a8c71f0aa10656967913b03294b3e92080830dde1bb48e092c4832b4a8c9219293026e490494380790ef221643c692bf2546490c949813724824a1c03c877710d61eec3cd819500f6020416d811f000e07ec966c22105394b2e211841ca59303d407252bfa57e308a963c07b01020a72940c1fb25020c2a962d2a324862edc961d235198a306a960c63308154afe5db92a32486302409b92b917d14af637786eb0e3e13e44bf528784ca4a1a95dc53f25530ec49065293a4824a8c9218bb7026e11542298c1b191e446467e8cd702a20b6c61d8c01247303d491c528d8aee4252861c2c119811f361608bee8e371d8c4074195a5462edc09b808301021bac37687cd1816065464b814f02ae277c6128bed19561a4c949929f01ea02ec2eb8caf19360f5c22980e5032f430c1dc41958f9a020c04086eb0dda06548ca868f1965065695192430f9a31ec1328bb718160b6c09b808301021bbc37086eb0dda1bc403c877710d61e6c3dd8807251a326c86b8ca108064a7c6598633148628bc10081ff080e1c6c27a84fb032e065432e9072a53f1bac376929e8807099416d8009001604942018200a51b4a8c92187cd18f6099409b80790ef221643c68bb70f9a302c09b913b184a49c695c8beca4231c7c188513b87621ad40a884d48f9b020c04086eb0dda1a3c3e64bc588a24842533c0790ef6212c3f2830a8f9b4a8c92189df25661f345db813701061bbc3768a67178a306c61d927102a2300467e80bb227601e43bb886b0f36049427c91c119d52f165db92a30f9a277c92192b314ce020c37786ed246a2f143199211251a4aa48e08c14a51b020c37786ed0e3e4a340a891c1185d4a3604186ef0dda470467452118dde1bb4946845724214aa616d813717bb01e43bd884b0fca0c425e2c1370dde1bb435a8c2318122f140a8807919121dec425883525522f72956d1f317d1) (ReplayFast.packedGroup 6 0x4c0c132814300f21ddc3bc886b10b21e6c3dd878d23da4c545fa80bb01ca03e467351eda3da4c0c132814300f21de442c878d07fa4c6c67c929526431bac376924099f3300405d80e501f233e298fc27121f54ac634481dd03c24ac298ec14323e54c6e233846b19c547b69818265028601e43bc88590ff61ddc43587bb0f360b6c8f69315263a4c6c1da531d87aa339a98dc79b0012047a98cc07f262f021414e531585b609940a1863325f149a68938a3ca3db0ff437586ed23da49a467592f388d64902934d30304ca050c03c877910b21fec3bb886b0f761e6c201931704fe4bca8f6d26925ae4c0c132814300f21de442c87fb0eee21ac3dd879b03de0c041fe86eb0dda100c9869305262a0a0c8f683baa62f4c0c132814300f21de442c87fb0eee21ac3dd879b07fa100c9869314a4d30ff437586ed262e33ac2359268a62f4c0c132814300f21de442c87fb0eee21ac3dd879b07fa100c986931504ea4bca98ac6eb0dda4c141da83bb07aa175c3498cf8a60b11742358cf2a6070ff437786ed260a4c0a989c6ef26231bb4982c46323814c0e1fe819514ea4c0c98284552396114494d924323ca0774650826f260d4c16981826d028601e43bc88590f1a4c149218c8797d202ec07280f9190d4c3e921836b076a0f54643530d87a20ed2982d30304da050c9828b9b028609b403c877910b21e349868c7397ce02ec07280f918e54c3613680790ef221643c681dd195332a45f6930b81f203a2984c0790ef221643fd836b25ea0ed41ea8c7297371bb4378826f24ba49ac10d822117354c1e37e86ef0dd61be4233856d010e02c4056859a973701e43ba88690ed22e6c01181d900b62e725cdc77510d21da49788b9aa60b09b40a192aca6070ff453a83010d6e323c980d24305994bde1b592f3876a0f5467c4c53991e490c63c81d918a529d637586ed08d629d4920c27f0d1d29d62358a7517c247de62a81dd18f5430e22684471906307c6724cfb84be09a462c4cc198ca077464d4a758dd611ac3a9c6ed24d10ff653a83fd23ee49043a98cd1189f330486147538ea6050c16d8c4e8ea7022c04b8752989f33f413392f30dda1bbc86b8cdd08aa01e43bc88590ff64bdc9808cab189e291e37586ed0de2291c3368a3e989f01e43bc88590ff61ddc43587bb076e07a40f1800b19f6313c0fd81990ba200f411081c2a6031bb437790d725e633f466e845504ce01e43ba88690ef221643fd92f70ef6212c3f2877710d61eec405819504e24a9c676930125b6175c0ea8189040219b418853018dde1bb41b492ff883e108c23d52f799fa337422a8c750bc20ee2920c3fd1912490c63a924125ed4bce37686ef21ae33741e8907b19d949061379240a3ef29d41fe8cfd19d24bcc0498095011630d46558baf22f633449358c890c660b6c8fb52fd8bfa4bee2f08a3aa4d709bc93552f387fa33a49798cd125f6430e8618c74a5f70ff4660d2f7032a1bac378827319820cca979ca7507fa33f4228814304da01e43bb886b0f361eec9799243191218cc16d92f98402001c08f52f394ea0ff467e8451028609b403c877710d61eec63a92f3191218cc16d819304014bce1fe8c7514ea33f4228814304da01e497992f783ba32aa97ac0790ef221643fd91c2a5e71dd4434876907fa1bb4378826f24d6086c5d7822125e3007c02d52ed844a4bb2977c0790eea21a4405877910b21fec37786ed07a211ec21183b506d2107a976d2cb17b94bae8a68c5ea5d333241998345196d4b160ca86eb0de2469e63091a706654a9e22c91a98162021a8d3c34518bd335e88c8cd687fb1bb437783fd21ae48325eec01f00bd0ff627c91a725d213e41fe8c83234e096453a8ceb251e051416d871f252a09c4650809517b90ff653a928f028a469c12c84f904de328404a924319d609e4665871f07fa46a42eb9089224d46a603c877d106e213433c51a787fa29d427c8ceb251e05140ca91a91906099c97592c519964b3c03c87790ef62164425878d0fca469c95352cf812602549678c2ea58b021c05892c4a5d70ff4971c45b24194b5603f829e87fb29d427c83fd25aa320c97192e9999609f413992d6a5ab490c13792d687fb13e4672809714ea33ac947814507fa320c13380790ef21dec42c884b0f1a1f9495392d51996469e4ef917b234e4ae461752a7832a1bac3788c6b254e332c9728332a54f099c0a292a6a5cf0b0465d52e583ba32ec1a28ca0a5c713e496acceb05b61c7c37586f1148d46a627c83fd8dda1bc492183fc94eb1bbc3768a7525aa4b8c94e92d523524b8e13a827f25c332ac0ee8c74a3531bac37691a90d1d4b7e222836b25b70f441db51a9a5aa33a4676846919ba4b7c6689241191246a437583d125aa33a41b584450dda4b8496d4cc1868a3302970cce9088a025c3fd87fd10b2212c3bc878f00f2096c655917b186a4ae48d352dfa5aa11a466e83d106d6111404b86eb0dda050c9208c8904ca4b7603c877910b21fec96dc3b725b3175c34552418dda1bc49219240974702540458ba2a5ab4b5413f8275010a13e437786ed23824b5e65081dd18d54b5637586ed0d1e4b4e35a92d188d21352967d17b19414b166508c8306021bfc37c86fb0de202bc0528c2f06c62eac12992b5844a4ad28d0c6ff0df61bb4378821b043e021c0cd91a0a547)))) (q (q (ReplayFast.packedGroup 6 0x11ac23492d90612332464082db04ca01e43bb886b0f36048a96cc143028a3342184d2d900f20c24993826519694c9e8a29243061231f20fcc46f0dfa1be40ad85770b2e07e296cc30908ca0f441fe8cb486131194235807f228a09c4921830925b201e484c8c2904ca308a184c46f228a490c03986fd0df2056c2cb92d900f207e42bb8cd104ca32220fcc6ef0dd61bb43788a2b162a2c4c0fc830918fd4b668a282710dd61bb496c811d8ef221643fd877710d61e6c96f92db023a332a8a2c1950d6e1bac378914523dd4c963478cd6a62b065437582730de20ccc1a2917b184d4c4637791cb20f6336a986cced19124c2605892aea5d31fe4973c86b100d4abe137808697cf0f445f35271a54204928f9c6ef0dd63374671871f164946fe212907298a74b042028c7f085249ac5d34bb38eee21ac3dd879b028644e462984030eee21ac403844300fe01cc89c8405084610a45d9914d806e019a893c35502f9315662a926b173930ce23786f90dfa165c03986ef0de233f461d8c530aee4aba5f3c3b1076a0ee41b4836b18ca449c67547cd974e49ac63f43fd8eee1de443588590f361fec1da811d828601cc004836b024a0b6c3e64073832a0ff4039811d0112024c04a8097252a4c14139917b18622e9622e8086823b0ff45d2811d186609f48b189de823b2e945f386ef07fa1bac0ca811d0ada01cc8bf908f18df02c497d4ba597ce1bbc1fe86eb023247cc33592e725d2285c6379081174a46fc8a6927103ba4652938c0790ef221643c681dd24e24c12637cc6f03ba3292974d2e70dd6065435b86f1228b09cc8a252e7a3e619ac8e180730dde1bb4664931121ae47728f9c11d00e6335c88f8c32999f447c66b4c3387fa01cc08e86ef0dd606542b68be70ade00fc6668ccf252a4204619813917e22fb605d92c90f1221a48bb4be7823a01cc5f3932119ae112c5f689df192e09849744bed823a0ff437786eb032a15b45f3846f0dfa1be4138930900e604748e18be72642335c22592bf25d12f9e23783fd032a047403992e719ae112c988930d142e2fb48f9814103ba2f9a8f9c44b00f21de442c878d233f07746394bed8232467c8f98beca6234aac974530d8dde1bac2b686fd0df24c268bd859aa5d301cc5f88ccf0176050407c916ca5cf04743a9911f00e6490296bc0790eea1de443488590ebe1fec962c047000a0ed294ac6ef0dd633348408c28a4d343ec140924198c2077464b51c38762445a8d3c1191749464e05192fa8fef175c3fb517f8dde1bac840917b1999319637786ed08411fde1dc87f710d21006405847e823b01cc1fe846708d6047466484011936277c5d4c1dd18c910060ca86eb010a1bc403983fd08ce4ba408ec07307fa11ac22e811d199a100465289df147707746374401832a1bac04286f100e60ff422e811d199a0ccc1a28cbc823b01cc1fe846b19ae118c221853f0dc21bac37686f107a21004133811d1476277c66584f50c6628fc5a7811b00f21dd43bc886910b2202c3fd847b25be109c2ef872494770ff4235811d00e6335c200826708c6110c37686f125ae18cc5238079023628fa08ec07307fa118c51d811d25ce332a08ec11d147601cc1fe846b19ae100413383d1088601fc042836b0c662ea40ea8189040245fc3de4ba98bae4b7c3fc829d10d608843dd81fe823b0ff4231808500e6065437586f1023a464c665833322f60cd46178ba917e9464e221807307fa11ac66b840104ce046c610c079148f1de442c87fb07a228f61b583b4947701cc1fe840108c602140ca86eb0de228f451d8ccb06660d1465d4a3b87fa11ac23386b30bfa01cc66b8085032a1bac37686f10c6628ec2f091a6947b01cc1fe846b19ae10041338443010a046c03c877910b21ec48fc92c488030ff42358073080228f492189df18fd28f61fe846b080201cc66b846308ce110c35985fd1736046c52386f114792e6e50b930925ad285e130826b18b11d3e0ee8c54880301cc2009243232631fa200c07307fa11ac66b846308ce117422186b30bfa10045cf8a17173649ac63f8c5522f609ac8e1874f23912e6e0398ba7173645ec09c8b96942f1bf437d80590852110450b4b9f8de249a250bc6eb0dda1bc450c8a1d0cda285a200c073088602140ca86eb0de2046c6108401173649ac63f8333068a31f25cdc07307fa11ac66b8443173e2e6c5ce4c2180e60ff42358cd708c6110c6418c6b173709ac5cd4401803e0dac214805d0eda21643fd930c80e70ff40ca84010112024c04a8097260a01cc20e92fb2529107622e846719b501ce1fe84010126022c04b9241012a4c1498182db0112065437786ed00e64bec610843508394bee138808680e70ff42318072a4831bbc3758bad21022e5a610c3b10dde1acc37586ed0de21d4c2fe9241210230bc61d8c210c664bea920cce519e618cc92053058dde1bac612908119494c0e37786eb25fa4204611926b172d4bf65d6926b19094a7e647926b176501ce20080970116025403983fd08ba4c146728ca5175a0dac9358c85253e21ac3fc804307694a7e3cd87bb262949061d886b30dda1bc497e8c6e99cf1bac376844b248244e2200c6ef07fa4c4498182db028610045fa8ce7017603e493b51ed84fe4a7a200d30323da0b6c37686f1080228fa991c33714091d4e3758752a3db) (q (ReplayFast.packedGroup 6 0x2f495580790ef221643c6919f084d18be37786ed19ae332463f90d7173d109e18480bd192e32cc0a1826d06df01e43bc88590f1a32a205ec11d017a0dbc99082c1084d0dbe184836f0f62447a1b7cc9b08d2447a05ec11d061201cc37786e10dd61bb4378836f0fee490c99092b308d6119423492d919b233746648c8100f20b6c3bb8a2f146a21ac31786350e3a1e6c3dd88070806049420280bf017a46fa3fbc11d06de1ec418486eb0dda1fdc9588c608fef291c375811d06de1ec4376868f04f61d3a3d8c46917510dbe18486eb0dda326c23491ed2562316208ec30900e61acc1d8811d06de277c3a383fd8bfa285a1b7c11d06de0f4403981950dde1bac1fe814325b2335c2b68a170ade1fda1fec11d07fa490c949807306de0f4437786ed00f21dd43bb886910d6202c40387b119ae31fc38c847b2596332a3d8c11d07fa490c94980790eea21a4405807306de0f440ca87b1148f0b6c5cd47b18dde1bac6478b2508fe1c7c2b7856d19110ff608e836f076201cc35992ab0bfa0ff4523807887fb1de442c87fb17cd0db61d886b30bfa1bbc3758c9718b232cc655871f0bc22c6a08ec36f0dd61bb491c830906de4c8408e814324d104761e8811d06da2e6c16d81dd18c10db618491d900f21de442c87fb0eee21ac3cd81ef00e6497c938411d86120db408e8cfb04ba318208ec36d06de1bac37680790e9e45c413d914f02390db61848c9718f645c41b6436f861201cc37786ed07fa490c1b789df0f62050c96c8cd718fe118c5cfcccb163b18cc58e47b180e60c241fe924306de277c94983d10dde1bac37680790ef221643fd87b117360b6c66b8b25163a19b41dc4b9b80e62c6637786f114611ec637786eb0dda31fc6478b25163a1c7c3368c8925be118c64143fd876201cc35983fd0bfa1ec4523c14319ae285e37786eb0dda2c9458e866d16311ec618483fd142e01e45cd877910b21ec4523874723f24baa523c30907fa285c5cd81ef00f20ec435985fd00e62f145f781dd18ea318463c846305b6291c5cf4bef87621acc2fe86ef0de2316492f8cb30bc228b25e2c30900e62efc0ee8c61189e31e25dfcc97189e32ca50bd2ab142e1d1a5cdc3090dda021437883fd23ee087c00c80790eea1de4434885910161fec5df8b9b25ee33aa5dfc3d10dde1bb497f43fd861211ac1fe814525c10ff61848bc503de0ff45df826318b10ff60ca86eb010a1bc41fe833308ca30849728c6a978b1bc404283090dda47dc10f819b17de2f1412e919c978b02141848bc497df021423280790ef221643fd8bef0e96175c0ee92df18d52fbe0428bc598b22ece0ec8c4487fb1194184924106db0f441848cfb07fa01e2184c195228a490c138830908860db45d990fb178a335c22891a908392f169478073032a2fbc983931097670db422182710762113420e92a70ea6472a20ed29919c90db622184470896111489c91ed25323362184c30906da050c8d3917b22fe4b621b6c309228a09c4921819523860db48bd8bb321f644645e2826700f21de442c878d235210725e2c1950fc92ece5e28c3304ce01e43bc88590f1a107422d8bb2883b30c495c8bf686db470c184914504e2490c0398195083a43ec95f80790ef221643c68c53184e0db43f24c53a35233321b6cc4f06d91f968d48c84883b10743f28bc51866314c6278bee98a7333422d8cc8989f1bbc37586f105b61c7c51a4c338fca33cc22d8ce2978b321422d8c808fcb117c2348cda86db021c0588cf286130c240a18141234e45ec5f8430986da45143758271058245ec180830924861bb43f2932486db0c248a28271032a2f1495f80790ef221643c6836d2642309c66893071991309e138924300e6065437786ed0de22fbc67c9299190e0b6c5178633260e33625f7c6ef0dda1bc466e8c8919fa435c16d92a519d10db6184914504e22f1495f80790eee21ac403924300e61bbc37086eb0dda1bc45f78c2718fe335c66490d706da332a5e2c309228a490c03983d1178a4a4c03c877710d6201c6198c7f19ae1c6494c8cca98671de442c87fb0eee21ac3cd914500e64a641da930f001246f2613c309228a09c40ca8c27015a021a613c77b109620d429f9145248601cc37786eb0de230cc38f8a350a9a0b6c2bb8c2297df0c245e2d31f2289109629f81f925190c268a29243061245ec16091a7084a109c3f2911897672fcc95c8c2a8fcb31f413380790ef221643c68bef24a203d4613442788d232da212c30922f6469c1e8836f22324aec6278463084a099c03c877910b21fec3c684268e330dac9604427876a00241b580eb17e910968a282c117890dbe35a83b108d61352184c7e50612050c96c846719910c263f2914524860c2494980730dde1b8437586ed0de201e43bb886b100e2ecc63f8cc919ae435c2338ccb19a20db63198c53145e2c84204836d06de0b7438c8425084e41ca5d9d14524860c2494980790ef6212c41a87e500e61bbc3788bb30aa24c9c16d8a30a64f32242338c808fcb1f94940c14302822fc23f2d14524860c24949807300f24aec3bb886b100e1f946688cd708c6332c1b58c528fcb45149218309252601e43bd884b0fca1ddc43587bb0f364aec03f827100e64c9c16d8125000e4a02993d2431912118c987c77910b21fec921930f19050c268a2924300e6) (ReplayFast.packedGroup 6 0x109c0ca91470016301c31a811d80164b0a01fc03f23de02142139243023a0db60ca9146823b002c91a8195182e306c9538cc4807f110c0428427032a1bbc37686f1012e18bc1b6811d007e490c94386e1026a005405a80c103aa1d3c2eb9243250e047404b846f088648d423685ed07821d4c03c87750efa21a441b875f109a1f3431987470e3e19e23e6c09718022f6c680802101e20f7402347538dd6323c6448c8d0e3e0f74558403f8c5e0db408e8427255600fa1b6c085246a065498d930708c60db43198cd8807f025c2218085032a1bbc37686f10dc204d400a80b50182087c01f874fa1ae2fcc5e480f122d900fe2219235007e01e43bc88590f1a1d3c3198bf523e22f323a7cc0123e22f6a01fc443007e01e48d68bc08dc3025c2218085001648d437786ed0de2304460d90d7198a305492e926b043630145ca822100f2008c21491cd00bd18be0428427246a065437786ed0de218bc09a80150182087c94391ef03aa175c95484630dc20f4404b844300e62fd45e6802101e24502370c14718022fd43198be88c5f025c221800b246a306c136862f24863314231811d25dd18be0058c1b246a301c3708cc508c618ba370c00b0c6b49740ec8c048c5f002c60d8c070bc209b404b8443023a01e43bc88590ff64a8a213c6ed0dd609d405e868e883b002c0ca8097228e305a1fed1810ebd0dbe22f87528613002c0ca86ef0dda1bc4607830918fd0db600581950dde1bb43788c1119020c268dd8134823b051c0a58bfa80e7472496f400b832a1bbc37680730016022404a8097023a0c245d18ca522a64b3c1b6911913be18d462c8c9b08b61b8463d8633008607842138a9086db0a046204309823a002c0499314823b002c04b8095012601cc08e836d06124c145df8caa86130654039800b012a022c04b811d061202248f792fb08b61174906436d80e6002c04a808b012e0474184809306de4c1464b8cb318f632ac921871f18b20db464d800b012a01cc37786eb008607842138a9486df0654039800b012a022c04b811d0612024c98187cd06de490c13892e30fc90dbe005808b18aa024c04b9303023a4a7c0ca8073012a0c24044836f07fa47cc986871f010e09bc00580730dde1bac02181e1152a0fac64643fd8dde1acc37583b10bc217f458d871f26190dbe039800b012a022c04b811d06121acc22d83fc86131bbc37686f1194a333467992fd05b6313c5178ced0c663394231841c823b002c04b809501120654184845f0ea6047464b82db010e09fc62c836f1936002c04a80730dde1bc402181e1141a109e1f58cae86df0c2422f87530762002c04a8093012e4c1490643098016025c04a8089032a329413a8087017b11ac969400b8612002c05e836f2232277c21381dd23c90dbe05e800b0886447a05ec00b061201cc37f86ef0dd61be437686f106de1d3c94784270c5e02f416d8a2f146a19c467e908106c630ec3d8c337140502f6005874f017a1bbc37691dd19ae435c22a93108e9f002c2218719a64247ba1b7c00b06121adc1b784270e321154980929a8e8f1bbc37691288e33323c92191648c5f002c05e86ef0dda33cc22a84512622435c6724427a32a32ca1b7c00b06de109c8fd844f14ea3222213c45321864c4c644436f88862f8208ecca518f609ec8d0400b86120474005836f13be18ba1b7c6ed0dd6002c14080bd023a0dbc12d916b17ee02ec0a091b486df047405e800b234a32149218a3a8017047405e830900e61bbc376842706de490c95980790eee21ac3dd88070e8e1d3c38c87b1199a335c66490d7199618cc96084090016108c0fe8221044a2e9c052806a8e331d3c3a380bd084e0474184836f24864acc03c877710d6201c3ba88690ed201cc37786ed0fee333466b87191996454c22c92ed174d1fde523874e8f630b6c58c474f86de490c05e8427023a0c24959924325591d1e05e8427023a0c241b79243256601e43bb886b0f761e6c37586ed04fe1d1c3a78ccd08be1a4c2f581e919a91d3e13f80bd00e60b6c0928007017207ec110822504464a745e88bad189a4c8401c807f00c91d1e13f92430dd61bb4642845f0d2617ac0f48c8c86df02f4213836f255601e43bc88590f1a31cc0ee811c86df02f41b78427828604e494a92d886df109c1b7830923b2047403980790eee21ac3cd87bb03ba318416d8125000e07ec110822504462e748ea8c3e884f04741b78c1f0e9d0dbe08e80bd1475047605e830900e6065437786eb0dda1bc4652836f084e32cc4ef8c590c6a326c08e845b0dc231ec3198a2f16420b740f081d9195e324c1f58a91008a238c1698b1f056e1c7636391de8dc309e48d0463593be316465986ff0dde1acc37d86ed0de20ec42f085fd162e28b40ec863503de18cc0fb8ca113b6454c129463598f609e4622442786de0c0405e8309194a19ac22f8cce86df0c2464b814306de32cc13680790ef221643c68c97028632a21b7c309017a329422f93210612325c0a18cfb06dd02f635b80bd0886111c22584452272339c88f82cc823b1bbc3769188817b0c2405e842713be0474317c1dd25d5047608e8309017a109c4ef8747198231643178c7b04f22eca317c6ed0dde435c65080731639109e05e811d00e61bbc378842724864a4c317814300f21de442c878d14620b6c6434427a502))) (q (ReplayFast.packedGroup 6 0x1df60a381930056027c12f8a951daa1df442c878d1dd91df604f87bd0efa07f23c6c78d01c6456c7154a9580561eee4178eec8523064c12f814305b608043de87bb10b221ac3c687a70fc22a54148927e952b00ac04f9199028629d47588807083a3a5253ac14324a11f8e3f18ee094cb02ec90347e38056027c8cc8ea30176050c7c182db013e097c903820103fe0634110915d1e9d1e3e516814305b6097c928878f0f1a212c42c87bf0fc607fc145927e948f46d407585470f221f9c1884a3b8172389a516c0f91f55283605d820123661ef2501c1dd1b29277e09289a78f3e0802471c0f91f9d20262b684a90a3d1e7e91d879e8fcf20dc3f347fb8e0a1c4c1af47e59fba0d960ee8d8886bb0d94383835c8ef71adc3bd82c88f631fa44044799805e436a3bdc03f0de209cc3758345246e0cca3bcc8690f311dde047822b004e016a03cc6b500f2451a01fc03f0eee055489a4777a28e00fa071c0b701de038a3bac0a9009e09c43a5475384aa1d3e051829e8e970b3c14f46ab802e0eb2317c6ed0de24912201c00b16e50dbe1f684d0823b06dc835407982aa133a01fd1ef248600fc60a92c3145a3044226836b023a01e4606800b03f22d8203cd243181e300c09e8a2d182230241328c0b013201e43bc88590ff609fc1b7819922e607521b7cc0b04fe30143a581e50bd6306208ec03f182a47bc92192c3145a30441b5844d04fe303c604826500162d84054836f017a305c60c83cf023a300c201802b009e042c606411d8dd61bb409e809b25b900fe08e8cb5023a00fc0058b7503f3029c0fc411d807e1adc317811d058e029c37e86ab0df2042c02b818102fa0b5c0a886d907ee164208ec62f007e029c37c811d0dfe07e41af462fa3de490c317800b16fe28345c7462f945a09fc35a91a283f3042c8d5411d807e47bc92186ff0d6e1bec056811d03f218bc12a802b009e042c163462f815a11b6138829c823b02b4138811d053d07e63e681f8880702b413892430dfe1bec0fc83550f9a095414c430980320eb20fcc6b7058d0476005835516e502f613886eb0dda17ac345403f823a332c8f7924318fe07e401f8cd70c6648d201fc6eb0dda09fc8b580bd185204e464b809924860c2403c877b109620d4666932108d600fc668411d8df21bfc0fc836323de490c378811d194230bc641833713bd04768f781f90df21bfc1b1811d2256100a213c19903891096222845119e5100e8f781f90df21bfc1b1811d2486100c0188425084e014c1f49116884f1bf437786eb0df201ec03f9204884b1d4c23682db195630d419b8a02880747bc37586ed04fe45ac8f7827f03f21be437f8363023a050c92183090dd61bb4990807f010611ac3f2875311c600ac3ba87770ef221ac42c879b0f761fec201868b248628b40a185d7084a0f2c0294425884e0edc66e8cdb185613e404e8424823b490c0058b710f6204744d341f983f247bc005874f16e907e60fc800b16fe1d3c8f741f9a3de07e4317874f815209c453a463587861342317c00b171e002c921862e83f307e48f7827122c5109e226844519b507e68f792430d6a4b643a78ccb18fe334427c81f919ae18cc31a84cc83f333442278c2924860dbc666842703f215dc515c0790ef6212c41a854a8e9f47bc138800b0e9e2dfc67480a9147633ac38f829f23de490c641800b16fe1bfc37586f90df60d845328a2b17560954624822712211d3e8f78271148e1d3c0548a75853e02a413892430dfe1be437d83611456299412a829c94cb02a4167914a948f47bc51dd20d145b11a48f64a2b805e0b3c86d4a17806241f227dc02f00a513d627d84f520e52836005862f8dda1bc45b682db0c5d2816050817c94071bbc37686f11406281427c863319f9277e16d8a0693b71bfc37d86ed0de2461410d49a780161bb43788b8f16da2d8c31982db2645238e00586fd0dde1bac37c86f116e23094655809f09f2021c22f8597194a15dc5328a2b06062c52403c02b105d1fde3bd80788fcb1bfc37d86f104a61f9416d87f7100e13e461a92b5175d201e37786f11406269c19b8225172d1fde37786f1195613e448d47e58dde31ec6118c89066e13e449847b180161bbc3788b6d16e22d8c84682db0f611f36017882e8efb08848cd47758eea32946188ced013249f23bac44500f2027404d8c248ea71be437e85970dde31ec6118c89190a0cdc27c857714c91d3e0058b8f257a2e1a236c4f9189e11b23a3c3ef00a51c66058845b010d1b860588ba48cf3499402f463587621bbc376913b12f111b667e86fd0df2165c2368cf28c5f18cc51f446d8dde1bc416d8c4f145615dc61d4427999a026c614436d80162d8c04d8b80832b09d414f403f89f215dc2a5400b832a451c01f836d0582002c606436d86da4514213411d88d64c8205ec443089a47b4664403f8dda1bbc01f90d7222d00fe05e811d007e06548a384278016487208ed24306da047220ec33702c902f605e8718861347649598c7a807f002c91a81950dde1bb43788427007e303c5f88cd7026a476c00b80c1178e03c418482670c66332c86b84211992110c22c8463083a333466883d102924502184c03f061209bc63f403f884e065437786ed007e11b4921914723820472236c03f0016065437786ed0de2470c23690d70842304400b813488db) (q (ReplayFast.packedGroup 6 0x2ec8c688589833029421d8068982f0f6c7d54c1586e60eaa608d27303f9303e07b8faa981b198c1294c07804e0634602c05b245e07f23bec09f17b603b404c813904b63a8c05d8c051e9e13ec3be916c980b096c111818d0f13481c0fe477d8efa055c7d684490f1111c612d8291180a37ac112808f180e35a400f8f9508e203b475181410176302e02d8c09a2d21db2238c3471bd6007c0a78ea302823eac07c8be10f1643043b587650fee017c023847102fa02bc7d44c07962a3934012805b0ed21ee40fe818d1e9e1f347ca4c058522053c6028e4d1f2a301c7a7803518d6319c15e88071d4635a40788095004207a45f08faf21821d9402383cb1f560f6c7d483790ba210ec1d44c0783c63e544038d68980b31ac6338a0d1f290de61bc8c0386ee1afa600c14510092fee8a88be0962f1cdc8544a0d820e28323e4c7390ab61cb23c7c8071f290a463c782910f923f9c7748fbd193e37e413282db0286064c10087bd0f7e474493991f523224a243b881cd06221b2c58b8f23011a048c5b987c124c2151c00082290ce61c8402e887f0a52210258bcfe703262fdc72d8b150fca35f408381d91ec22f441664b15814e0414501c02d009d1f2614887c914063f246f88f1d1dca3a940478337162d280e3e4878f04ba0a440c98a0323a21f2c58a8ef51daa376419b808d044a0a4a58ac78f032609741488a030f7a1efc94491b10f922c545fd8f2d1d6e2f8407b903497f7023c11287c0962b3774703833717cd280e0fe8a03044a37623e4c78f0f920b2c5d587cd03ae3d5a3e4c78f05220b2c3e48ef51d162c5458ec1dd1a791f260c9825d14061ef48d881dd0f922c746ca47c983ba075c0a187c90fc634ca3e4c7cd0f923a6a501c20103fa0b6c1128e0685231e3c1488a0297eb03d45f04a039fce3ba40a18fbd05b609940c982010f7a46c43f18eaa85230a443c78a03175707746ba4b97892e2e6c2494a0d80662e5a501c78f0522280a3f0c20123a21f82501ca03032609740ee8d3d1a660b6c0a18a0c85231e3c5fa82911fce3c8c7748fbd04ca0b6c0c982010f7e46445d58e5b17b604247ee4bf781722dca148c78f04ba2fd4015809f05223adc77a8f2d028202ec04c81d703be2f6c0298f73206e03b45e083ef01ca40cc81590c1088e1fda5fac02b105e0b2a3c7cee11f423e0c7c582db04ca050c3c78deb044a07fc3de91b11d461f8e05d80ea8f1f3b847d08f831f161f8c6b4878f1d451f8e7d087e31f15291e0a58a46973f04e45cf4bf38292481a3e0c2650f811c96371872497e309ac8ff4bef811a473a039c44d00e52fa61bd90be96e709945b9487d88924a5a2a8c4570aa121e6134931c90ef1b8c8eb48758dc6418a439c5ff1b3921c601c90d290d71bc48704869815a428a071c13b01c52186054914a90b304ec9644857888e4b6a428c039037d213e3719122909b0f6c864484b8dde42d231bc6e50c6d1406373850089fb1b9c27e47218dc61c8216fc6e905bd140e373850289ff1b9c27f42e18dd20b82391c6e30e45200e4308802908321c442b47c590e21f123a6c8590e99208642c88208f0b21643c2480590d24ada3a2c8690e891fce43488048fe31fcc3f847d98fe61f6241fc841107d206e420881a86e321441b8484990a22122423c851108d1d4643e87508fd31fa442748398fd220e2412c7e9104920563f48814906f20dc4264835909620d2411c84b10451eae42587aa8e9321ac3a446f790f21bda437c8770ded215e43786f690a721d437b47f590e61bda354c8570d511d4642986a886e31fd41b8400d8ea200323a6c74d00191d263a4800c8e8b1d140064be785b6050c132830a97c302ec8a14bab82722eaa5edc09f22952ed60a78bb497a300e486c46df8d821b7a5e6c03d21392f2605790a68bab1b0c2ea46498dda192239ac6eb0e691cce375873285e31bc4178472d8dd61cb2398c6eb0e611b6636086d889931b14264451b8dde146a326c6ed0c991476377851c8a3f1bbc28f45198dde1462325c6ed0c95193e376864e8c8f1bb432346dd8d821b7217bc6f105ed0bce37882f285df1bc417745218dde14823bdc3fb0ef52f1e0059160978b00bc84f4bc1815646e25c7c00b171d2e160058b849703002c5c04b7f80162dfa5bcc00b16f12dc60058b7096db002c5b64b6b80162daa5b3c00b16cd2d8e0058b6296bf002c5af4b5780162d5a5b0c00b16c12e2e0058b8a977f1ce438a477d8886021c1408fb1089611543be4bb38cca1c525d7c10102cd2eb611081be8f3f37ac7268225017207fc3cf811e975702e408f4ba98b6a006a5d3c7d50f8f21443e34ba382023eaa5cfc0fb173b1e6c0b24b9b887e16225cbc0a100ce01940be8b970cd20bf41274b978142019c032817f02fa19a4124874120cd2e56334824e970f02ac1f78eff088e3bea3e0c2db04021f0441b877116e6000402d4b75844a088c6f14b7382860b6c4d3c9a7023d1e6e3d587a7109621ac3df879b25f12c760eb8b1b9ee600bc4179000962f2c5c58cc0f71f9d2c5e0a18a75247a059258ac7c903ae1eee3dd802f1db51f260a3819304be0b6c506478988a61df67d483ed1f490a4604f802b0fc60a447728ea5233200ac04f825f14ea1e2443487c90efa3c7404c8337244e466a3bec82f1f850a46148877d1d151e36015809f2331) (ReplayFast.packedGroup 6 0x3f47e74c2f8efa3a943be8d75027202640eb81df1eae3f4c0178bc11f9a30bc0848e551f9e15ec640c1670f52314e8d880e2985f0fd402a4c29827201341f98fcd0af630bc619477d8efa03b4614801d18a634cc0ef805507ea3b1a629cc2901ee369407b801d01da077c02a83f520a530a60c9825d1846375412e8193184603dc708477d832604e404c825d03ae077c614801d0efa34cc6ea8225004a07f43df91d124e61eac930877102ce01842398c530212285c7614c539cee39ec3c4c0ab21551df612e819303ae077c6148001027202643be8c53044a1e22629c01d027238546f18bc11c1e314c084805507de38448628e0a98a72f047078001003a04e41fa85d11c22431462a8e0b1c260dcc60d83a90996313e29d84c8985302646118d091c2a378c6ea8bc11c1e04e405d8e110af6314a3becd09044a1df40fe4c2381322eae1128c04941b07d41488a0d1daa2ed458e4a0d83ea0a441468f1d176a2eaa0facee103ea3e0a3a2c29118462dfc3a28f8b1dd23ef46be8a0d1e46313c6144c7f875231f600c81c498f7463c63cc7a502ca0adc3e887ed0671313e07a8eaa985304e46148eaa989b15ec0b34c2984c6064c05d81d903c23d847fa85d103822e8e1108788941b3ba47de8263032632745068eab1cb6050405d80f1004230a40ec81e11ec23fd45d183f1172e116c22f8feb1fee17840729159039930ae22d8490972f02845cb4c298142098c7f780971852011c3af8c4f100930a67f783db1fe11d16611874517563e0a613c3db1f9d28360a78a0c8e8b308c12d8c4d03261d140eb81dd1ab634f41468d33185607f46148c26985700d40528c2a984f34f43be8d32887b029421e80668efb1ef48d88be08e8b31340c98c2305221df403e807f011202840eb81dd03be356c69e8da31a9636a409c8c271a3634cc05d8c290e8931d61a487148e8b34cc01a825b240e1d140fe4c27827202e43f2825b184e07f414581650f4a2014223844b0892366c6d58da70bd21cac3484c278f7a46c4613474584421d12639c373074d318600c83a88efb31340c9825b18460a440eb81dd1ab634f46d18035051a04e404e877c98b3040407a8ec498ab15d4629d20f02cd308e8958c22989b07d47704c23813e0a446118f8b1dd23ef47f78263189e2f6c076810b1e463fc409c809b1899313e2248c4f02ae3fca627c4430896021c1408ff69847027c1488c231f063b947e6825d013a30bc5ed80ed02163c747e78139189b15ec619c80522ed30be2248c2f02ae3f42617c4430896021c1408fd4984700ac04f825b18463b8477f8193013a014c4178ed51d1604ec61081fd23a2077c9308f03088e0fbc77d4c2384b600ac04f829103ea0a340c9809917b603b40848c230a8304e43de87bf23a246c48c887ab0a824982616c2810d211df63be920324e6308a614c0f71b491df622184490896369c3be8daa984730ac0fe454182722dd405c8167024215046118157209a15ec8284c238886021c1408c23089615ec82a4c2381ca3b0a5bac4431cee11242258e791cfa1df60ab877c940b11246d5872b1b4d1f9607e8da4851b07d40c9825b0522075c0ee81df051a1f946178c2d1bba352c7878f271e7e0894047802f03fa49cc3b88c25021217223f2c1df03ba075c0c9825b140a2c543f28b7503fa34cc3de8141017646ca502c25b140a37fc7328225011e00946024a0584b62dd40fe92730ee2308c04e808f140a34246f18bc11c29308e5da8c2296eb08945ba87cd1a1128166d187cd1ee90a360ef81dd03ae0a346a58f0f1e7e027c5e6428d829e02845028347051a2e6e076817c940b02840ef81d70fca3da45e69016851b02840a781dd03260d1c1468b9b020e05f2146c347029e096c037828d03fa1ef48d88a05021630a25cdc34703ba075c619810b1ab6346c69980b9189a368c050814f16fe2dec5d18035173531360a081d703ba356c5d18347029e096c6268dab05020af45f090d121820ccc3fb872b0892369a626c25b089645b2624c14f02f9311674a80f91e7930fe16c811e987742dc0e34c3588d2421a619c0a1029e0d1c0be4c31805e013a615c22100c92e6e0338b9b030530a65bd8b7f029e283468d80b9184f0394699443f887e01a2612cddd04a238da611cd091a360946012805a849b0944388824c9843088489b472785021c9c1994c1b86e60f9c1d54ba3806a02841248064973f198438a477d8502021a238cec321123afa0fac29108e23c5c3be8d6917461df46b4809903ea37ac112801f00b63a8c3b680bb184507d63be8d6903d23ebc0f18f4f0132096c01a8c1b04420a2c0fa8e4d0e8b21440e0801501be0e7403641f5827202e40108b9f02ca07d43d487a50e8a1d8c3c28369008e03441e584b30ba20eaa60dcf4f1d4602ec7d58c1b0ebe308400181fd0f7a308e8d888589843308402383db1f51308601a80a50876019a2e4c87117a2035c2e48c0f818a1afa3bec77d1f291e7e02d800303f91df63be8c0f1d451df612d80990efa37ac1128c071e9e00bc09c879f021201540278ea301563ea4604805b000607f48e883e924c2111c7d24c09817604e4604479f84b602646f58225180e04e4726879f0172009402d876d0ed21dbc3c287790f5603440908167093a149c8f187cf100a209e413854109f9307e2e881c09837))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec6ec83111daa04f460982630326209c715802501c602dc3c58791218200343b5878323a21ed43fb879f00ba03440e682290a5e127c2d283b306e2214a413c7bb1bb20c4476a813d104e3b6c3cc81091dd9209e1318193044e07f43e0c7bd236203a23ddc3110ce73b541318193226e08840fe87bd23623a2c0718e2b18d23bb2188ca951bb23a2c0a38311162a38aa188c263032602dc072878b23a207f411387ba817f07cc131819303ea299418885410ce62df46ca8d4b05b62dcc3e08b970f36080400080bf04521da40b387bf23a20174296919124c221b441381228ce70a143398b1a98f714943fa4b1b84c62c742a081931d6e02ec4d382dd1d6e02ec796854118f519ce1318b1d03262fdc93c8e271d361e640848eb08623098c0c98b1b1b2a0b6c0a187c1040208843de87bf23a247d49449261039a323c18886731b562e7613a82989637098c58e8b9d1635308613a829c973b064c5fb9279162a389a532cb9d195232940f981f519563adc13181930a82299461081fc9957064c5b992790172389c6348eb0973b2e74654cd9524f234ca652ce0724f2375264fd00103262dcc05c8e6498d304244304b9d83e6098c0c98b9d04c6064c89b802b044207f43de91b1105e400453a8eb0982f365416d82010f7a46c453a8d32973b11d47034541828604e4796447585b608046ea81ff8f7a46c453a41f383ea3b846348f8303fe35a423a8deb003e022c5ce8273193e3c5c09c8ca50a82099c7d8829f00fe02c47d48c17008e49543af87610eca08a40f987790ed61eac08f812300ba059c05f85290aee41d260bc3cb07ba0f447d78fa506e617a41e4454183ea3b840ff8d6908ea37ac64f8f170272022c00f854101623ea460b80470ebe1d843b288050ed61eac02e847302cd15060fa8541173932961a28f94994302c42494c9f83ea2e7464dc34b192f09cc9184b9d83fe35a423a8deb0116007c7c18ee103ea3e8413282db02862e5c3cd87690ebe016c02e80470442108c1e58c171f52325c0588f17173a059c19a856f053202142484c9783fe35a47c18fa104ca11d46f5808b003e3b845cb875f008e1da402e805b0442305c7d483cb0846050c0fa80ad192e021422182990fee4a246474c97815a124a649c58b0305323e19a8be699131cec397447583ea028c23a854184e649b47ca44759f063b847d08c891dc23e0c2a08f171f4209940ff8d6901260b6c5ce833502721e6c0b38b970ebe07d4051804708ea49ec7a74475879615bc0c6820123a249842218475092e3ea2635cfa10b1f09cc2c6c34b053d15060ff8d6903ea3e547c18ee118d6319c1aa858d1f52025c2a091331f4115069128f4f031a099416d82010f7a1d8c2a0458d814621a4150858f0b1a091412387148a8348947a78023008e150460b8fa8991b14ec38a4c898002000c5b94b9785b609943bc87b9172e001c1004bad869609cc9154b9785b6050c08f45418796028c6358c6706aa0a7c1508085048a2e5a0ffcee103ea15045d68f1703fe3e52611c273048631e20ffcdeb011a02a47c181ff1f421e3e1a2878e83ff09940ff8b1d1c9a3d3c0848798975b308c7ca41ff8172099416d814317ee047c0c4818d0f423d3c939802f175a07fa611cb151c9a02a47c183550f9a3d3c0c68bf71f421e3e139829e8a8307d47708f830f1e3c5c7ca8c230a823e8218bc317010d321e13981570dc132160ab85c898f31a4434785af0c9930be2bd8478973b04e45ce4541868a02a4139829904422184015922b0212014c7a7818d0a82026c1f98fa88a833a8c72680b91f5609cc09c80a918aa3eb40ab86e10b923ec4133854103f9308e16d82650272218401581091c9a02e44d38189031a3d3c12081be8523198c12a41f5852207d47ee4c09807a0e9a603c5d7079130160b3805d170f1dac3d341f5852207d47e1478586f20eaa3a2c46b0e89172614090b086cb16a4326428d8f0a1db20fac2911dda172407681f5032609741b2822503fa49cc0478291051a04e46119203141a00746c48a172022111c8fe90068b930a4477681f5032609741b2822503fa49cc3b887bf0f56023c148828d0272059c9018a0d00c215bc221842308e6362480880ab07e612421b2c2911dda0a446ff81f505220d943c685c88efb415422b90508e8b1cac61645c985223ac40fa828d184204e412e819314ca07f2148c2910e8a1df47c58fbd1bf2098c0c985c91e46023458e8f61170e35f4506822103c207042e88ff4970f37e47c582631dd23c8c0468b1d1ec22e1c0848eab180a03dc7f84c05805e013c0558fef00aa023409c8c09180a0fa47f890c51fd5301602d8221037e070400a839701b92e1e6fc8f8b04c63ba4791808d163a396c5c380fd1fe12e1e7c582630272064c05c89a705ba0c0463c918d01ca3aaa58ec227180d17267de8ee91bf22ed46be8b1d1cb6041c64e8ca103b207847b08ff50072172258ecb1d01fe3fc258ec26303c23fd475580b902823fc400f808b22d21db48e3805d0886108c58e8fef015e0fc42494b1d87b6482a506c01f011630123bec74503ea097450680990efa3b946ec8193044a07f48e88e8b0276498458e825d1dca37640c98bab1c5600b408481df009e01545c38f02975702640128baa8efb07743be4b19854a0b7a3bec77d185e2c647524c839caa) (q (ReplayFast.packedGroup 6 0x3bb23cdc34b1b2a19ce16d87e1191d163e6ff8b1d1ed111d62ad859088e707d405f837f1dda07d405f81c308e30dfc07680ad193e0d2c624437f81da08021bece07163a3dca1a9cb73140a02e458e8dc8840302b4100431186fe0df435f41c3817e070c6b48a2d1d45070e0fa81c30a823e520f9c0a91405070e05f8e4d03863c5c0778ea2838707d405f80ed0f323d3c7268ee1031a02a45fb8c6a817f07d40f980bf03860c446ba808b1be207649128f568623070c05f808906223c74046809b1be23f340159082862307cc05f808903860c446f880911f9a3f0c3e6810b1eae015c0ed83f71fa50c460e188071f85070e05f81f303ea070c0458311172e3762188c0bf0386022c0498071011207cc0fa83531bba11c470383111ba911c60c98474887b09cc2c64353817e070c0fa8353012e024c21e8f3b1e4e10fe13983450b1910f6044858e86b70de41d34353838607cc05f807103ea07642398826848f0d6c1a987148453116c1e441c3817e07cc0fa81c31a7a02241148dd90122023477f8ed51dda1f3408580571db60fdc0ed8f0284532a5433941c3817e02240f981f5038611c41148a750a822c545d1422988e2091c6c48d33017609cc1a2819300de08a2123c08900e2163c634806f1e4e026c8088c69006610f4123843f04e6064c75880bb14c910fe1a0834d197632e438a4247848e10fa238c79b08e129d6684808d1a960c44699447188e229d45d14ba7974e023404d8e0e974f37740488f3a974737fc0468f2694eb11c404483111d611e6e3cd8d1b1b1201bc05c819304e60d146998229a2d201c404487bd045129965d182988f3702242c7847102222f6a238c34504e648b20e1c0bf03ea11c43cd81c314ca29d4684808d1a9529d62a08a74838711c40f980bf00e207d40e18c69200229d693c8eb08f3711c40fa81f3017e1e6c506cb151b111e6e0388541038511c60f98193017e1e6c2388a0c947728ec05c8b7314cb381c0468f2c947738dc0468dc8941b2834796809b225640ca506c19324f228ec5b9447183e6327c0f9819303ea02fc238879b9b2a2fdc68d44718112042c100c355250605f20e1c193182d02fe0f981f5017e070c1008fc304e60d140ec81e11eae3f4c915858d1be23f3400f85d1038208846139254840302fc7e481f3038607d40ec81e11fa63d5c9128df11dca11c400f878b0ed6299402d41c3817e3b940f981f51aea070c7e1827301520d142a0820105323a9472a8df10442050405d802518150806054879b1e3a3a9405d8141005621840298fcf185231541358fd1190a3f520e1c1f5017e35d47e48fc31dca050c1428541038639546f880b9004a28343b5918b0402016c02e811f0cba478c5d3822e941b1e2c238ca751d490806012876b0366016a0e1c143015200ac41780531d4a3c7453a8fcf231a0fcc3d28c4d1f9902fe0f981f50326098c05f820104e6070c2388dd9003e3bb41a2858d17e6011c3af87b919491636058829e88e3070c13981d91db63bb41a2922a838709cc0e1813908e23c9c056858c88e3070c09c814103b22834139826303260d142388ca91bb911c61a281c3027205040ec8a0d04e602b414c82210326098c0fe87bd23ea1d8c2384a0d941a3da45d68f26941b0d14139922b1d35070e1318193182607640f08c231bfe3da480b801f195601fc05680b11e4e40445068221007a17440e180191966471c5f787630846011c1e583a89967112c2239019200e17a4657c3e7079132ae13992cd1419308e611834504e6480c9398ca5994a07f2611c78f016201fc1a28273184632a65068ca584420a6a611c2731bc6383c14d844b0892385c709872b1845307e2248804982709cc0ec874f068a48947b447c184e61d3a100c2011dea1f040a38e8a8f8302fc10087c103e52fce77f83db1e011f060f08f0303b23b6c13181931d161f0453281fc972f07649128eda96fb0d3c38a4b1b8e72156c39847bba4a60172100c0bf03e607840ec8263032607d43dd82011ee640dc7038a0d14cb088460f420183e6098c0c982db04021ef48d88a7523ea1d8c0fa80bf03b21eec238cdd5003e011c76281cd07b60f542eb8470940b2fdc72047bb8f76209e9128f728f77098c239c19305b608043de91b114ea489474d43718cc2193205fc1f303ea02fc1b884731a791e7e340872c8f3702a42c74473815209cc239829e8b4b3bb42a0c0a90b4911ce1a28eec86e30dc403d80a9015a02c46a58da31a6604e41398263032602ec4d382d908e60ccc5f090c10fee127e2258a0488e70d146c4437186e21e3c6c4422984520a621b8c3710b1e098c0c983b308e6127c0ab8eb101763c9c8098c552029127e2c783b304e6098c0c980870886201493087a523a207f411085410532455c74a447380b209cc1a285a5053208840fe87bf23a249cc3d592610ee2309402d806102ce0094239912b1ced0dc61b8849e8b4b00b48ad449f87661e3c758827304c6064c2a08157202a127c96681fc8a83098c043844322dd127e05d8bf2876704e40a08e9486e30c446ea802b105e3ac2188c34b04e6098c0c98be10f160a648e88229844207f205fc1f304c6064c0fa80bf0152028c05680b11a7a36546a58d090a82368c16d879b134e08045cb8167000247443b4926108e6017205fc1f303ea02fc77a8d3d1d16) (ReplayFast.packedGroup 6 0x103629a840d0b251fa604f80528f8707f43e187e90ced2dd65ba86d49dd30ca458d4ebb8d92265c3e48ebb0cf6266a772c17b0916165a75dce411d8e1f243358ee10a723aea770c7c90ab61ce476dcedb08be164276dc7391636156c198859116361f2414080870ab61ce476ac0af0b293aee4bd8ebb12b93b1e7268ebf1c8312a47204ec388ca18fc1c1841a9d7f25ec293896c9d771a5434b83ff0caa214c4248636905b21244164c6b85f231aa75bc895019e259a758c6f105f21c52755c4a10d7d3a963a090cc9d4700b402a45a18b4216fa74dc6990d36376274ac31f1ba93a3e2548519075e1352745c14f19953a2636386ce847316a40e182390c8d31262ea803d189139f62d482070c9139ee292854309f939e61c4839b00351aae00786aa80db00dc0364e659f023e543198f9e9cb7169c1e185fa9cab3f1c70282251fc539362508e418ab6133a71bc17906cd38ae243859a8d531aa440d84ba9c4f19ac3914e1790ba1f449004e15a41e05aa709c2b91c1f1f6443386d29c17211c3ea4e078a6205fa6ffd0b923c537e642e8df18fa2478a6f5c5ff0ba9378e26d8ddd893a12f26ecc4bd057220763ec881c9bab1cec39845e38bc61afa6d5c853108e16fa6d4c5a70d7d35d63748d749b4f156c2ca4da38952147a6cec01f008e494c5ee481990321fd2622cc450975366e13b81a103a936561388d5a9afb128426784d108ce32ba6bac65703ee21b43ed82de9ad3069c0d486be9ab706640ea4d4b81621252657c373195d34f60568355053134ce0f48f9c9a3709a40a591c69a13054c175812c9a0302b467ec14f010d33ee0568cf982a2021a679c26f053933b622d849299d709bc1188ce98336085a16ec6e905ba2152673c0a718612a8e3058aa68c0f181c3008aa290f721ec42d4ce58b4217122d2c5a50769338e6e680f91b69337632786610831336e234872c99b302bc0508dca99a308946684cd580720372668c05b245e07ea667c1412421333641f886e999709e40434cc9a1ae4244662c6610c91330683d8dc8997702dc05d8db6997300f49194cb7828249da65ac03d003532ce0c6822703f532ae39c872c995316c435f4ca5852e0bf4334806304a5327e22a85d9076d324e042807f03aa004402943af88c20eba647c13b236e03a2150c2eb21d101a6051806885370a8403e829a990743bc3f74c6b86260aac1774c698b3e1702070c0c10259036e070800f01b5316630c86d8847309ec11c43af86f60f221d2c3a500260eba62ac037086a31261ba83a6988b206c4374c298a8614942bf4c278a66128c2644c238a6a1b1c2d484150a32308c3234c258e821642611c66b0a7e1c8260bc6b90baa00f41bb83a6982714dc605c4a109912fde10682f497e716a43234bef86020bc25d9c535082a14625d6c5ad0035206640c84bc97531b1c3694ba784f20cca5d2c5350d862eca5cdcb9b05712e8e2d685ab00352e6e34d86d2972f12a428d4b8785f61c525bad22106752dce1068648963b1bdc34a86d2952b484c3674a75841a0bba533c19b0431299690986d2948f217c3694a3b8142021a516c00f037d283629a851e940b00e40e248e3940a05044714a05940a3a240a48ef8940b051c0a1814b1d1d277e0578c9291c705140a18eba90c31dac3fc482782a202bc5d24807804a023402d87e581c646343b4430b84be0cdc18547e18d8607123cdc5af0c8d1e3612f833714cd16961fe80468b3300ac03345938ac611ce254851888e3144c82e443f8b321c142c943b380b62e1c0b3437f81520df6018909c86cb051c0724353895214c42a9851883f303040fac14d0259070e32f8364817f04b409880c90a3101060fa80bf0082070a0f9c29d010a124a0e1cea50386238c6ba41c383863c747e185411905070e0fc8fc2808302fc0f9804103e602fc07681f506fe070c69e8ed5011a21846ec41c386fe07cc0e180bf03ea16941a9837d1b1207cc04483b3017d0df62a08d330a8211c421f8d9486a7064c1a9837d01da0224430878f14750dfe2398a0d017e0dfc0fa45a583e602fc07681f50b4a056c04d8ba710c2368a2d2c1f3017e03b40fa879b03e602fc0fa85a51b121e343f045a581120d5494185a48fc340440488dfe8f37352c4308ba68b4b02240769126893f02c414e41f3893e02fc2d281f28ee316dc5d446738bde1afa2d2cc591889127e0f980bf093e3a2c07c8f00893f07d405f81c3093e02b494180ad1735127e13181930696127a2c7c5b90d7d127e1aa867320010806040817c83e7070c0fa820103e6352c6c48d3d093e02c42c7878f1b29127e6c48da30b1e365413982630272064c1a28d3301761e3c03d89a705b20ccc24f91b48b1f34cc238c19301762dca1a9cd4b0fca346a0f9c1c3017e07d40f983530b4a11c21a9c0ed0152280c131819306a50df67328f2701fa404a1a9c0ed0f3202a4430805707da0d4c1be8c8709a507ce0fa80bf03e6070a1d9c0ed140507ce1d980ed03e50ece1d984719daa38ac0778e8a876703b43cc826303260ecc3c6858e876703b43cc80a910c2013c00e835306fa09cc1a28299076608840fe91d124e649843b88b75184a016c0778dd48403070c1318193017e03b40fa80ad04022c5469e879b02fa098c0c98137029e05446ca8d331b4e0b6c05d8a4713bd080623880ed0402))) (q (ReplayFast.packedGroup 6 0xaac654527986f6118420d527780620fe2938c32705dd49b642285c0948f01ec5234b878de22e1a935c6eb0d7d49a680386d2a4cb182c4a6525f885e10fa523c12f00fe005c21047df8fbe1b1c523525d83f2165292bc7370e6149560558052a4a7005c00980dc89131224043524f8d821cf438a52438956006a886c0cf221949061948734a47b1cec396522d8dca168c3648855245943d6181920921ea2c6238ec71d240147de232827b23ed06a60d4819b0ba947de10f8019084122068fb8880a47712b400d523789b2137454c523589b22a6e26e8a9aa39f1b4c42e87d1102e473a917c0af092d3f9e7f386d49bab0c646ea51ef8dc647ba916c85d0da140ae42087f510ba43bc81586d09deb119477a8420a45700bc12b5227864e0b1a90ec66d154d48463368b2aa41b19b4581520b819e227a803d00710b9481e00d82b310e712b435f484d90e62132902c4ad09a947fe25680caa3fb150c83e51fb807a07128fcc60b20f939b600981c49cd305341b1487b90f61b4a243c4870b21398e7318e6d0e3e39a28fbc85f241147ce87782b8a3e3053404351ef9082217490451ed8dc6210442e8e88a3cb135c26c894ea3bf09bc14f51dd8982207415d51db8182037a8ebd1d7133547660a68182a3af194c4c851d58ca62c9a8e7c4bd0d4e0ae28e6c6e30d8e29928e5d2130da91e8612f87a0876702341d94c238cc2308a8b0c09722c12fb60498bec823b180408e50c981324322602c08d18093cee04b8f3aa38712a42674baf81262eba5d5c25b175501ce04b8072a30b02b48c24e07829a381a8a1c663228542c601390b09bc7149c6f142398e2208e277dc1451df53aae3628eaa9547180455151c1816233b2680c2731a01369e39c8da6996f02ec65b51bf84ca493a43ec09b10f915460a58550a37b099c8fc51bb803e49528a5c155229544660aa9118a26f028c89b50b5804a42d273ec6631cf933963298ce488db02a4236518f814a019a4efc15113bd1d1e054874697bb022c5ee484b8016212a8a0c73b231d2fce32f8bf28a27055428945e78bce45028dcc7370db146de39e90a88fd300ac3f451ad82aa11c2875c64121d546a639b872ea0db09dc83651a786ea106a8d2c0850835468e381872ca34311ac8cfc27b010d467642f86d0a337184c36c519985560b128cac3190e5d463e18f872e98d318140da865b18d1462600a800f038946161aa8182a2ff16a432f85d499bb337432451778d7a0b228b9c02f1351164e0c98592a2e312a42b284cca2df15945cb51658e721cc28b1c03901bd40662939018a02f405c81486331f8d41fe83f8b3d0cb22b7283fc6550ca62b4280cc52f12a92a862d385f690e72a844394aa581520a7a435d0d1046221aa426caa11b5e21346d94aa1a0fe4062303caa50c0e2a82289c0c90a25172604f85c8a2c30f6c2bd847e8b33027c2cc515d8946146a8adc15501c1455e048844b0cf1454e35f8379229f16cc00d50858d8e421439050e78bd23c5a7afc1a121cd3d367a681dd1ebd2fb60a080f517d9452e23185150ad9451e33085b50826191a8a2c1b3036e241a703ce07025d1a2e00980d68d131a24042868aa287083412751418d5a1acc35c913ba22244e613881d4a26f08d401b8064a26b00c41fa8050a26705fc752817c8b7f19642df411d8d92167c08e51298b3e1804368885d1086215437985bea24f126c25d51238a4e127425d51078a4e1274883511f8e4241843694c05804a3012666c0cd1825160e6668582a233145409750fb827643ea70ac13b1c29441e40b84baa1f702648b650e18d7a0b3286dc13b01c9436605b80e4a1a7052407250cd885e41ec61383a6a19308ac02d50c3816e0d9285fc53508813d7e0ec8f5ea1730d4c09750b5811a0172858c22b00bd2df62a588390f250d5e1ab8b7ca1571d5c23e475b8eb61b52853c6b909a9428e3ec82baa13b1b4488382b8a11b1d0438a83510b29420e1e8901aa1030f6c804507f87aa0f441eb9056a0fb21ec904507581ee04ec0b550738cf61cba6b8c2271ae1418e92b8b6ca09b1dec5bf4ddd8a4e3772707ce0f2401410e0ec8f6aa0670f2c311502b8d360ae280cd01907b60f748235019a0860f7c82250158b4e1752809c6b909a1360e6c18d6ea00f1f4415d50018a76302a7fbc0f51c513fce36387209fdf0c0c884440586d610127f5c14122dd3f9e42e8fd58fa20ada7e8c1b723c53f3670b86d4851b017414680d09f9314ac2bf4fc38ebe46041da486190c201727dec667219d3ec633387149f5f033c2604f4d9e9a078c7c44fad83ae07646c04fa99c160ada7d2c4a109a13e8625484d09f1703bc6974e939d2603d407d8e229d2738d40788e929f071fc44414d8383ae360a41ed0ef10793dd618c82f906c53dce7308d1503c239227b4c81d24013d861948f5785560b327a7c1dd03b23d7279fc5a70bf53cf60ee8fda9e771d943fe83d12589191632186450bed0c2e09e830a9e5b0c4483f4f278d721af40d54f2385f60bc278ec02b013e014278bc46907913c3e2f68d5a9e0710d477fc3750831334605c81208a27144c09a47a185b608943d0811f0002001c66847a18f424644939876f249e000c02d4efb89f20492668c25b19a11f8e0a087e29df302840324ef589560e0c35f4eed8186004406b459384c60732075c14701d5) (q (ReplayFast.packedGroup 6 0x19229bec26f042d2cde2d485d5007a2cda14cc07f053107268aa81c9044a2db29b0c19d267128b600a8a2c9b4b3eac6d281dd1fe1287e1ba801a941f4d8450784dd143d4d8626c93609fef4df471d8ff71a3d4df69bd8d3501f63a5a9bdc0ef01e2353a9bcc279043d418e376914920c54dde31981fca6eb319401f4381870210623acc759056d4dce6c68fe103ba3e6227bc7dd10aa13dc170537185920b1c9b7c27d03a91a4e1408692a6db3bac19b8ed6a6d7119c1e4536986060cea801d00320461c7c813529f88a24a7a9acd3591cdd4d9e57c86bea6cb00840235363816e3d3e09d916c8b0714b42c14ab39566355c7a78f4aa6c3138c505535f8366478a9aac15709a5447e03e807b066541861e783dd1b0d30664dc84d913692cde2d4864d24c6175257cc2ad15f12c4601b8c18937f26fc4f484d713ad2696778935d1f8a26948014ab395664d5257cc2af0035124622e8490950b09fc0ea48bb917622e42738a849177138426c88ba95971b1c8304a8d9fb240fc16d8f0694bb1b1c88f48c394ba230c5468af89567078c0eb8d64953f363c7f181dd1f3929b673c8a63895a2b2a525cab3153e292a528c2a51fcd28a68f18a28949b1af416248df91be294453184d714d9237e46f84dd09b22932559cab31622135c59b4a9f89ba136454f5359a6b23ae29aed0031fc20cdc794535b86060b7a9acc0f11b314d5e0678e3aa6ab3e1c7a78d78a6a700ec06e4c0f8186303a9a8c14f066522064408f8703c235e29a7c5670a354d366fc920895970abc35f488183be07a46b2431791023fca18ac315062d2b065658ac0a5c306e497049cb85ae0b220dac1b51395180e3018b4896171b8c3728b0a88eb1ce423a5313837227f27c1c6bf09a20c442f2822895db3e0c3914ac98e7a443a55fcac90a4e14a455f4ac995da14bc564514f86564c4c17744838916120c0434fa99f521702573c5b1229d13fe42e885b1052417c57384fe90f71b1c43d534b86524b3a9a4cf5f059930ee01e8c3aa68f0fec27e53458ad21cb29a1c4e711b9207640e84bea59f0aac9679198a423484459a52e3920e4b8a9a0c52510814cfe33689f2a67b0b4c85445a18dca1682976c16125d9320e880882d99060ae2244c46b0e61120624084888c6f20b431b533b814e015a90cd219099d4ce601e81bea1d71bc487553378c3246e2830c6d320c21c8a546c4e515191b7e13d8c8885ab0b5436f458388ee160a99ac2d30db94cce16082ee851f0a3c14387f696a31b8c3728b50a66312a435f532f88c6106a996c5a72649378e0678de2a6570f0c1fc532983364c52956c4e125594c9e16782c6a64b0f0c2fb4ac38a7e1cc255dc16106792ad65618ab493a7138c545449989321b4a4e1c9c30cba19544e949c39576195c4e14b13802200641d34ae58dce1b945894ab595ca14b42928ab495cb2adc2948ae49b531a646224b218d8636a258eca7d0a5a2a12566c6e51641279658e87d9056e1a8434d8a64938f279432a8657138d2796566865d13c9297652e88c295f7136426e84e111752ba6584865713a92a7637386e515d1297626d84df1539292e57d84e3151d237e46f8a5c91db0a2c19c48df89c6292a461c8ed1186135c46f5323a63e0bba81dd31f05e13cce250926a9e5f3cbc81d857b1e653cbe2ba85731e5d4c8679890390aee40f298fc2b10566006a98ec5ad03554c6e53b8a6920ee296a58fc6e70dca2c7a58ec86716394c561378218a1e71cec18c90f305e64c4e13d872ea1d70bbc87586bea27f034489f8166a6230ca4163530f8d8e384a986c6c30de20ac42d686bea60f2d3c32b89fea60b0e4424b4add95ba195432b89c88b0713942c149f993f2195432b89ca93f327e432e8adea607184c36e530185460ada97fc1b3056d4bf685b81bea5f3169c9614b218dc61b9c59052f785560ca417852ef85560ca417752ed90821fb419e52eb8de2006c1589152a53b31ac189929c95bb2b7432e89f6a5cb0dd420f52e3967a196c4fb51f3a3e61a543508e12a5c3482496ed06b10ba1a947ea4fa98d363ea296dd0070da94b660668c0aa5871bc49615269836649a2365c5430d954b4e2d986bea59f3d7c17752c98d724b2286fd0d121be0bc2966c4770af94b2e498852512654b260e885fca58b1aec17752698d8e49a2961c2ab1d554b06613837500760ea28f9ca650fea1a6c8f952bf8da606b480352bd94ca4aa6364899895b71b1c3648ada99cb4aa467249078ca6195c48352bb85560c9417752b992be14b44c44bef930214b44ac4ae7a21204645f74ab995ce14a455c4ac195de14a456052b792c614944b252b585560bda2d0c8450b414ace06784bca0b71f6482d52b18a4e14ac4b94acb8a4e14bc5654721807a0eaa365c66d0d961c82561c5270a5e14ac56152ad819e3a6a955c01504312eb62ea83a1175944161809104a553382c15d458382c2160a953c2ab05914a9689386bea547033c445529f816e43ea94ecf5f23314a6e1e184cca5031b24940529989b2299294bc1790b29428e85186f69093214c42485a30cda18da94ac465010d4a4e17c82ab06260bc2947d28f12a614b44b2528f8a5e14ac4ab5289806a019a943c4d91d35473e22c85909d373a6c8e7528389521352569c6550ca62b4a940c6010da149fe32c811ca4fb0ca4398527b8de2) (ReplayFast.packedGroup 6 0x5004609800b01da00ec19a856f027605a43d3876b0eee31fc09aca2d01ad047e0ad808d2802304c0058bf901da1d0429b859b0b2a117426283350ade1b140b6811f026a3284693813b02d21e9c5e8876b0eee31fa693c04502b62fe40768d3509d22f4463f822b03ae243c69493dd27c13286650810101ea3ab2650cd711a592f465e890b7280a1afa08fc3cb02b62fe4076845d0076023419a8ca1282a506417c80d722b6005405a8d23027205a43d3918b023e01149be8d7305b636120b6c15b011a5004609800b01da14dc3a085950b3600ec19a856f20f613c428a8d23027205a406b87a7016a462c090413582da0f2c3a0815b0b2a166c04683350ade349c388843906c604d40ab8c7f0eee1dbc3d581690272348c06090b898ff31fc08093d49a4f03b401d808d066a3ac48ad80d71a4604e40b487a70ed61ddc693416d82da03d46b8c0f71b01349e0228a2d18ff357c07b8d2689db44440ea42d5802a035a0b6cead1a5a0f5475441358076174c63f400b9826131426886c5026a002c16a837302b61d0429b8c130b36422401d808d066a15bc0b687a70ed6007c02e84230752169c60780d70d8a04d400582d506e6056c3a085371826166c2ca845d098a422401d808d066a15bc0b687a70ed6007c02e84230752169c607805b0aa6369ca16940100b20454a0a84ed00364f7c85b8f5889db197419a816d0f52208425983df09da26848f78d3b8a5225ea69cc2cf022904d629b874102b6304c2ca859b05aa154c2ae908906e650b419a856f011a05b43d3876b0f5220848d884c528021b14259813524a213b469c80b501a6030c86d8b5f0d7e3e0c2d38d370c16225269cc15b06e600ec046801b1a7604ec69c4d3b86e600ec00d908908ba2d7c8a993df216e3bb46938115282a35c269cc0e5000202ec02d8b6127be42dc69d82271a71494669a8d3f0276494209ac03b01824bac09a542d929a0b5619a856f011a05b43d488210ec6056c3a085370b36500425983cb072e0fc4a08942d11360b544c8860d133d50b62758db2a85742dc50254298cfe08443244d71804e1ddc6b8805aa84f35a410b40bf82a60bac05f542588c63bfaa11c1a10bd60752a10c54b016a507e278812ea83b35a4874541b8d9a188a691cd231a7e03d4746541986823282a0bc25f22bd4e7e888939ea82b0d3c6504b6180f22d82650c71508723282a09c36b089a0edaa08c01f008d348e08080f71a45503e03d80830925469e22c91a6a81b1d04a05c5370b35500e0079402a81305540965407807a006c1c793f0a80b17349f85403802e0ea2a00c15b0e8214dc9ffd12b0b354ff64c1889702c224da990c73d0b35313604d8c4c9e5f3cbc99053fb8b4e184c2ea53f9815248a29fbc93f1316058444f53f584ea4b548494c2f879a30ba9ebc51f0a360dd499752dd8cbe4f5a8e7c41514193ea62aa91cf0a310c2618486971f510c2696e86d0838f00f418481c6a7e7111423d53f1807a071a9f7c1d1037d4fb62d883c50bf50e0e35c851b0a3e0e0c99749e98e5a15944ebc4630831229e35e84ce914b4fb445384d9114922b64eb89e909b622b29f6c4e709c2273a418c54b0242462c41853eb8cd6213a0b7c16f27d30c741ae53e7895a13429f2c2f905e60d8c0a693b2a7c700f450f53e18e7a1b6259fc5e10bb6403256fcb3f0cb22b7a8bcc14f22f14f7e2658d68a7bb17b465753db84ee021a51ec44d14794f6605c813902411f963f290b4976f190c5db4431814a11642188067002610629ebc5a90c91211642287eca2bb14cc8ae4ac3958615fa9eac0f51d394f4e1808ac2a7a314fc2bf50fda1fa48022c0c8670fe2219441f81630b02027419e53cf87f6191a9e6c643083521163ee82e1854a0b822dfc8450b7d4f2e35d82c88ea31ba41528750a79335942f08d86a78f17ec35d82cc94eb0bec53a4b738cc62dca9e2c6bd09a14ade2fa8a84890f14e424350c9804a432279dc4471e754ac695892b6a3ef190c8fb45c982ae17228a1c2fb228542c604790b0a3830fac8e04251811a09427c5c5311f154e4e3339392946b1b8c51a4a438dc6290a9e1c73d26794f0686b803ea2d303cc8b4478d827a1e32146c0250519169607a8f3b07a2430442c8009000216929dfc297052a021a9dec5290fe94eee39682810e614ee68729352a76f1a1c39753b580760e9a9d9c0af18814ec6397827b229e0bcc063812ea75f09d467d53ad86460c84043482d905a4da291bd2371512138c57a53ab969a195457053a99cce36340788eb2a74f095c12a8295043d4e96018805497cb01f45f253a38c9241b42fe53a1a6fe0a729cfcd3f1dba0764771511ba23613429cecaf910e54e6e26793998d7a0b1a3d0c08f0f414e5e2ea85ab074d45ee8bd803ea72b1aec1634b1d82ae0cca53fcb1d0a5614bc53f53938b5a06ec2ea53918352087a9c7cf7f1b6607647dc538d837e06641644ab7a6d2283a117c4e7156d07de0fb822e9f17154c5cb4e939d26351c7c58d16a71712848a941c996e207245ab5389854a4e0a521c6e90dca290a51ac6e70dd228d29c3c69b0fa54e1618088ec85e3055c17853818dde4e027accf591f7e37ec1138f629eb33d64111822b1be53d666f282251eb14e0e18182e0a0c72dc401f906316cd4e0657c9330843709bc10d4299810a0a629bfc26f04ea)))) (q (q (ReplayFast.packedGroup 6 0x24725efc52d12392ec610682fb22862d7612a80a300cd2bfe17686be95e715943964aed86062bb49b445e79b36179c3244845860621149b449498d861b1460d8c9884ef2e2413b8cee89ff1194616430987a2512c66f427787a2337a00ecb5d1292033435784ff003a044c8b38cc2803b09dc00e830915e64612352cfd50d4a170a54dc3bf09a10c2618484ff0d861b0435793b309a1288604b809519450c2600e8b5d02160c24076894917122ff46568021016e025454d44ff803a2d744a484ff02161d1c5c4802112922d7400e8277061203b45fe80b7144233bc04b8a9b808e297e3af918d01cd288635784cf09a2119c917430984ee00745ae89490d5e0f2c26884cf08ce13fc085830917120f6c9178cee8b7b02dc07344ff8d861b043118cc286131b0c3609032851b111c1dc42778d5e133c29f84d108ce156c00e8b5d02ee05c40bc89490d861ac438686c10d8a13fc146830915fe2c04043934d20fa288418082ef04ee0b32184c94916ba00740bc817102ee1abc267855b09a2119c29f84ff051a16f41848a5f0d8a2c3a52fc6530cb614fc83e942d06021c343628b0913aa34ac51245bd89fe1b04362896e851b1b0c36086c5051a06dc57f428d851a1b0c358870d0d8a06dc52f8b01010e41f418083031442081417744ff8d5e133c2ad801d16ba05e40ad89490d8612d425c84ff056a451454d8bb10b7a48225d8c1b7132916f643387f110ba14fc361870d0dc61b1c83e831723de215418086270b7a263c49a8d2b26d2247a27fc6c1133e1abc267855b097212d42a9853f09a2252436186b10e1a13745d8899512ea482427f934d123d2ec6894894d0786265a5ccc03d18fa0eaa4f1c1b70366278a54dc1b72885274635282b6851b06cc36186c513a100765ae80cd021e1c2c38086af003a44ac2cd828d06df0fa4268428d8d82479454d8988803b252436186c10d5e007461b84d107de188a00ec01d06de51442bd8b5d01da252435784d1099e2e643f48747176233bc5fe808d0156124405b842305192e661f783ed19dd1d1e36186c10c450dbe5ae80ed12922f7c1b78c5117c602dc071878b0f261e0c41287470fd22e6401280d08e8f0f2c1fb84eb0af6312a1b7cb5d01da25243578da707961d1c5fe80e30f262094275857b06de33ba3a3c6c3005e07140cd81c10e8e50da6d3c6c3005e07140cd81c10e1a1c243f48bc504a530768c0881e97bf1b0c3578c37183a070401781c5033613443a3c70d0e120fbc3a387e904a500764a4870b0e0215bc2cd8bdf003a30dc5e08c1c803b02ac5ae80ed1b4e13ec3f48053173200740468ed517c52f7e38587010b3615bc5ae89490d861b040148bdf1b4e1fa431180ed1762023476a8bfc9b4f2d74076894907960fdc275881f231a038c5fe4bdf8d861b0461b83f70c4527460db89d096bb369c07980fd17be513c5ae54518d861b140db8af0a89f029c8d553b38786186a5aecda701fe03cc5ae4da79b4e1b0447c4da78d8a237426e88c109b223ac25c84b5289e2524358870d1b4e4ecc29f8553113e2244a16920909fe221aa27c6c30d8a3ada9d9c70b0e021abc26683e50b210ff61fe8a3c8373196c0dc4da78e162c6c3e484751b4e0a0457993b2a89b083463551298b3e1b24368912910ba0ad442185c2a89700f4a1e5097a12e28f2a24c435075950d61fc9435288f10ec8a64861812228f42148860a88b1dac02e54438d861b044c954418b3e36aaa1fc1710aba16522d0c6530b4150f636186c518292bce3578151099d236657984e711b1239e26c84e111cd50ee067896e961b136427088ea92932524306860f161a1b0c36086af287318d40b64b0d8d822aba4a4cb0d0d861b044a484dd168150d6052809f07f12526a1b8949078650d24a4c6c3129150de35784d0a86b1b0c360816c961b1b0c3628afd0d821b143068b0ca8670f1c26954318bf217f41e18622a85f198c2d78648a85b06dc9a6541982a23752a0ac2ed235a43aaa02c67b0c9150068ad8518837306e41844c61802231829efc03b18154f560db8308a75f19ec8a0539d8cce1752970d39d0035494623593aea27f15ac3984f8f88d6118c3cd42f182aa0bc27a9c4a90701360e7a98d831ac13d4e7a981dd03b23d927a9cf5303c63e3a768c141028a3b4286dc6ff0df6093c8314d6f83ca075c6b741698aee05a285cc0951fe7096c3fb4f838d8e196c9704eed8a863fca76ac0b7027644fa754c531025d36169ba8375007d35c625084ce9a5b00ec6094d2b8cc6083417982ef0d76031c88c864c9a5311ac91c4d278182031428d4d2384f64eca659c35503292fe609e809b0efd122634484890d192f4613d821e91fb1cec9d687308f4f3b542c8416d82da1dde304860d167105b65a08605169104d63078b40823f008c023400ba802304c005815b17f203b429b83350ade1b1408f82211d4a199c09a887118fd04d6046802700b61da43b787b90f5605a409b8075027a04e409d8d230182038416c8cb3026a040475382eb1d7104d66988d091a55047ea00800b023e04d463f411f823e002c29b874102b616542cd94010ade0cd401381b3011a016c643876f0f5605a409e813b1a62040475c411f823e002c0ad87410a6e166ca008ca102da04d463f822b11fa078c0f283f11a6d04d6609800b01da00ec09a416d811a) (q (ReplayFast.packedGroup 6 0x21e2a52cbf11b96026ca52944981ee51225f8d4b317e237140a781531b7236d465d94b921822162a5cd4bb1ba22fc46e281571b9e053c6dc809307e252e46e394bf008636f409b81d91b7652f43fb54bf88ae113c6e994c11b9152f60218dbd0102098c12e94bea9732fc46e281531b6e053c6dc809302ae373c6da94b9008636f4040845303ba3fac6e082631b7e0764a5e8dba97e32fc46da54c186f6439a5f8cce3026e03a40218dbd04d204dc04180810f2243043f387b503b207746dd8dc11b86127c2c6909b04620cd46dc8dbf061e024c0c985930e2e2fc42eb90931ba552fe6df8dc1297b08c424f54bb808607846de54b9829e36e4a5bc0f51b69529e6b4821ea93710bc249548181320254660d4811b711dd62f681d4808736d43ba8d0319c6010a3bac07b19821dd296bc0f71b99330603d837c8eeb51fc6dc8dd10eea37040f28dbb005e13ec02780ed1b9a0fa48958dc7294e372a148c4551ba5010e09b80811a06010c6ad81d51b3636ec1488dbf03c6374c1338dc11b6a370ca5b82c10b1a4b5c6e58db92936025c0a68cbb22d9010e6da8cc11ba217ac6e985ed1b8e11540218d02a96f340c6e181e31b820d541a292d71b71010e6e38dd30bae04dc07487930ffe0ee41dd8043001245b484cc26d295d3306681807b010207a46e18dc1058236d466090991b7152ce8958d02852336ec0f381e31ba20a446e052d79982374468180931b8a02045c98b9125ae36ec0f18dc10522374c13694b31b8e17b40ea945d1b9e115c6474291810601ec04085eb18420a7c3468d9b05fa0a42a59c26d08aa323a96bccc11ba233ae0cc8cb89983340c0498dc517262e446758dd3296e079c6dd8dc303323654a5982bf0bae17c46e386bf07ae4b5c6e781551b6e2fd43c990c10ffe1d94a3b80470962001442b83b71b96113466054b7a96e340a675cd0319d652de0f48dc0a96b078c6dd4ceb9a06024c6758db702aa373c6e28b931722079c6dd8dc303324b5c6ca82bf1b8e17cc35f80c928ed52ce04085f51ab54b5e049813700f602041eb845325ae097c1328dc11b7e52c6118829c99d733aca588dc708aa52caa58c15b023205645c98b9128ba33ac68194b3089611446e58dc929620dec5c98b91007a422450f8af90be621caa59c0bb026e45b2675cd0304ce09b41308dbf1b8a370467594b183ce36ea675c32719d552bea398dc4a95b097c1368dc11ba602c422f92faa957118c6e754a9828e52323bad47f015200c402787750221529e04d9449294b514440a87928e9702a43a554a384fe11a434654a1a256372aa4fc311079152760a391c7236a47d400381cc99bb07348ac87e297cf374c042807d0896115422b84511b96371c6e78dc9078a0f0c5f385af19ba154c24b4be78786435c2a990a486170cdc90187e706162f9c6da82d91b6e03d48b680b5025945468a8928aa9372e4c5c884470892371ca2e8dcea51b112494654998be61afaa4bd4731b7952561f785ed19260f22a49c0a9010d524609e825f1009523e6db82d90259523613291c6a61309741318dc1261236faa3bc3791969508e12c825b04ba09846df8dbd2846374aa25c3b70bba37420d1c1a1033209346e58447044251fc6dc809b291a0bf40d19261868a370a0d1c1a11b7e068c0c480151b8a0bbca3b8265025a4984a258db6a91b06840cc93f90499522e1f48052a91301fc0548dc107d200641e485ed03ca3742a43c3f700ad5216918948386aa370aa40cd0328ff00c44178dc2a8fb027423f547b879a3732a3ccdc528ef051c6da547588aa0ee23e1c2670f8551ce1608dc2a8e30fa49d9546fa8ce203a8d3c42f234d51b628a90d6a8d704ec6da5469829236d2a33d1c5077149d668183d51b991c9e3938c850b21333e3f19275199d2bee1f390e6945f1b9451748c3918622ee45d8afb09d2138c46a5465911e224c26c889ca8c7196c32c89cca8c313842738af0a8bf07a40f18f7ea8bb132c888545b81fa03dc7114a01940227ac26c89d89c4303e407f81011c41479e04991e685eb0bec17a545989b224ca456c8a51159515e57c82c6a8ab22140678900945f1b9c3748a2e934b3d644d254538d86109aa28c4470af60f3423f544f80260f22a25d1d1237d512609d80e8a88700f41d64d9d811636728e4c03301bd3d2601b86c30d8a3d227b9c03b01bd3d261ba94488e37025c1ed847f0e36011a23dc77308f53c2e6cd8d9504a9394e16b82c69c9345b48e492a09b07360c7b78f9d03b2363a6c1cd8303c2076c6ab4d839e96079c6b242f585ea054c177417182e210fa6b1c1710b2925a644b80cf12d12a7e4408a9e9a87055428481309a43348478581e11a8134860f381db1a85344e7b98d131a4207747294d55818e04b2689ce4903be344a6a9cd831ac63d246a98d831ac63d246aa540983aa0b326b1cd8303ca079c0ed8d629aa7077c6a953d581524ece0188052a69b02a402b51e58866141ca125185802200641d5463787fe195431b84fca2cf09948b64e4983c207a47245143863e2c6a416c2a510593d260f081e903ce3d22894d1c5147940ce8e283b6a00f12a42904bad8cca2eb27eac60d036e401c9044ed581a6044a6d3c91d0a562462506c017095e2834a04851898fb25bc2958988989718349ea4c2d9236149c48c4bbf8dd62efa5f1c91b0a4a) (ReplayFast.packedGroup 6 0x374400183ed1b82077c0f28dbd17e336ec017819906e6006a1f6c7571ba232eca3f8db9008602a4957949325f636fc1398dbd032637145f8813d07da372c0e68cc123ea52ca3c4d47f1b7204ec12e87571ba252041ec928d1b9e0fa484a47578eae374c3c48dc707de0dcc873478986fe3704a1187891b963304a3f8db91b6a37343bfc447027603dc1e68e488eaf0dfc6e094230f12372c660947f1b7236d409d844b0efe371c6e6875728a11dfe1f7877f212a373a3bfcdc31e9e36f41bf8dc10f12372c6da947f1b721dfc6e64f4f97262e44a4a8f23857e0c423c4c0310f113bee232942090af51fc6dc857b1b991dd6a3f8db9088e11ac6e7947b0aee51f22a4cd951b76215c234854903ce37422a4c5490ee9215e77d8043010d1e8e02184670f4609c477d80868f47119c3d1430b9b860c2c6e08265296e024c42b8db51b96323c058804308864bea185c26528d6024c001804303d2078c6e88dbb06160664221803d143e4f746e4844d1b8d3bee0568db9016231066e58bc19b86215e1608db510ae37124f0c0b10b5e021422c829d0f3608dc327454d978202ac68189e10a992f064f08dc108be010c6208dbd03ba2f046814c4184fe021a5f3c37315f527866e8845f17262e44058827507e2124c4358dc3016216341ab8669053921ae2498539092d1ec633182568e9b02c462046418086190413a86e08c83340c2a6cdc103ba45446de400380064f9a1b2d2df1b9103ae22d8dca8047031c0649498800736d401180b50006110c233845b1b9e372c0a48cc12369000e00786410006372c07592551a0503ae0758dc1002e19041e481dd1b7a17b40f48dd081d7000c6e580170c820f2402180eb01621c6462092af17cd000e00b86410792175c0118cc10f62373c6e690951a061d341b28ce307b637043c890c10a9a1ed43b28dbd008e000c0e6474d8e9a07746de47b1998236d401180b5029211248da464187d2340c3208dbd0a9a1e8e6e0874d83d24f746e8454d802a010c07582710a9919061f48d0303c20f9c6e843659b6a02d467180e681d736d401180b5002e190413a827104e609bc6e98dbd1b8a36fc0a391b3238e33046e580eb07d637442ed85930f6a0fb43c88d0319c60d92075c3c90bae03ac8ac85928c8336d401180b50086021ca498089015a340c6dc80f51e9d1536a5e8dd30bea0752171c04303be07846e094931a05008e01194af055e0b8c5c98b9104da09946e98dbf0c8221ca171c02305c642646e942e38046096400a82e3043e36fc13294ae85c709640118017001e00545c98b91263e12b40ea818b8be21afa03bcf231ebe0bda011c259002e003c0218dbd04d209741318dc51b8236fc01194931a0601dc98f82eb05c6062c435840b83b236ea0c5cdbd04c636fc03b8017001e09ac6e9801517262e44320920680ef36f412c82631b7e09ac6e9801517262e4410f864114c5008e6de825d1b8209a46e28259008615340118333055e2782011c26b1ba611946e484691b8e0dac2358dcf155a372c1318dbf04ba37041348dc500ee02d400b800f05b24c7c17582e31b6e13e477d879d0f4647143d8840b0c4a21ac6dd818b0e9a008c681837f28f6512a2a6c26b1ba611946e484691b8e0dac2358dcf155a372c1318dbf04ba37041348dc500ee01d412c80b5002a1c5c3408219043e08c416c82eb1b7636dc0c584f91df61e743d1874d1072008c2a68d030aee5292556c26b1ba6010c22f9308952315cc224871a8a932e4c5c8945d1b9e06946e681a100224f746e98dbf04ce330403f8461077e372432786330a92014c68145498ae6112c1ed8a990f920d4c5568a9108fe15243ab54c1827e4a32a5fc61b02da3742a5ec44b08aa372ca5dc7191b8d52e613a8087053e11ac74a51519b8209fc0f48dd10bd6356ca5a4857828e03d442b9151198221e643c804690af051c66080050002008c0728dbb0f2646c46ca87ff0bae215c6e385f51ba652ce225826d238d52762348043284309d4a49477f81ee04fc224857b1982010c12e877f1fd645b441c94211b6d310613a8c409783075c0ef8dbb1782374264bc0930202011a5ddcbbb029604fc6e28db924c2325a5ddc3d11982115413387f70efe43043ff8db525422eea1dcc5d707714dde133937685a3175ca4e8dbd04e20a7c14e82fd1e16199c30d82d11b85527602185e11ba611ac96bc275010d42561b9846728fe36e49b58dcd1b6a4b5c6de85f50bda374c6e88cbb2942112c84a4cbb808609641308cbaa12b04ec660857b07b2425296bc4cb26d62e4c5c88bf11ba2179401893669977524c6e04bf183b6077c6dd8bc51b81010e5f88d0300860f2c03d93b297e3010c5f88dcb10f30f6c6e640439b9a2fc46e580430892373c0ab8dc51b6a05446dc8155197633042bd80f7293a3852021cbf11b9604dca598db9008637140a981571b6a32ec6e792d701ca1e4c40a887c808721e40218db4a93b01ec0408335066e0a7c6e04043808636f45f88dcb198209a4a4e54b397e2372c66080431b7a04dca3f814d029e340c6da8cbb1b8a09a4671916c9983025c04d8cc0a94b51fc6dc48798bae21e46e394a51a060fa443c8dc70106421aa52c5d710f2371c0218dbd010632bc0f08dd090f336d46e68bf11b96111c0218dbd294a36e4a3f814d029e340c6db8dc5012e))) (q (ReplayFast.packedGroup 6 0x11243d18dce839b068c223845508a6372c6e986411b9d001e0cc80eb00fa068c68181d5000e37040f48dd11e1e17ac1488dc6800f03ac03e8043016252f46e58dd3088e17d46e34003800e36f4a398002800f36d407580890346340c0ee8dc1016202b46e58db901ea04ec402875f000e00048b6400781d602240d188791a05000e6e280071b7a36d40a380eb0112471c8d881cd1b6a03ac04481a31a06000c0218dcb19b202c46dc8dc117ea523c3c641cd8346340c0018b93172207346e08dc3057e0a64a5a41cd81d6068c68180ad05a1001e6da8dc5028e03ac044807f0346340c1db81e103ba37446e080b11b9620148e3916d0ebe47d40008007008e07341e885d7061d0ede0d18ce31a050d96118829a861715dc2a7419588b21762075c0eb032a36f40d181dd1a0508de00d8389038906560d18d0301d607a46e881a31a06078c6758dba81d7068c6818dc10782374411b81951b9603ac6de82710bda1522075c1951b96370402183b701d6112c1f640eb88160c2c6df8263032a372c6608dc101d60d948e3440b9b8637043c79478876f0c2c6df819304c606546e58cc11b8208dc042844308ce11842348dcf1b92374ca34920324e632ea185c1a31a0607647a741959b82010c1e08dd1046e116c97d8dbd032a4abc6df819307d615346e980eb053e0a6c13982211b8a164c3d787b323a220d49bb91bf1b9236dc1d78dd30bca50bc664946d09e215446e741958782374411b845b07d621ac0ca91c0846f0f046e8823706160edc1f8849310d6065621c8194876f102c1e08dd1061608dc1db8dc90bb30fc4a4d43b79b8e0f04185854d1ba61154075836b0bb20edc3fc91d1053e0a6c13782211b7e064c9bb45d9834649d2205d2291b790c2e6e38dcb088e068c68183d1198208dc075830b081636fc14f82731b8a51e4a33948c8817010c957430b846e010c97d8dbd1b8e0c2c1f6d2d71ba50d968fa85928617111c0d18d03198207646dd8dc306aa0d146dc8dc5027a39246df948d23ea46f211bcdc7010a08dc14f9317088603ac1e081a31a060c2c6de94831b72024c2058dcb07da374c23583651b9e471468d92611b890fb60d18d0304d607646dd8dc304620d146df9479177601cc1f6440b8346340ca418db90126110c04280430a9a1b8422c8aad1ba6373c6e4813f25e90d960d18d030a9a11941b28dca86174c5c389870f0782374478585eb0616372c4f087130e1e000c02181d107e210dc2478ea90a6e4a4c1d285d1274d0c2e04281a31a065214168cbc11b7108de042829d010a068c68182d1053e08dc1218dbf1b7607646de8dc321360d146dc830b1b890b46042829f032b2e4c5c883571b8503ae1e08dd105a206546e980eb1b7a17846e385d7195e021414f42d181d636f42eb83c11ba20b44610829d1ba602142f0830f995e371a168c3c11ba20c3c16883e71b8d0b461e080eb1b7a0a542ec8dcb0442175c6e881a31a06178422382d11ba6176ca5f871f1b7e08c4205471f9b9e3304131819324c2371492b814b0d12480c3128c108bb70f046e881a31a0607642e88dba861f0f040758dbd052a175c6e881a31a06188430e830f1b8e17841688dd303b236ec118926124ae424c344846503850c3e1e085d701d636f42ec8dcb00860ebc0438467061e11a46e9430f9b9e37242228cc1066a09ac9308dc50e3e052c90187e7061d1766021854d1ba61784a5d40eb8bae09c46ca8d9b01d6372c2c6829d05fa095433386db297d03ae2eb83c11ba2366c6df80430bb2374c138808701d6371c0d18d0317760b446e745d984e23084a5c829f05fa3c2c331868881d709c40d18d030a9203aa1e0c1a31a06000c5c98b9103c2079c6de8dbb1b86066415f947685330664a3b41a38346175c14c83c10bb637021e0d4a10532068c2eb85d91b8e0f046e987571ba2010c22383cf0f1209fc04384650eea3724407836b20650a660d187571ba202a46e080ab1b9617646e383cf088e175c42b946f28f9068e3ab8dd1034636f414c807d00fe0b8a14cc5d91b8e1d5c6e881a31b7a17741e08dd328fe36e40218789053237023c4cdbd0eae077c6e845db8bb2371c1e08dd30eae3744a3f8db900860a663a682751df60a7c6e580871b920cd46608447079e11ac1b58dcf076e04fc2bb87fd0f5605ac07691aa834717646e383c11ba651fc6dc804304fe366c5428d5b28d636fc0088dbb0bb6021c027805308be03b41e581a328fe36e41e08dd308be372c2358dcf0aee3304221847f251a204412d87ab1b8205ac19a82988bb71d5c6e880a903ca37022ecc3c11ba6176c5f885d91b761e246de948915091e261e08dd3293a1e246e045d997e21d5c6e883c11ba652746e085db00fa356c2ec4bf18782374ca4e8dc10bea36f43c4c5db0156372c6da87891b99176e1e08dd308d2010c04383c11ba652746e087571ba209fc2ecc1df1b790f063ab8dd100060f042ed85d91b7a371c5f887571ba20f042ec8dc70bb636f42eb909500fa52240ea50958eae37441e085d70bb2371c2ed8dbd07d2324e0298c93289d0f061e094a09e9f37046dd8e4984de52c265dc29d04424dda1e0cdcd0782371c3ab8dd1079e330422a947f1b7251bca2843eda95637221e0c3ed00fe0f041f6845b1b9651fc6dc84671b9e15dc21f8b2a87830f049d943ed8eae) (q (ReplayFast.packedGroup 6 0x41ae38982fb073a0e3c254870d0dfe309c84d8bf51a4e4cbc6e5c5a914c534ce9458c0a835f4a5c0d784231a650b9617d82fd223e0b94835914d049934ce1d1838f0e2612a417d870d184e2fd48e1932f18b316a49c0492b911624ac0b0894684730e5c25486d9071e184c88d41afa52e1c1c0d78c59084608e417e82fb252e06bc4928d330e0e1c4c38686ff18b2108c24786d9215224ec4c38dcb0b8e12a48b786bf057a40e47f3c3031341372e23b894c9a671c1c62c8423047234cc57b8a8b09ca4cf446e4d3398b2253426b84df1a6508e625487130e0e08e2699c4a9267a372c47541af835e267c4b684d92386154c4c347c3a1fa3fba11cc5531a66382a0d7c2fb124a267c97992970caa108c17d82fd04420a94389870d0e0e266c2d48239127645bc2ff862113423f9c2eb830321ea06bc43d884f08ae1f0a697cd2f13154bce94b86550e1a266c978c5a925af0e6c969c38927014b36181887aa2df12a42b2916f0e6249ac0a98d548b2f503c09641f59f16154c0fa8596847316a438885d5189208e294cd0bd09a149767c5855324b94a5e32c8990a52b16dc9c046b78d621adc35e94a6a4cb49944c84cdb8ad2336a946c6bb0d6e1af46b4921f17a217e2671cce30a3d4a2e06980d50035454609c91509de702bc77948e7855e239a3bfc09b0efd49d609d928a941b026ca28441188222832695c2fb1a5507de32b81f6a3cf1834a164d6f83c635ba86dc6f121b53ea609d91e6996702bc6594d338a623ea23d0c1430f4110160ee8d328683113420242e586820b92939c0b11be939263a08e48a4c317d4a514b9d81622e720e4d187039148a62d99428a44f022ca08517984e645e25dbc465176d05be167816e9dcb14e4772455f8e72157a901c6ed0dd61acc34485fb08d21bbc86b9239007d47d6052944689ef1ba427b51c18d8a4e2a195c32b276145a605b9168a37b0bf49d346df86421b7a8dac0f326f5418e3789062a3671bbc9984e2b8a7238aa879c2f921e5467e15692d29dcb1d04772518f96fa43628acc6470c9a11a48cf510381424532615c3e5185500e601c9102a2a302340b350b384e233ea84dc03b01ad42660ea825922d9425611292f0a10b1164a4d506b82a6332a1a6c341069a1c52819c5152165299e13d864314cd0b96172924c913322640b0893899d71cec67550059b360bba7e0c5a71e7e4bcc2fb4fb182c2136c7e44f7983a206aa7b2c539177d3d6e15593109e9f19a45c34efb8d863ec2779c45f06c93b5658d83650f91392629b92969c4f48849b44e238c2e1b72705c7a7092616426fec59b2256043a6fccb490cda2d326fac45f092d374e08580569ba316bc2d9821e9b9f1934323827b0d2137362518dcb8aa6133a6e4c0ad0309371e10a81aa9b8b0b1c164827d09d9370e78a8ea101ea3592675cceb0e6137062508c0b00760ea46dfc37309a136f618c8ceb1ba9274689887af15f24e32422c56523851d7636382a523c636ec3ac87cf0aea1d722e0c8530dee211c3ec89d10b811f4e2ce86971c4e19222bcc4e7239915c618186c70ae21f4c43d88830af21fc49b445718a7e15c45cb8119108936ee6fc8ba89b7314ac94c4db789c62ea26dac3b70bf11f967238f131bce3a7c7bc8f7b08521f92697c52d2599169622385a49a5304ec0b34d1b8e5634a2626c0fd1899345e067892e9a07478c15d80cf123133f636183a12701157e2af86850e5933e630086c923c133ae39d836106be49443974ce3825a04cc0aa8518840301f41004cd9802a00645898bad07553306050806a99771d047584c1d88a615d41da8c1d09d531060c981ff83fe46fa610c0c52485307e2ac843f08b6134a608c3bd09421b141cc83e907ce2be45c58ed50592444400d4bf5a802368a5f8c033231d2f06060814d025d2eee0508b938066019a5c8d3f703023ca257dc5fd0bf619ac2ff90848c07193412a84651e05068e0d186110c062d02556c019042e087413d91468ff306dc3fc82ba954700bc02a49e18cc6083417d825491cf31ac46cc3131193366c16648798556489a34ec69d20d521ae37588578942302c7d280d501a60f1457c91528ff3382c2e147b38e0e1c4ca1f45b18b620f142fb47af807200bc08947a3857e07441608d850f1f21cca3b478da00a3f1c16d8ef28f1319a412682570e260bec8fb84408eeb1a548e5468b802e1a2a3abc0cf12d91c7e06789628c8309fc94a460791ce23622edc46319f10a461488dfd1bce088c6fa45d98e061c441af455185f20d822a6d3a90a9a388c07f8d2e8a9b03e40798d168a93231c46484d9119d103e5428648881745fc9eb43ed8cc6083432643c1882a0dc21dbc6bb0589052e224814b10090d961408cfc861f03b406d8e9285c710d497242d1818204ba148c2911f82089c7b24291845608947ad41cd8136307a0d1c60715462aba075c6890d2211943264043881e001e330879a8007000c0d18d03000e36f412e826904c607646e08dc51b7e36ec6e1834506c9001e0038db90006068c681804328e6371412f94ad18823702003c0eb015a3704001825f1b8a0974a4b4003800607346e380eb00fe01f40038dbd0522112c2228dd31b920dec1718afb1ba10a4607581a31a06372c05881dd1b81001e07581a31a06001c6dd82911b9602c40f18dc0852307346e381a31a06) (ReplayFast.packedGroup 6 0x12e661384a90e2600ec1ba870d27021bfc6998a150b6e0e4445f4411835e267a091c2fd024624ea170d1110599048e38984a9045e146c29f8da3035e0bf417d84f10e1a1bfc17084b90a5a14ac2b88919122e104420a8391124624542718db714ba21ec2c0826d0ce20c1c3fb8a1523220604443812302c20b5c76944b985c21c4c254822f0a3614fc2b18fef054a4b3443f87d10572033425c8c2712c9158e17d8a3685c31c4c254822f0a3614fc17d802310ee0c0c51b84a90e2608bc28d802323de14fc371884110ba21dc3638db70af236e411784a909a20c0c3898da309520bec38686ff06f60b841d78a0b115e467c69942e185f60f0c51283970eed08be17d80230232470c29f915b0ac60b8411787250c7e47346138a2509b228da392c0230ac60bf417d82e10232470c29f915b045e24cc8e684d9184e24ba117c2fd05f61c4c117891d12663fbc91f9388845f1c94613822e8e4b15c46138da685c30bec8e1915b0bde0b844c5852b184e25c2170c2fb0bde24a4374802305f617bc2b1886d0fb6046417083012386159c6aa915b09521344613898b12e213647d092bc8ac70bec0d785ef13460bec8e1915b0a7e04640d782fd0046158a31fc3030dc621b439287db0d364e0a2b1cc270dc631f4420886d10fe1f6c493893d06064e1c9c142e5974e093211cc52d130d06be50c82fd05f60b943838713035e12a460586d9047243f2172c7070db20bf417d82e48a931aec6e242e585ca1c4c38686ff0e0e12a4208840d2386159c2a48da31432158c5f484d08ac706bc1cf8af88a93355494c42e58e0e28641c881ae845f24bc2958932835f4cf444d818101b61d5c4c381af1c76058449d41af89b625b2011c7072386158c01181af221e22f436c41af8046470c2a9853f05f617bc41e81af09520bf444c822f20d6257c31a8adb05ca152452984d914a915262ff86d110b6417c7f7896085cb284426c8a12845f226401191c30aa614fc17d85ef107a06bc25482fd0c7e4e4c465822f10d20bec8e1870d236616a4389838322b612a401184d10bde154c2b182fd0dfe17341f482e5021e0b34713807d09d908be835854912be138411748cb8dfe2c84434c2af1cf118fe01184a909a20f0c25484d11132008c8e1855305f617bc41e81af09520bf4389870d0dfe0ef4467863f075a1aac01b8f730f0a21a408788ca8f0b09346cd8d528c7f008c1de8899035e435483f91c30ace158c2a982fb0bde20f425482fd0e1a1bfc2cc863f27022be42db8dc500360b5c08490dd009a14540438785040e093231fc04b005a060431f82d7119a516c79548cfa31242dc9f18ce291331c3417e82fb2386159c01188cf0e2612a437f88db113210bc6d1489993be456c6aa889905ae043c79684d091b71c3417d91c30ace008c46784a90e220e4c8eb91cf082a355409690bf002a08f4031864b190a2a1416648cf872645bc8eb48bd895232bc26848999aaa37123c2c7110466424c32540238952134417d883d23861e140d78023239e2572011c2fb107a470c29f80230952134438987851b46226435d837b0ac6106c67e91d691330ebc383933d0bde12a438686ff23663e8459085af060226444588653155647e45a647858ace1c3437f8d55025a46cc188800f26d6169c3c24023a386159c25482fb05fa1c3437f87071132355409684d123660c449b580230bca0b2436c82d69133470c2a9853f05f617bc41e81af09520bf438987071b46226445e925d0db2184c1d784d0917f49e426848bd91321c4c6d182fb082233f42d383af2025226617e91c30aa620f42549295239e22f40c088cf1132194c45f88949133036c44c921b1c7522fe06d8eb71c76058449a48bd91b622f426b84df11ca194c47448bd917a136c54b8653153122f645e8653117d236e46d8af109ca2a1c3298a8895e32bc43298af491b7235c32988daa52b06bc4ae525d918641ae496896120d6257a8b7c4a90b5e473c6aa91b2a0d74b3448b47df8fbe4e227d0c70d0dfe5264166463f8dea23343ab8abd1d362b822f7c4a90e261c34383856515e61cc48b7832f0a32119431f85ef09a9389e25491d9269e060a693ce2717512d3e0b0891c95af3a6c567c919019e221a50ec3e70ba928662a991c28bdf17bc34648b1969e194c5a1483d89521c4c17d870d0dfe1c1c41e8391082222c460586d909a20e7c5fa8af917d122c641e90011162286437f870d0e260bec41e8391082228542548fa12136030ca4c82c891630bec389883d0722104420688b094331bfc386871305f620f41c88411142a0bf416b4a158952302c6998fa517ea467c1d748d191de194c47b48cf9302194c4c248b187923e8241ec4a905f61c4c4678c2717ea0334383925d07320e1c94b86d920d606bc17e883d1a6606bc17d870d12be22c450a8653252a2862458c1af12b248043ec8867035e12a4329928111624cbc94d8ad691631c3494a483d984e033484d8d270a7e15944af86f5107a234445892010f9e417c7f7892c916322c42738a1291a31bd441e86c71c1e245a41ec8d1159e4fdc50e84e70afe20f490048cfa0d60bec38992c125e5232e16b8e931196234446791e711614bce254940319c54a5e38982fb20d612a461390fd97ea4b041f38fa0a0d71c4c38683a3071e41ac69985ad270109a613482651f01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f843c990c1107218b438f90b91b62042c811471f88a23bcc82c45819fae3a9c124c1450eed08f607887130e0e05ac2ca80ed0ade008c1108581086208f4124871f028607fc3d087591fae1ddc75347a19efa3a743bbc4f9089e2df45f0475981da06348df87bd2362078c5f087259a6a042c75941ff9f9e3ddc762818d03fd1c7e81e9035028a13e4227854b106646c45f08eb88b0303c4383871302d6358c3d380ed0ade008c2c0903d028a3ae426990ad17c2121c3c99035107218b627c844f0a95160607887070e2605ac6b185950f4e1604316939a890f1c1c38884868c5b023c12f8143050a03c4383871302d6358c2ca87a701da15bc01187110216134c856845b0c5a1c7c3208da5090f44b41bd909121ae121c10386490cfe08a238fcdb103ba3eda316c08f04be050c14293db049a066495b8cc90c5a19043d08fd68c8313e42278a2a8c5b3b143be8fea8b03097c0768e1b1c06042c6eb8d0b012a3fac227845703ba384470f86411bd905ae2c0816b1c0603c42c5816b0e0e1c7c08a416b8b02162c0b591f51bbd05ae2b780f10aba156c2c0862d01da0bec17e82210272024c8fa8dd717c21e2c8d891d10f5205ac3928dfb046608fc6f98de5031a07648df8ded1c1209c41994725866e382416081dd1bd918b62c0858b01e203b42b787250c5a43045f087588e4b03c42c5858101da1ea48d88be10e0e34d438f8dd68c5b15bc078858b0b0218b407687250eb33a5c09c81670132375c1228eac8e4b1efc06685810b16156c2ae80f101da15bc3838141021e1c9438f82fb05fa08846ef8167013237ec1198df3237e492c7044725828203b42b787251bbe059c04c8dfb046608fc6f9818d1bc91c96066810f0e0e1c7e2cc8e2b0fd118b6076872517c246c43d4862d0e4a0504076871f021238ec04c81668e3f47d4685462d8c5a042400182451cbd18b668582451b0116062c5858101e203b42b787130e0e0884316871f027245441d987a9004a007c8d88be10e4b38a40848d348e3f162c0768e9717c21e2c860876b0eca37f40848d4f17ba489c21183cb0ce343947b9462d81da18b231fccc728ad160607882fb044235c42c58c1322b634b42b7858102123bc42b78d2d182635c42c58581021247d47018c13021235c42c580ed0ade18b67598be123621ea48a88f288b0347d438686ff0c5a3e9406984a121120dcc8a9811501da0af494591111ad216046eb8e091be631046f645818b0218fc69a8e97003e0eca31fcbe123621ea48a88f311e3e310478c462da2b612847d2837301a61c3437f928b00724e7a2c0c14302823ae21d8c4231dfd0c4676b8e8d1e023bac78480ef253d06be88387ec82bf1e9c0be85948237116c188814f27c20b341f585ed079103c601182fb05fa1c4c38686ff0e0e226c2c0871701e214fc2ae811b0602447c0be859b02be21ec49383b10c59057e389870701e2157417e82fb0dfe1c3401185810e2e046c88f817d0b3614fc44d81af259a0ec4609815f0c5b4f84a438ff687631c4c38380f10aba0bf417d86ff0e1a008c2c087170236447c0be859b066609cc5d380db0d1612846968af923ea1afc12685cd10e106be389870701e2157417e82fb0dfe1c3401185810e2e046c88f817d0b360ccc1408273174e226c38883b11a5a304c83d91f5019a035c325824d14c624e40d685cd19ca24d208dc2fb004603c42ae81310ab21c1c37f870d0e260bf42c0889b0ade08840d7859b023612846968c13142e033406b80c30c5a48043e787d90fa21f6c43387ed175218fc49e93e109a217bc607463f86064e249b48d9917da3ae2316c9130c5a3b5c6678e968c5b18b46cc80f51d7118b619b8ca10dc20f8613882cc8237157409880db07c218b406d83b10606046c737815f01f64f846cc84b98156521a1f0cf311c7618b41818d16835f0bec01180f10aba04c438386ff0e1a1c4c17e858111361c440ad9133014e02b40d780db0c5a0ec415283030eb236640f18fe8835f15646968c13019a035c0618fa50942056c38686ff0e0e1afc2f786d9124a0a94416930f127903c638386ff0e1a1c4c17e82fb0046160444d8711035e16443d3859502b644cc0a784d31ae2036c31680f1076324c44978d17097103c61d8846f1a4e4da4181882d02be1fbc75c80cf27c2200c07885ff07d60f844a1462d959e38a46678e2c8b0318b42c08571125118b62b8897e8b030a942c0855b0ab215e44b884a11a5a304c06680d70572030c3ec88670d7e3e942f786d913461b5470986c913320f0c59089510c1626522f7c5e5195d16063d3859502fa053c89f85791ae225c22bcd20b097115c62ad8edb0e59057e4be812312de12e4493411b8d8e1b4c42e87d11a06046c6168ad71231046e36386d310ce1fc442e87dd0fa20a9418192010fbe349c966924705be2b2c38f811b02be151c2798261031a13dc8e6862d22f9158e19d87ed0fde1f4442f8b9a89733da46ee44119d3608be067889a835f1c4c38686ff0e0e1c443d38595029a44ca091d43b1139008e50c81af05f617bc0118123045e268c2f7898b125225c4374852b09b236a46dc422f824606bc17e82fb082208bc2f784a9184e033484d80c309a224fc4c58929113e0a942738c831c260c043648fa1133108be17d8713045e12e46d144118bde268a091c1230821) (q (ReplayFast.packedGroup 6 0x217443384f30fba210427b87f105be0644313924704b602648be45458e1a1bfc9c985a714d9058e0b58023008205743d089a082bb0a944b9897f0606349c9668ba90a8a1f7c0ae816310ba219c05c81210fba1fc48c882df1fe6491a393c7270ef91ece310917e8efb008c4bd47278efa1c9c39287a78c2225323d0c54325991df638980cd181625b23bbc6d510ca20fc3838b750eb34f4c2bf4755907e2b0a392c7250da91c9e3938713019a302c020894709ba010457b47278e26033460584d913a51c96883885c8c831c4c96c45718aba133a19dcd1901f23892114c0f71a1d010638987070ae20104383933d02d607fc4d082290a7e0cec9238303133e442483e887f0fa207948f1433b8fd6417c7f7899e845305ac0ff89a100821c1c99e899f0e0e1c4c2c884d308b6133c255859502b642b43d383030f661b1c1f2822915da0cec33580870bfe074c2fc433b86764884904463f92e213744a8424583aa366c138824c8237346c166404182d607fc02082fd0e261c1c08d82450c7e19042ad889f12e213844d1471fa41625c231fc04103fe05ac08d82450c7e048c38f853f0606442444187f126d203f444d471f85fa1c4c38386408c7f05ac0ff82fd02361c4c383863f0a7e19062ca815f029e229c72942458942304c06684cf0a7e091431fc7c3133d091672689a082371c3437f8707048a1c1c37f870d0e260bf408d855b134201049f0816b03fe226c06d896d0e261c1c067882d02b6040407b859b0972343a08dc5910b2a277c45384d30236057a316ca3f0caa286a2a7cba30621121e50d8659147110f60888115005a037a188ceab04bb097457c42e5a6d6404a12ec3731f4900e66078038848b304c69684a127c213441f38373099e4dac2f28c0f267a035a11fc67f0f3508f69c98e7883ff0bf449d40f19a5a304c7d2810706e60922020c2fd01e21ecc02087070e2616442cd84750ab24cf40ff825d127e24f401182fd1752217440b8931224624ba0ffc0f10f661c1c38980410b22166c2ac8177010e03c40b582e50e261c1c020859b02161ecc2c884750ab205dc17e82fb04ba07fc99e8311099610f411e8233174e3f9c2a7423d81e21ecc020871308ea1c1c2c885590b36056c0bb933d02d60bf417d802304ba07fc1728311099610f451a8711047a0a14122823f22f209d416686bb067a332432487ef0fe242bc42f84870dee2afc6938ac0890f4eac83f8deb0da908f638987070b36042c3d9813102ee121c393854f0bde08f416d8d7703ba3e1211ec23d1a7d17be77582db1f7d153e7f48d9903ba3e8a243c7070e261644265859b0216056c2ac870d0dfe0a0c18082bd06761afc3f687d1090e153c6c0858183c23e322a7c5ff054a35bc15b44878bde36cc7dc81dd1ffd10f601182fb02621c3437f82bf04fa4f6c0e78f232932032c1e48e79090d0c46078816b0e0e4cf438980410b3605dc2c8855905f6008c3d981310e1a1bfc80984d114c61af4255843d059a4f6c0e7827103a6006c24381bd0621121e0b6861b151910f607884d109561c3437f901314c605ac38987070082166c0ad84750f660bec17e830122f22e9c13e833b0fda1f4421e801b1e4e06b48f1443d807a0c4601b824c85cb03c43d987070e2601042c8859b08ea15640bb825d03fe044c18882e5086313449cc827d22ed0b961728013077a014a172c2fb05fa09243d7804b00564dac0e982cb22f20b92188c177010d09760bb8d2d18263e940838373010e092657c863e83ff0bf417d810703fe45e41998ba704fa0b2415791c922c609320ffc1070e1a1bfc9ca82cb14c64f6c8e49163216609320b5c2fb1249025601e85d11835010617d802301e21ecc09880411de2025417d802301e21ecc0988245008208fc11081ff02d632cc3e4917883ff3a346ed8edd004e03b42b78ed702760eca0b5c04101e20bec01187b3026202541198ee71dee09941228ddb016203b417e89df020e042c7828e2d1d1a134c85688e31a7e430c243808b236205ac780409585f6008c07887b3026201047468eeb01da15bc1108ef104ba07fc1888d3f012a09240a380e90eaa1e42124c2491de10c46076810b02123b5c7168099016e385212ec25f04ba3bdc1608ee283ff0bec01180f10f6604c40208e8d0e261c1c11081ff1a7e042c08485951dae4db471688071dee376c21885c9062107fe17d802301e21ecc09880411dd602540ff82499dee0b0411ec1dd1dc507fe17d802301e21ecc09880411d1a03b417e8301028e4db4074817713be46c478284d3114e42b422d82cd090e4f6c7808ee7089e52320b5c44f238d0106124804101e21c1c389816b1ac61e9c076856f00460bf411084d3215a121c11e8233048a08fc14f825903fe44ac21e41ff83fe40d221ec11911c616043d0818d087a2f847668dd71a6a022c320443d8f161e4c8e88839237e18b481e4249808203c4383871302d6358c3d380ed0ade008c17e84d3215a121c21e823d9ffa3fc41248eac808303c4383871302d6358c2ca87a7023203b42b7802305f60bf411e84d3215a1c7c22d848720a23b14745814517c23f3c3c887930f6a20e4392833304fa0a047d580410efa41542c9866d0a9d1c9622d8ed48e3f03b4269845b1d16160438f8ecd028a113c316883521721c9238fc0ed09a6116c74585810282) (ReplayFast.packedGroup 6 0x3d0c2238c39005e514c0cc8799009e3c9403e80891ab608dc05a82af0182031474c8ed9031605048f48f468fd71fac2134833805e0712401ce711d0e3a0c73a8e6104be1dfa213c02f084d1fae1f48aa0807340542d380388fbf163404286408fa7166c0a88590847f16a411f8dce8f9f00d40e247c382ee02ca3dfc6e30dd229220fec19304c607f23dec6630b6e082c32443498692447a3dac2fb041a30323d0c6190db90bde09782f68efb48445974777a0da45241624239847225723aec01b03aa12c4590475988ca2a1477f84b103151d5623293cc8c8b366c57c8645243e107c09584b101951c9e1f794950bda0064649807d03a90ba60a982e91aa91c9603d8083092d1c8e3628c8c8c9f3b3c2bd8eca85cb0b94856455589ba13644dc45218a5e250a28fc031075900ae08c8f8b023200ac053814f0636060a015cb15176a029c0a7855503060d2c1a19293010e105c327851f0a421c3c235864b0c8e1aec2da80cb00560b22327c4170d7212c425791770056193c387864c80570684836801b0cc600ac9154555814e053c04384170aa91b4e3ab889a8c9f105c28e851f190a1ae432745558a62155428e46a98e5e49443984653807a109a320c0b1092d182e6fc8b528aff0d049748a3c8af3083496e45638a26456c6a184c88a8f196c253c65913910c462328efe85c3155c8b241ff841616dc0d54163a2fe03561c9862080470354011899e8083023c8b640238e0e4cf40ff87070e26008c0b1854700820bf40c080db113605844b684db26ad058e36c933d0942302c2688d710d160f9c9b5415d82aa04c2011c02312f601044c3870701aa0574887899e82bb03544cf870705fa0bec49d933d02ba25b4383933d0e261c3437f84a11816134436c868b007617949b3415d82c60574883883a82bb058c0ae88171bc6226a0b1c4db09ae222a0aec52502ba150c170816311350b862bc892882bb3ec444d40d580820bf40ae80d505c20c444998e17094d15167d285451ae10c460ae80d524021f6443382e100820c44253861112ca137436a431182ba035490087d910ce0b8415280410e261c3418886110e3a427436a898b0d9213a44c1886b11250c46250815d01aa48043ec88670fa20b841e580230e261c1c2718db70daa442c2ff860b0622158c4c68999272613dc0b188968ac717fc932870d0dfe1c441c790150b4e06f49b343118a4a25ea170c0d5054a1ba40ae804100460bf4389870d0dfe1c1c2a3831124021f5c41f856305c20e5c60583910afe149429689548aff0e4425090f90afe189c273816127a2133a313c88d0cb222522bfc391070e0e64069816b20fd0b8625092010fa21fb44a2852505c24404313888a85c348043eb883f06020c0c4a887310a7e0b84707857f0d9224ac435894a85c3139c60582e11115158e0ae854700460104958928712d90c462a3815d0082008c17e92cb0ac64a1c5278a6102ba035490087d910ce010401182fd25960a9437490f90dfe0e641c889350cb2194c9408a5914ae16bc18846279f4a35c427b8373233e4daa21ec111087a005425680c30c6a4dc22b1c04100460bf4965854702ba158c1cb8a4e8ac74a1c49745478082261a06ac2fb008228dc17d80d5004605740208be30a8e1364512454785f63a6c48c454586e64daa06ac2fd05f6035450344f798163e941b9928a81ab128401182fb00820574389870d0dfe1c1c06a84e709c6302c443891507220e5c1c38917123e4a2c93f919f1241035648d84a117c647cc27b8b4f110e302c06980d50a8a21743e882b90546454c6b88fa506220de49b58ba302d60e4483f45458da62ea4364892910d6248227bc563060213dc70982b90d8e1f5c3aa892889ef1a6c3698865107e15fc614853f0e6224a2279c65914350b8606a84a11f4a0c441b986bb05c24a2a16fc67b0f3505ae57c801b0b6e3aaa0aec0cd0e26302c17e815d14c20bf4011815d12621274020945909e64b2c0b582a50dd21c4416f81ad09ee17fc39244f7a02a175449b859d0d921aa216fc2fd00460574498804128b20b7c0b544f382ba05ac02082fd09e6516449a860d036e2942279c64105fa057453042338c2a40520d7cb090caa2af20aec713019a302c4b6804102ba261a0b1c83b0fda05843ac910082bb0bec011815d0e0e06bc180913f026213640b586cd0082058c11943399eda3f840eb8f9884670c0417e818105ae4d74778823305b63f120b1c72702ba14ac26c80cf035e0ce438383010e5e44fc39880cd02c617fc304856905fa13cc08789df2656265a279c04d010e1a1c4cb433985f6008c3838301227e04c439885690e5e05ac066889106721ddc0ad8337021e0134a5c808704f617ba0d7c023035e25ea19cc0230bfe183430489750a8a25da0d7c4d902d606bc16fd1e30fae206c89141af89b2058c0f281af0671058e26c872482bb0334020871302ba302c0b18191931613644b84163819a1c4c605816b00460c0c0b184d90eba06442a1896283230c0c7f7907d11061fc40f2924682c71b1c0b5830300460104066871318164ac439382a50e22259425a91e71302058c90485ff0c1215144c141638dd2217442d87dd1082215482f82df0e4607bc31587d3130905760b582a50dd20104011822102ba058c4c583030d8e349c9668ba91596151c6dd87df0272))) (q (ReplayFast.packedGroup 6 0x1b1c45189b5221a26da06cc0c101b114864a0852114f90c5618a9322903b149c24e881d2401294e29c859a92871d0471b49399272250a528c67d0cfe021a524c253216e1f3a03bc2ab02aa01dc1664a3586320be474a9141282a31aa50ac2cf19d5284e244872e942301f48504a0b8e0e1cba503c67b0e69281603f808302f9274e6cd864c939315a404349b998fe26e478880f91d2126e663f8d408ac31584398479f882a1e7a3a9c753049d268e85b91fa932b155c9498e9511ce1584097498b82f6166a159d1ad025e0acc87545578aae37524bfc0a300d525de17d897692fb14e477044758f92156c39c847508be382a4bbc20d25dd2506297894092df311434c8a6492bf159474a494b8996509a4a2c21f17a209e4397493f8b5e4e8a49cc52712891e7e33082de87030e043f1879e926f1b2490a4927841a4b141f6464b8c960bac8e7464b8cc210541e0864b0b5e1d1205fcbb30d7202fa28ec6e3124e2ac205fc535082a0f0405f851c926718842ea4927908a249a498c7710d7d24ae2ab8caa925314d45cf49278dce2a4a396c67b0e5924862d7867b2346192248ec0ad23bd246e0e885f89233402c7cc85e1204d24560eb8b68922735ac6ae81d71afd23a6331864891c70aac46dc3130599233e6908f131aa2076478d48cb8c324f8245fc5531d1d22f637393bc915f167c3fc406f80de011a44ccbfb244d16fe32c859f0b7d225e8bb84d08b2314dc2c8488d83c635b2445c21521a10bb635f82ed284d221e17c8dbc9107191c326827b284d1ade13c86b690ff16b40cc85d490f710a45ee47b1849a008c3d8921e90d700b402948558c663f7209ad265026a2aba428cb33246a2bda2f9c727007200c41f483730be6014c02a807f0212201c1e4483d89921bf4a4c48078fd6302c800870f202a0ea2401c02304ad1fae1d583a70cca40522f9c03107d2014c1b983e9006250f403f8af907920b1c0e885f30fd500e6017819928a600e4029807d00fe356c40185f306e62be43d185f1225e515a401c199005e514c35a47eba25e17c23f1c51108c60e023e6c9ff051629ea3b9c2fb05dd1d76211841a8d6b134480986b50d7a17c23acc28b13f91d56222842908f21dcc02f474b9c3239fc4038f408be3300c97044b18dde1afc213c4b1084d12be31a84ab2475109e257801a87730e5c0e24039807200bc027807d0772356a146c13b01ee039201cc3f5007200bca298199084e07549b79335010a05b46c2828c884f00bc1dcc19907ea0fa41dc84271cf217c4a29911714c5193e4cd865512b919160a781828773066455081c4807300bc0cc81c50772066401c802f28a639e454285f117fe298a1dcc02f28a606643f581d526de02146c281c5051b1734536423786ea0e4c96e841a832f4e6426840e7859e0442064c44b08fd00e601c83e922560f2c0179453033203247419057208a33c407985bd038a1e4c1c483930ffe28f48278a1f10d219143ac8aa125ba46940ea40c987d20f2c0cc802f019244e46cd81d526de2a1403e8085009e03b40e2838907264b7473c841b016a039c8258fed1f9640c4225809d028e459a073c0e7088e1e4c8d887ff147a3f4c7fa9037013a52a2064c3cb0bae08dc06487930ffe0a32064c7eb0be2065c01c802f28a606643f183b919ce03b40e285bd17b2032471743b99c7a3d1405b80f301cd08de3f585f103a6175c0cb803907d20f2c01794530332338479c90471cea029c3e680f3038a0e242e983930772032477e864f02822f843c987ff2082111411b464f88ca1064434875c846f02dc82380f30c9a410411b904908d6346c0a88a3b10a20244706423781e608da064c3891cf203249b343b987260e240798ce10eaa21a473c936720820b1c0648445190a3bf47689049046f13e42b9918e832f00e41f483cb02760ee411b8d9b0bae065c071879323621ffc3d4864f189a411a327c5d70519065e7438e75088e065ca24423782b600e432782370f321d2c0884237a2e60f2c89583e90772193c6ad87eb0bae026c09d815b007200bc21383890ba60e4c41e804f01da04441608803016e038c3c987ff10a208dc23286ef083121461468fcb206241042229166907b088404f804d04a61c1c17e86d905ae38144038e6a8c9f44ac1f483b9013604ec01c802f00fa021412c827f04fa09c40278d8510aa200c07682370c9e02dc82990471fb240fc22691668c9f026c09d857b0efe40c48258337089645d483a43b9a2560f2c1f4904500723a0c07187930ffe28f48278cf1005e08de0cc8a1f055e0dd4a2981c50b9a0e4c32287590d7e4b7425892e4807344ac41e864f046e005c062803907722144084901e90a333c406282af033200bc027807d10d6356a01cc02f28a6066407680f7009e33dc03e8a0510a2356c3338038877308dc06080b5107a193c09d83e90796066401780e523621ea41dc90471dfa15ec8a88e0d013e2e4c1c981c4877302d409d80e50f261ffc04d8199088e0ee484c485590aa3fb211bc02f033208da327c64f1d5e150475a4877818a21ae59081c48c9f193c75e82c11d69193e41e833704be04f404c83e9225600bca29819917fe3b2c76084471d6a193c5028d5b057e169c60782988c9f00bc03e804f01da193c8af48559ff61dfc7ff483d962a20f40848f2a907b0fa458a8f392256) (q (ReplayFast.packedGroup 6 0x1e9c0df86eb0c1a1b0c2ff85a70786298c79f81d11cf127665a2865515b126f6256911a91ef467c2d8c38f156d11ce2b284728a87199c752435386a649e452e449991ee195c45544378dc61b945a34433961a4d0c57b41bf886606fc29b860d0d8617fc1cb84a11a5a16c41ce85a7071e4e049b386ed25ca00fc21b8543058229f221bc5ff09ee35c468d891a837f235430681bf086e199c308860d09322a2c4608ab1137a13840679268886f18342ff85a7037e184424c8a8b11822ac427080cf0d8e27620dfc6110866183452c8a8b14322a4c24e81bf0e061c3c32f866515562a0c83b853f2866382a0dfca590b4e1b0c2ff9015007a06fc9c9843693b34afc2ea4299859a298c14c459586c21654643859a8ce70ab443441bf8bfe169c01e86c322624d8493181bf074e21fc48d8acb1e7e0b34901828118f20d9433984cb24bd272e80a870f0e0645fc2cd859507ca3f024e0c60916952696304898b9656136458148df8b9a17c2219c43311ab18244cb48d395f20b22463c07d229922e60ea8271049d21de36489f48c8301f404284948b6318443048aa68867183421984998bfe0f0c79f81d11cf230e47e09204886710cc30685ff0b4e4e740de86c3093212841c7839d26ce4e04376841f183600fa24cc4330c1a17fc2d3939d037a199c9c986c30d9a12649d288c30b622e141c692e0893310cc30685ff0b4e4e740de93930d8610de35a83c5078e006c57c8a97187221dc16092390bf110ce30685a70d8617fc21b8a2d226210cc25085d3007a501c9b3887f131510ce21b860d0bfe10cc79f81d1267110ce320843715461b344618b85145a18342d386c30bfe126432f8b3726c23124219829913960b24451c2cd0f470cfc63a4499878e10dc30685a70d8617fc24c87a326c217e491c82cc8933190421b8aa30d9a230c5c29131145a18342d386c3007a4d849b3829922ed10de30685a70bfe175437d8437071e3aac1568ab6886f190430685ff274a169c2ea866522fe10dc36688c309322a8479f8fc1250621345f281d31ebe0a740358f591146270224cc60d0b4e17fc2ea86651172190436688c3078a0f1c1d38037093218342d386c30bfe175437d865122fe47344638b212366126c5668c45161d231e15582bf251a290c2fc8a650d1e1a6413a89d89173184453f4499878e18342d385ff0baa1bec33286410d864ee436688c3274a19448bf88df247217e4161854d164246cc24d8acd188a1b3446188d51172238446988c708ee126246fc60d0bfe169c2ea8665078a0e9c01b917f24f21bec32086c30d9a230c5898a630e221c3c967821d27320b2c0e983c7099e338c2b6807b02a2055414e93e91349190630686410ba6237a55bc5a70746129246fc60d0c8217fc46f865f078e3f0426948df8bfe1834320865f11be0ddc1b98fc109a9237e30686410bfe1bec2d386c314c6237c3f58af92381237e30685ff0c82197c01888df0d1e074c13a8d5291bf18342ff803b006200dc1d185a70d86190437d86650cbe1c4432886cd0bf2074c7af8c41164246cc24d8ab5159a043c089815b1a7a0b3c16082ef0dee1fc44ec8a4b156e237a4ecd1cd1eb231144ec4c41857e044a320c60d0bfe405401e8641037e2b2e2d3887f123611a479f46418c1a17fc80a85a70d861904898803d15f20e9c9c08a97185a35c2320c60d0bfe4054516860d0d8617fc2d39015007a0e3457c8a97073a006c48d866b06021b34320894d10a3138c42846419596268221bc60d0d9a17fc63f8c41225610dc1c9823d07ca12545508c3917c910de2ff85a7273a06f49c98c7f0d861c942478641092e10ec21b839d071a02bc57c801b189a230c5c285f0989b01f462687431e9e0ccc54b4c4d80fa329416789db181e0432620c5ff0c1a31fc6208393189a197c24a8be5265931f624a80af1a96496463e4c7f88b6117c5504c7d9a9643dc24a4c4d988217fc80a83e507364fbc79f4c418bfe123c33290150b4e00f421781bf166e246c5f28df49837306c2674c398d861bb46e54c2d82ae15b2207cd9b081d306e0ab921890ef0b2401c8113080621da606c9c709b2270a5ffd28904a52fee57c8eaa97eb12845674ba78d762e9a5f6c6bb17652ed66c68e6701f63ca25d6c38d17592ece9b085d4975316ac17240cb95f2006c2f884ad00f2032a5d3d37110fe0b225cfc07f0106060a4e5c5a70d86298c14c89ca952f0b1c3d182cc8b630e9c60b93ed152e16c22b0c3310ac1212632a83ff109123968768a6291af239426c88d696fb0aac5be4b9b8a621c525bed00505992dd69cc84ec96d345742318af0969f044408a802d24a92bd60bc940a95e3128c2998bf495db01ec03f856c95af0aac189934918d52b3e36286bf0dfa1322561c6c50dde128c35f4abfa09a0722252c6c5094a4d9a54cc5190e161afa4b1c02304a91f3e12787cf04a522f645e8962952f17d426845438d8a13249ef8ea308064d9a24cc6c70a4a150c24c4a899a5a0ea2306c60d1321262e901891a890b12144c58086950f3a54235914086cb05dc1b2416b8dda05aa53ed2030bf129762a9928294b317fc31a83c30d72134c2fd855d0ab2074c0438485009a4caa2a8c3130aa1295e13982751b69295615782c8942b07442fd46878d0e1a1404349b7863e28524dac3c31f49250625591529147) (ReplayFast.packedGroup 6 0x24c637689309bbf082c3014ddb9bb6472a2f2c5e52025376e49b860694d31bac5344dd7962a0fe26d8c0810662284a241c4831b6228ec5294c1b837e306a6e5c67b25b936f6197828287070e0c671812d0106106a586c6410b192b7e8e981fc905f00c441793fe94d316bc5868a0694b73d346b381d71af5273e0c08f991e52409c80585e127f91d663ac8a788433437c10c905c87ff296c53b83ff14d1163e85b858e924324844e78a0680d31a0c3408086806b00d40344abd957a19744ea4ad38cba286a4b2cad315bd25163758d6912890c8639d8321276d139ea3284e712c92b6656c8659167136e673c86209b6f3a7c07c8d609b6b0fd44464ac79386197432b9123158d1b7e36f8ce88cb7196c5934db1890642ba582c4a924d51716043896b066205622cfc86f10a6206c42385c50d46167c25f8b049a1f1934323868319d1308652c83750385235668788d50c992fc65dd8bf10b35290637486e514812b6e6308ad586f216e2562d06f22921cba4adc01300221a0c3408217083219320a9c13102a6055439848c19842133a23bc47711811b3e54a86cf117b256c80c885f117923d656e91ca8e671064a1287328b0747b454a86c915b623d45398aa90b062cb2556d46315a91dc63b88aad00352ae649b91ef156d262655c85270a5e2b1234bc69724d9240e2358dce920324042938902927b24f40b0898895ab2b5432e89f08433020410c92709b5316a40d58d26881b103420a8dce9b4f15646a1465b8cb6279a3e9c3f10b3505f63e9817d0b353696587920d16112d066c48b40955b2ab41b84da380fa01fc3484d9980722a0a577c6e30dce2bba6c4c65915c12d765ae824e97371bbc5cd4d7fa07236641e8902e960317ac32447338d021cca553c681268928ce37386e9146522463718aa6911f13645804413911e149c448437188260dc22a3c54713da2b4632e8ad0805b00b484f4d77986a21326b7c559087d35763118d5c9ad7104c0e1485590aa39924fec22713f9358e57385fc9abf04ec5af4d5d826a2e2a678ccf1075534f6058845d092513a626e84e91a7935562d4865f22b1250643989410035352e1d78f1717e5350e77f8dce9a831bb42d78eaa9a7f4de486d4d3da3de238269dc017075534860888f1c956306ac8d085fc95573364690447788ee23aa466cab1155511de23b88cc9a6b14dc7524d2d9f3203e47504d27943e070a690d00b2106363268cc0eb0c91345e05693a09a1f1dc43244d0b9e8a36cc07a8ece911b22347d68d5f03ba3d8a446cf8d111a3d42681c03b075533f6046915e991b3d2c6f482271f01215642a81dd191921567dd88551fc933de28686be99e30dcc4264ce580fa02040bf4ce184624ca2667c021003e000a0e4c1c906bd07ce05881f295072a0c6674cd999b2362c1e68d8699b30f5484047238cca1c8a667cd8f203e0f448064ab1a43a2ac2664c47715c125ce13a868c8bbb403c7cf85dd205124e69b782c890a348d44288a8a89d3223c274893892a72e8c5fd452d8a5a14a44b948bd917a254a47fc8ff0a52240a4abc52912ad331e36486c7154132ce13e827f0e5d32ae2988bbe99431a8c25f48bd8caa22f235bcbd10d6e1cba649c6cd0c4132366c48d910c6635ca643c097008d320e3f4837f04ad31fe17d82b10412434417a82d098eb2d1c4604c4d8daa219c3f888630f6e0a2c92481b303da03ec96d4c498b4e3aaa5d4c255248a095a4e4c1dd1e4125ae2b589c892ab25ac4aa4a57927605844c349298b4e2ea2193c27114ad01de193807681931bbc494409d813a0322622c08b21291a7634a869c86171124185430987960c224dfc09b137d05a604d81688b4b024c2d24c418c2a4cb2617c6151cb52bd63a08af4923716cc48d492785f6249a0b8c55d02e1158639c85608d6f0b9c35b462f8dfe1bec12b862f04a9306617594148c07180c3244bb18de2481a195c081065520c60a288308d3b1bcc34e4b698022336259bc0992921073609f81cc861704fc185430987ba0c2231bc5290c6d2bc63318bb0939f4554a0e49bf888e30ba0b4c13f02d126063748dfe926b197c59b45558aaa26fa44ac935112a05844c045559832155427189ce81c32bc420d808301c22da260dcb4523952ffe35f8379098a4ed2470c4dd09d22382428c6cd10a12d1e26e84e911b92676372899c865b0cb41788730968b1ba4372892295cb32242b493ac953b2a7426c8ae496631c0c383824e80d309040344b1b8ab62c6c1a3843e961b46b435f4b078e82488a4b5c52512ad256e4b5852f12b529f653e896c960705e408b4acba65a396c13f916a8a5725b42958986824f0bec00b800f264640ec1028127010d25664ac8966956f2c1c27088f4954f1b9458584d916612a8658384d91659235ea3088d6925f25c42978960925b24bc297892c92b314bc4ac496589c2259218ac2f906292a5e5ff824e9503028412949bb95e2309a4d9ca81136619544dd4a818cae197454045579a762572159c2f90e820c6487985571baa1cbc0aa82b2952713a427188ea950741846c583d72011299636186651ec925be532896e94ff2c6c2ad8ee5275929f6297895c94cb1a7c25d4a5d8a62338a52cd2dd0386235634084189173366c45c46098c122c0a3d3c58706c505ee9df817b05fa0d8a306cb1b0f920cbc34641bf91aa)))) (q (q (ReplayFast.packedGroup 6 0x10641ac853d0b8b0d34163441986860af48bf83f51bf10d663618c5886870af41cd83890cbe04cc2d486ed0d860d0c1ab93810a790d0e099865f0dda1b0c20c853d06860d641a887148687106403682bd22fe0fd41f880b306861c1c17c8de322822a1c0a986830b890d0e09984190a7a197c15e823322fe16a437686c30d9a0d0c38a80150e76103c7014419857a1b0c9784343a2fe0af41fa865f046616a43668e79068610641b1873b111a41b42c4c1cf1a31106615e917f058236d21a1c39b07122be432f82330b52270c54742bda2fe0d0c32f82fd19060af40998671091e044c20c4587976a226a23bc48f1d2611dc3a58ec88a1717ac5f94343857a439458981330b5245fc32f86ed0d861b34338806d02e6123c1a185890a16161c1a6937d25ba19362f582ca8b1343942d486ed0d8619fc15592930d7e419409745878d86197c8bf85a90a16159c9d2858719ca085c96e85eb26e5161e9f4835d016643a452892dc8acf1b0c32f917f0b52142c2b3817506fa044a2b3c35d022e43a40188d268a171bb415583132526466435f85eb0a2e191a1a1d17f02e619c415e8b13026616a432f81bf0e0a1c4c706853d0686345c1bf937d06c24b74a0283010cd6213c08b8e93113d0d0e32f85a90e0a45fc7068b130ff643a432692dd23ca142c5f384cc857b0d0c17e865f0dda1b0c15e835704ae00dc1d3850786ee36fa15ec3430266197c37681bf0d861c1429e86d5057a0a5c2c384cf09a2141c2b38d548b0f217440b928f093612ec4b642bd85fa0af21a1c65f0d861bb41a187a306ae45fc0b982cf274a1b3409985a9037e4a3c2c3867f0b521b0c44682bf2365161e37682ab25261afc534849b0daa217440b8c74868704cc2d4865f0dda1b0c29e82e10dda12a444191e5099d0b861558cf7252505ce36687b282b30aac8d9413395f604cc32f86ed0d861d042d4917f16360b8417e8ea502b215345cd837f052e377c30183430c2a2b2c3388b03118a1f4c0b985890b0e0d2c5288e6319b24a8c54547d38e820d8418e8c1f19950d0e36186cd14da1882170cb1b0d9a197c36187410b5245fc1708ceb0686185470443438cbe1b0c3a086ed0e2a1b34310839b07121f4c57c8343058d33ae361865f0b522c6c366813305c245fc0df87130a6219fc1198ceb0a62148c3898d432632250c70a4b1b8cbe1bb436185a922fe2c6c1cd838915f2384470787131c2e377c2f84e178d861bb432f917f1636383c8a18e169c1f1d0470787149c2f197c58d82330d9a04cc2d486c322fe38446a180851a32366c37682cf07360e2457c81bf0a46298c5478e15910a2f7a709c65d13fd221690491ef10ba2af456987d109c24d7c4424e118e822e6c2988e0f86a21f4a58dc2cf062a04ce0998afb8dda256e2d484c187460e3c5fd430f8da61302170c7411c1a32ea099c2e102b216a417e865f0d862e6c6ef874122fe1b34099854d061e0dfc1198f6d1b1a22e40ec8f98861f197c3a086ed0d86153414b82fd02b23a948bf86710c42320c4ad834b061e043444d495b8e820d840bc81730b0e294473390030e3d153617e825722060d9a0acc741063e4504543856102f601a2099c65f0dda1b0c17085a905fa2e6c6ef8a6d059e197c37686c305c20bf45cd8ea50a462bc44ad834506aa0a5c14290e5026645fc3668621159616a437681bf0daa217443188170f6e05640e582bf03d62c8424d84bb1516011446e41598bfa29442a68afb0a7e05624adc2fd0e820af612b9103006e0d8c15e835a8b2f1d0465d92930aa205cc75442e18e82383c38982f90b2e0c7c8a08a870ac20b844ad86830909165e70787131636197c37686c30e8245fc2cb83f50fa6091c6fc45979c1e0be46f187130e82165a707cb1b0cbe1bb436187410b522e6c38a8e0d1bc633ae18f8cea9c1b0c4c2a88e0b9a2e1fea58dc74122fe1b3458d871305f20d443e98e098cfe165e87281f59f16165c0fa4b1b8cbe1b0c8bf86cd1736382433f83f11636378e32f86cd22fe19fc11985a91a86021468c906d1c0519fe2d4865f0c422c4c6f1867d0cfe3bfc10b864c9c13197c36187410dda1c545cd85a922fe1b341558313252628d470482331386380a704c5a922fe197c376862121ca2c841668ea90bd6020c7a98646939718544e54a319462448c5124e038c42350c1fa9319111937fe34f91ca9bfb15946ea492b87ea04522afc55f0cf60b7c4958efe847308e48e54dfb8152095a6fccf6d1b1a078c7f04df58cce095a4b8c73b06320d8c86594191475153644f8faf12e1106680d854d08ed070e10587bd038619f420c4df38fd20dfc1264ddb84d6455a578caf1006e27825dfd3b3014e0442577c523177e4a3a28ecaef09ba14726e3c695233931d625d8abd23da2c3a4adc65f0b522c4c8728de30d06256c10b8d26968f366c0e78752959717a48488bf2862f14fc28383170cd62fca563c20916b92ad65ae8b9300fa087a463d1bd118e087a18acc75168e1384545420f841e0c52547d17f1b8e36e24eec61515964caa4e2cab51bb5270e6cd933291c32b7460d46cfa7d64b7232ac6cf158e270c89189c50caa2772462c8e1151e13844624ded936613744e14b9b8e822e6a6f5d315068a0bba6f2c4dd22452f7e4b884e1113d245e5ef89169bc74b745f98217010a3bfa569cad31355) (q (ReplayFast.packedGroup 6 0x2b141a84247805a0c7c39d82470527199c17e82e104ad091e3668133021a00b418f914102b207d412382cf1f4a0d0c2fa82ca83eb230c167816fa2260b2c9cc92b709a105668a1802d82de043409986cd005a0a5c8a693b302b2106411c834282b305bc01682970d9a199c8a682fd02661b0c0fa8d350de205620fac10d02de00b414b93b3062a0b3c3fd8671160507ce1d1854e81c326ec613837501c100b609981f3005a05bc963835712524b0a0f9c02d02de14dc3a081f3263216442cd90b306960d54165402d821a04cc0df86cd1bda00b415e88c2805b0434428802d02df07d409986cd02de199c17e82570526440c2d383a3071e45348fa8af9067d05be0fa813302de091e12381fb068712841c7911a848f1bc415582f9253a3124260416f826607d40b7824706860d5e7d2874b24f226ea1a6c9c709c626ca1a1c2cf2539091e167834283eb091c08686cd03ea0c52178c7410cce0bf412b831305c3440c1b141f58cce0bf412b859903ea1062123c6cd0266043456b8247251e48dc4618555141e0b3c15289291aea0c041ae85d902ea17541be8418848f04cc0868ded037e091c15ec353118a47bc2748520848f1d0416781f502f21c4c5a7859a82b3199c14b93b3052a095411c8621272100b6167802c821b0564099854d069a199c17e8297052a45349d9825504722c4c086821f22823a54a5c82ab05e108e633382fd04aa169c36183a3071e08e457c91bd243e2b0c972904d1ad2130c15e410d869a199c17e854d0b4e056414b914d04aa4ecc14a8221026606fc36186711626439410f862f0b2e0434170824706ae11da170c2e10a79043694982cf10f2043409782e1048d165e53e82fd1736165c56682cf0bfb472c0d792ad11350d362a685a702b204cc56b821b0caa0d3437585b10bf9213e2d386c31f4a128427b83c50dfa0e8c9b3434d869a15342d3815902662b5c10d865527aa2e142d847fb9c9234f457a434d82662b5c5218add037e1932016c179069a00b408a454d8a8a056409986cd0bfa199c17e82950a9a188412a8f0b273a4e4435d88da844f036c7ec8f7f1c3a3a1c11394548f97290c47a4777a28209d424445fd82662b742fe81bf168a193653e91ca8bfb05640998c6b16264c521bbcb13074e0ddc1b9927b243e2f442fe41fba74a07261d1838f0b4e2be456192e520c619320acc1590b4e04cc36181c90cce0bf41278257229a00dc88191f503f60e3c57c8f33067f2b0ca068aed1ae108e63788209094907ee58983a7118e0ddc93d41c982b2169c0e4873b02662b5c56286550dd616c40fd41c9837e04cc56b8a4303922b7411c41c982b20cfc3a081fb02662b5c0368343274a1ddc37f81c88eef169c326c21d06a319542d8434382f22d3c57a433f8266056456b81fb067e08742d386550df616c219fc2cf0a6e169c1c783a3274a193419f8351068519363a086c30e2a2e6c972906286871d041b186ff17f507ee0ac81fb06860c7c8a085d90c9a40520fdc13302b22b5c19a82cf06861cec18f9141158a1ddc3888363198207ea3bbd0150bd64e94446434382662b5c56e8343251e306a32ac2ad1ef113564a0801b0d7a0f1426a421da2923d7c10e81a705990d0e3a0813315ae290c56e81bf21ca19541a1892f18350e0e90f939d27264de41db42938cce0bf41278383052505662a281588e97128490c44c1855613022e2c4a118161a2c88d454d8c4200dc9cb453186264de20acc1330d9a14c40ac866705fa093c149c6212726231a0acc6cd02660564298928f052618842a6813315ba06fc38187110bb20d9c18f91491982290c14891ed10ee2a522a6cba70ba90a4e0df86cd059e036c31086d31d0d07ee06d81bf1eb251540018e451cb2397c0c6825b011e0a4c3e591d11f9a07ea298cad7070731ac104866705f20c4c15588b90599086629888be82b32c4c3a0813302b2199c17e824f0a9a231c15585c483eb0b3c4a1415980da43945898741026606fc36183830df61c3c38885cb0b9e05640fa821d052223fc8a18acd11e907d615582190d7d05660ac81f48cab14c40fa43838266450c344806d21ca06fc36186cd0c424e5c2ea8c1700261aec1c192e5159a19542cb877706860a4480b89fa8cab04cc36190e50d9a18842ea8c17272e004c1c18acd0d7601b458981bf0b8a08741a1829113fd171617c84c19386238a1c1cb9b0a620be41c1435982f20b3c1ae434d82f204421a1c6c71d12217440b865482671bb42d484c102650af61a68357058904ce15e813322fe197c37686c30d9a0d641bf841907360e2457c83430a7a0d5c2e2434386b21b3409982bd22fe0dfc20c865f04660d0a20cc8c30ce20b3c0894359826616a48bf865f0d860d6429e841905fa095c867914d00fe2bb46a18acb09a510661ac86cd02660af48bf865f083208cc1cd83890d8616a457c874b0cbe1fec18f8a5920da0b323fdcd43010a346483682c90fa70b3c219474b8dda31ac2b3c2150be1106646190e50cfe05bc097929286b30af409985a90cbe1b341ac82fd04ae16648818037083234e446144198d864b4a1acc6cd02660af48bf83430c2a230c58990e50ce20b3c2b343438b521b0c36692d70c410af61a182fd057a0e6c1c48af90cbe16a437686c316ba082c2f84343857a0e6c1c48af90cbe04cc37686c30686) (ReplayFast.packedGroup 6 0xc0c0f786ce80d301a401686cd026608e413d86eb0046211429e8efb05c20bc4011866707120e6c5ae8af9243e0b34197872927220f9c269427b84f604cc366802d00d208e4448928f198e06fc32792148473008c333917f0b5230e4159413380d21b3415e82390d9a01a415e8353037e193c09942e18cce24a449942c5837e2bc43698fcd146109ee03480230cce06fc36182c505c22bbc327827a85e30ca45be42e18c9e091a162c0690046199c01686cd22fe16a461c82bd05670b1442282b2858b30e42d4917f0dda008c36187431df614f48d982ad1b710af661c85a922fe008c3338a190567377c6dc429592c234bc4a8417386a605ca036c6d5117a05ca034c06d00d206fc4228239251e2b7413d8a9d251e4854364898a84f721140b942398e7218342ad8cdb09a505ce8e586e70dca25e2036c069037e05cc56e806c82e701a40df8add06a604ce566829501671b4445e921480db4a3c0368cc711224852036cadd0eea08e454a4069805a1b3432f917f0b5201b4099827b03020acc0b982bd07ce0e6c1c483f105360b5c57c80b3058e0cc403492dd1b36139c4e742b38d9a00b4099827b0b52197c0df82b3057a0a6c16b84e71bf10ace366928f11861b5442e881718ea1a7c2c1830f157909ee2d4917f0cbe1bb436186cd04f61ecc1f3839b07122be435f84d3052f1d143f1864684f709ec0b9839b07122be42d4865f0d8630e48d982cd1b36235213dc1330b5245fc32f86ed005a1b0c64982bd07ce0e6c1c48af9187217c426982cd27023dcc0878aed02a2073c5cf8086826716a432f802d0d9a05cc15e829b02660b5c13d8e411842366c559427b826605cc1cd838915f245fc1f885a90cbe00b436191b31a86086e5028d6e826705cc1cd838915f200b414d917f07e2197c2d482bd00da1bb436187c302660bfc10d827b066232ac39c80690d7e0e04323427b8b52197c13d8d430523021488a427b87360e2457c85a90d8612c4148935104fa09e498e421b80da197c2d48173057a45fc1f8802d05361f0c10d817307360e2457c917f07ce16a432f86c304f50a462d4865f002a3dcc15e810e84f746cc6d384d28267197c2d4817307360e2457c86ed0d8604cc19483250ace346210dc5610e7201a4397413382e645fc1cd83f107122be42d486ed0d8630e40b891b30be2085417b410d9e9a296c6ac406b83a20b32016c133005a01ac0868c410786346c269406b8436043418e831f062601ac0998356843709ec086831f062601ac09981bf04360a4414ac6c7255109ee086802d04f60d2c1a2843c85234a3c14a427b84f60a44035843285271ae4359854885230b3c0868313063600b409982910cce0bf412b824f220624ac9c84291821a0c7c035827b198e4a3c0998313148606fc606921484f7043418f806b026606fc16282cf021a0c7c035928f062600b409981bf0f96199c17e8257049e440c4958382821b00b41cb810c844f1b4490492a8821b01ac0168133037e1b34170810d0b4e1854119939d00da1c0c3888ad7044e22b40fa8c2f07862a1c5628c7d07f211b4148422784661c4438186150b4e4e741678361044e1762086c2e100d600b409981bf021a0a5c4af8a8722821cec509897319ca09ec1b18c6b05fa2d1460689c4821b01ac170810d0266224494781bf05e20a4c15942f180d61f4a170c06b251e00b409982e10b4e1854119939d0ca22b5c60d42e1821a01ac09982e10e764504543928f12e61a34672827b06c631ac17e88e085c304340358133037e0b16123928f082206ba15ec3f50ba90a5e8a0873b059e122413f82c514aa0ab473c429398d6366c165410d821a00b20accadd108104368898869264d01ae0168397026600b40ac831f00d6272c0bc81f480d705641898133063e01ac0df810d0437290c14b8a7d15710436086802c82b300b41cb802d02b2086c8a185a70c2a4e744e58355044f02b4193829c82b31d04099821b0eee00b40358159026606fc36182930cce0bf45cd8a7d159a089c159cab9052f06bc27086d30c5a1c7447d4293826600b4035821b02b206fc14b8a7d14862b74159421ba2861d04149806b06b204cc56e81bf14fa086a159c885126e2ada10dd1ef17bd01ae01683970436199c0168233026606fc0358313063e290c15986c913b21932159ca7d052b290c3278a9480d700b410d8667046601ac14a87410266284c10d82fd0e82199c09986c317364b9401f8efb0a4600b40ac81bf159a17f2113c2ab119231aa10dc06b005a04cc0df821b06260c7c1a58a4315ba29f48f68a950d92272c4cc421b80d625fc0168133037e056456e82970436089c30a931912e64504521864c852f31ac949931504de00543a09319258e3aa424241598e820b3c0bc83610e262c1c1f9811480d71d040168133037e1b0c0ac831f1d2a01ac33382fd0f4e433a035c31f06b24504361806b0c2a08cc159806d20e2089a035c31f06b2036c8a08741132a284c562807d04fe01ac7ac94551cbe39140eb8e5082b304cc0ac866705fa0bc41278257243e1664446424794fa193411cd1ed1339056609981bf02b107d662089dd07362f94027415986a62b3456e864c821b0b3c0bc843c805b00b45439141063e043409986cd02b207d41238973057a0a5c8a693b304710af6543914112e6169c39d86eb15ae))) (q (ReplayFast.packedGroup 6 0x1b045ba82ca8a374c4c6c4859e8a17094c12b819b0a610d9e381871106cd13a629785be89cf0aac53a42e58b6a0b9226acb3319922aba261cd6916b905be8a0831f02dd0e0e37683828983374490f85fa89632efc08944a786ae0ab40d081fe891b451c00d43ab80620eaa243ca51008511de481864686a308343da83511a024c8a206c661081911d68a38cc5042a006a236c0191cd910f60e0817885c33bb41708e7a817f10541f689270d7202fa20cc97b0a4a261a14ac017025d07d60fa82948827008c17f42b385662ea2208c7ed0fde371c42041f583ea25721c1c5af26cd0e068f7871f20561a54350909c86ef1b0460143718a5a25521b0c1a70d6d0d6600b89bc86af16cc32a43538a4a255a1a8c5b506e10cfe37786ed21ae45ec01f86eb08ce30b437c86fd0dfe1bc41398b1d068a1652198c6e510910cbe6088fa4863b1b1441e42eda24a0bb218bc09b29810c5651a9292858b1bbc54c40bf8c9602fa11cd13b0599087639d8aa682f305e48a08239005a0a5410e8247189641fc243867b036e0a9467c8ad8852b00b44c84247950e3a548a0831f05fa1cec375944d18d60aac9498077136e4efc10291a1235a25c41b18489014e095c38485e30316354a11fcd2b0e6108e601682390a8e312a11cc179005a087411c802d0a8e2fbc51c8981036627b211cce9522820be46359293136e306436288d701b63adc5e9421da28605e20e1c67b0f9105e60df81c302f2312c0e4c65915c5070e0bc802d168505e6016821d02f2070c01681c91896513483f41c98d8e1b8c0168bef242a00b4578907e82f3070c01681790d8a072483f8c4b132105e60bc82390da63f5211cc02d12b21b1c37192150c4e4ab457e4179805a05e410ec99103ea479c50d41798e8205e4103c2cf0aa1072637686631a69070e01681c303922ab462541fb8d3a1a5c90a41f58cb2312a0e4c1c3037e3e0c2538c4a838700b45a1802d13da06fc904885d0fa21b8c0e48547038606cc66682ba83931b1c371895915a248520e1cbef108103866288c7703b22e22036c48d009a1f0a034c28106c500b603485a70d8603841d1838f15f23ccc016806900da038436185a707460e3c0fa866703864b9457c8233273a4b0c6248023007e320c88f840316fe0b043bd914d230d070e36185a707460e3c0fa86ed038616c2070c0690b4e01b4016866704661b0c07081c903f6199c11985a721ca19eca0282df1cfa3154011820704ae4b5477f42078cf62bcc25485650e0a281c684851a8393038403485a700da199c11986c3039207ee0118b13175200dc1bb8b5c83930384034806d0cce169c016939d0392008c0fd86031596081c26884d30d7a1f8c285831c83f706fc33382330dda1b340118a192386292c3a183171df507260df806d03f6072436a885d102e0b120fdc0690b4e01b4333823321ca07249a993a50d9a00b416b80e1273a07ec9bf829f015a161a0fdc4a90046199c0df825718aa2fcc52e8ce317ce133418b8b90839300b436680690b4e01b49ce81c915964f1437686670466169c589939d0d862ffc11f80230e8614f477d41c9805a01a403685a70cce08cc0e4937f053e02b49ce837f21ca3dcc08741c98dda286401686cd00d21d0c0df86d510ca20fc03686670466169c58990e50d86008c12b8efb006e135429f83170529038603485a700da199c119939d005a06fc36186f105560bec590835b17fe320c01b89e104aa095c102891d053e01ec07092f723661bc4155905d1641038624d810f062a1b5442e881714fa12ec0d78b0b239501b6034806d072e169c016829b01c2072410e92c303f5087603485a700da0e5c07081c90472087432a884e847301a497c806c83931bac4ad41338d861bbc25188f681c304cc034802d053601b42d381bf1ae24b0c07081c90aae08e20e4caed2766072211cca4315ba304c066902a83eb1bbc251936682672bec036c069047208cc388870f0e0618548bf813300da00b40df86cd05360b5c7b78fe326962b147e3822303ea22942b0855b02bd07d6366806d005a0b5c0df8069048e08e2099c069047204cc03681f4848f1854812423980da4e94016806d0d9a0b5c18a829b1bf104ce03680690cbe08cc18a802d0d9a01b4034865f05ae08cc9d2829b22fe169c0df86c3156617b42f5893f02660aac11c91b3125a104c626890084731b5442e88171bfe31d2099c6ed0d861b3437a8abd0daa21743e887dd102e12ec24d86a716424bfc155867f15a626bc09981730aca24820b9ce13139901b6034832f037e01b4059c39b185e0744257406d95ba169c361806d016621442ad87c908ea134c267870f0bd2305a059c0b306a62142059cadd0a3a02cc363863e80db1b5442e881702e64a3c036896f239646cc155823882e7091c0b9852308e90cbe034865f046619c4589917f0d9a08fc1988851065d0cc6589865f0b4e1b0c33d940505be0dd44f48707066219fc87485650e690cc6155832914d24bda197c1bf0daa217440b87d1251e31d435392ff121908fe32f86c30abe286456584d30d6a3e3c2ae9425006208fc0438177021d0c9e2569218863b134c58e82cc861f2d1c45c42f181221d52170c66b279d0af6155832905f60b344e18f5a856700cc55a427b872e0d0a034c069072e0d0c03442398dd21b945114133a6b6) (q (ReplayFast.packedGroup 6 0xff43b0876b1aca469c3218c451f0110966ce90b1044208947a5841994ce3e021fecf9507fa3e4c1f2894c882f02ac6b280af1e2a04047cc441585d63e021e0c0b11f0e09840558d65014a37a400f80af1e2a02241e08f9308aa3e641ea8c970ebe201409d8ea087830f940588f8704c202ac6b280af1e2a316c62f8f9902020f04750841508a23e54217907b0aa6123a20ac37321f62acc05a86cf19690f060558d65015e3c547cc810101623e1c13080891f3615d422b813f18650ede405916086db2f645ea871486bf06fc83e4323872a006a189c1511b91082e2d483c10416308c1d0842685c70c8c89f425594ae226a05ec3a10cce02f41c6839304aa10ec3f48b81171625341ec8b8484ab1bfc12a805327aa01f44ed825284ab1bbc35986eb0dda2e2c0c683fb21ae10bc2108bc7170211941e785f7119a2e3a0c6c03f157e0b0420140bd8ba21bc437680bd243e1bfc37784230cce08841c9838d19062d845b38b6b031a095c5ab904d004e10bc8fb884b17022e3c0a28dda831b1bc4376921f16d608d40eb8b70817b1bfc37786ed0cce08842e88255172a0b8c21d837f22f600fc8268b6d16fe2d9c1b68313060202f40c6842519ae18cc133917c8627357c5b142d5a6fe2a5a14ec81b19410a3e0498c328427029c6e941759afe05d433f42079f663fe40ee8dac83e314544eb41b18ede10ac216844f011a09443fb8165036207c41479068836b004416a417587b60f5481640c985f231ac10a82ab01920bbc46d40c985560c4c99380c918d6084ca26929306260be436d81b502ea0a7438486c50e021b0c3cd87a7038219f4528817906be081c1b1435fa26e02c4220429d8dda51342d78175036a0d7c0e08179000e0aac35f829d25250d7ea2682ab06262fcc49a85eb059905d694982ab0dda16bc0ba87010d7e06d4381879b053b0c4c8d682cd0bea134a0bac1b50b5e0324635944d0db605d42ff8935026a0a74758863926490a7636d944d036a05d42ff8935058a070436280db0d8a048c5dc417585f20c4c949944d0f4e06d40ba85af18d6085415586db0dda04bc168905d059a003c00b86bf094a1c24091879b0bd62f520dac175019231ac109944d25260c4c17c86db0dda18f41af829d076e1c543d383630d86021c5e081c1090e05e40da43b782ea0aac37685af0e021afc949874107f6046436d899f093616bc15586ed037e3aac20c86d308661b5442e8817105212f42818aea86bf31ac31e81750b5e032415592930dda01ec1af870120ba1afa1afc07b25260be438a86af0d8a1b0c09786350ca906d636181c10d8a048c1af41758b5e31ac10982ab289a4a4c36d86ed158604a40da8415082e145c0438b210d7e070438081f502ea048c06d835f97720b160db878e836b12a49498129055616bc56180c918d6084ca26831305f21b6c376851916421afc384870103821e6c7c78a5102ea036c1038363226e1b8422081f502462ee45e58bcf00061e3c21481b4840f036c38480ad1a4628ec053844103ea048c5dc8bc303c62d620bac175040d032694982ab0f661424286850f019216bc16240c986be1c2ca2687b30a660be438280c90626148c3878c6b042a0aac36d82ef0a360b3c10383b71c15146e30d816d0382036c0fa81231c8e2f5c28d878e86bf1c2ca2687b3062a4a4c287812b0a1a1c14387831305f20aac37685a916422fcc6e78da326320d7c1b182cf1c0d1ece17c83132526513438287a70e1604bc82e800f002e0e0c47347a7a58e39a23c7c1b313dd1dee1c6802c89ff1bdc82d921487db1afc1c78af8817f16a41d086c305f602fc1068b7307da35ac991931f09fe2fdc17a905d07051dde11f8a1285731f4440b82b90d4e4aca3bad2ef0652282a3aac5b514dd01ae35e806a8e9706f40dd801a84731aec11c47398e721d2c6d081df1acd1d2e0f481dd1f4d1ce67f68d7b03c23e22398c1b7036626b2394c4d109a612a4576426f84aa095c1378aa48e3f0fd49d246f5807a00dc5d441fb837e07ea07cc0f701f23542374c4cb2179192e361864a8d9f132c85b46b784620702170c85d10b620a482f82e08b13366c2c4840e8d3b036c71a468ba31a460422992a121a508a6345869d114103f67fb8e21045246d407e8d24845338841148d108d3b0a2c455469793aa0a2c530468b851622da33fcd93079a365a338cba90f82093a25cc08525a90cee9ac833b01fe03cc698405780ae12e405393208cd7372404092308cb3077c6c04655801e34ea326cbdb1bf6015a325c66520cd18de13991a88c4f1a2c469460388be1a422fec2af21e1178e32f85668bb306fc43a45bf8c3605b45c545b5851627b22d8c20906ad12c67b984b084930e6c1c482491cf10bbe6cd936f05dd16ae361838d0742171c06545978d861ae435985ab0b310d2e17e834b0b2d167e9c9801b037a2eb22cccaf91b89092652a824903a9129e0dd84a68b2f2a0454b4595985243fc6ee4591985e074430a83c30d8649dc35a4587855e47fa198cb4916a62c8c57083311699160e2d186368acf16a468c455f8596444c1638a850d7617ac5d9434382660d0a2a8c39d0059128e25185508aab215c2a245518dde1b1401e92fc8a9f16a4961454d8332103a2a4c78f0ba914be2d7906d160114b61c683a115f107de50481f714ed148617d92f68a3b) (ReplayFast.packedGroup 6 0x13c45e04337812e11242b9840085db3e5c224853f007604941e580d301e6026c09f8ea1066e03642698edf07ce0fa41768be0866f056c29f8115062f0fa4269430b81e6224a176cd6501e646c486091c70eca09649138de9153e0b9e90b8d8284b7188c09a8f9c843f476c76f4125824a3e4c7cc82ed1aca0b9c10f90c101a603cc12d826085cf04947c980d301e601849da83751f2a03ec8a68de8843f1d9407983d51e76489c7cb843b1bd1049601d80d318b6317c60a8373074e108c1738edf1ee6005405a80c31d4204942d38872824b05041b980f3075e0f249b58c351a963e5404284431f362f8427c878b23164b9c092840905b2087c73242e781a6096e0608f7281a7034c7cb8f9904b60ba44a382e71f260dcc26384c501a63e5c1858d65012e3e6412d8ea105d203cc0308c5b18be15ec2b98f151f3605449b583171dbe2f848608765023e3d2c3678d3302fd0c5e01d80c125d6456a185c25b05db018443542e980c20f6c4358d6485cf1284890428781e63cec2d290c11e2a2f845e08ede84b7034c12d83e71f260e441e58f991f2e12cc0798061172637a41c383f51aca3cec07d90c110463e5427585731f3607c4130cedf17c23a8212dc6dd09423e741cb943882d323bc30088f881a7034c0308169042f116424a416982d20fcc6b283cb01a601846158f931f3212cc7ca82171f36117424a421786d603cc60e80fb1e2a07365dd8de882d3123c069c06101a63e4c22d930481a710bc7ca844d087637a41c881691f32108c030894d07a63e7406983d5226a3592069cf151d4204ec04680f300c2034c08a8bcd06fe3d2c7c38027216208ac3b687690cf246c459b825b17c23e442158f80834f2f8476f41699f3203cc21d8391085e37a47ca90c701f635920a5cfeb1d4103ee1ea80f786d611347e1922681e70ff41db8f1501e62c5472540f39f3203cc75040b18852425a022c045129902961ee894c80bb024423d805c813f1e540814075889611247cf92511f3501860588f1500c237a404f8d6500ea03b407d8e4b0066189a03ac0611bd2027c0518f8705d23e6c0588f15014a3e5c1e080f71f0201d411d8ab281ef096c18b407580c237a40518f8705d23e6c0588f15027e02947cb857708920b24044807d034e085c1738f91066e505a030c2e91f3602c478a813f014a3e5c2bb84490782022403a8479101a202c408876b0f5605a40b3805d01da009c00f81cd1e9635943cc8f87050e018203ac075014a3e5c03f842308523bfc7ca40b185d23e6c164807f00f601f451d80ad1bd23e1c0588e4b01ee1e740a58221044a0bb47c08edf028a069c10b80b9187d052e07b876d00f601f403f8a3b1bd2029c6b2801f00ea02947cb808910f6017c1d88f9481ef02c4725807b00fa01fc51d8de9014e35941e08763244e03fc7cc40b1814e02b4164803b016206749198a9e8163029c0568ab280eb13c40528f9705d23e6c18580f71e2a02b405383d91bd20ba47cd840500ea02c40a58f9304c23e52202c089014a3e5c1e082e91f3611242a58835102211fa07bc0a51f2e0ba47cd8449011215dc09f8ea10a9620e43d6816701ee3e621ecc0a51f2e0ba47cd80a11e2a15dc0518f87013e0f04044807f1d42370c69487a90f4a1eb43b1868b102a10147c9809d195e17a47cf42ed85921aec35e807d18b6088411282ec876f0f647cc42e9814a3e5c1db844b088e11147cf8f931f2a2f9c75082e908ae3594696845488af3e441e080a9014e0fa47c3835d1e2a0cdc527445580fe01f422a8f1519f62a7a176c2ed1f0111566b284050ebe463442c8be1016a446476f44059aca0f049138de901462a7a174c0a51f2e0edc2238f931d423e642258f9f17ce3e741e0842d1aca34b417484051e2a1e4c2bd8825086706fc27743b79f3210b46b28d2d076d10b616486bd00621066268837315f10ede1db8d651d4202947cb82e91e2a10143c9881522c1101617492751e290ba616483c100fe01ec03e8a3b1bd2489c3af918d1d422f841748ede876f01fc03e83b71e2a029c67d8d651f0e0b242028ab3033a32e21dbcf911f3210646b280a91f0e0cdc12f813d076e37a40528f970af60f6467e4419827a0edc6f483c1003e3e6464b875f231a4c2c75043b7814a3e5c04f80a3014235947c38f151f322cdc1db4417888a3e521fecd2d1ac90f6607b8ea0861715cc7cc4261814e35940568f8704c202947cb8449078202241858479101a2acc3b58bdd0442089420c430b815a029c03f8c5b08463b0c1ba8eff156600f49c042619f3e09847c380ad1e2a0f040528f9707b221f4407880b07fa061c33a830a87fb0f048e2947487b33c540528f9707820c5a130c0a51f2e11241e0808904c20274405880505e3052475040b1814a3e5c7cd84490782022475081490161052e6b2801f1f0e02947cb84490782022403e842905e211e4110822510162acc7c08c01029633a476f82eb1f2102c64028a2b101613c423c8423085202c21e0c0a51f2e3e641ed8d6501523e1c1e68f9307b23e745f38f9f04c2112c0538f150af6022475080f7027630ca058d0911f29029604480b1014a02ac6f48d65003e0f047cf841707fa011c213937287fb0f047cf80ab1aca0ff42138f988857342476f442787be0f547ce8be71f250ff61e08f9f015602946f480b11f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x344259809100ba00f40e383a70ba20fe2048c0051c9600940798f971f3205140b3802b1aca489c3b0878301a212cc8dd822101ee108c93c805d007a071c2e680911f0e08949318f808123197c03093a080bb088402c8061156633cc646402b80c251c47cb8f99028a059c0028e4b004a03cc02e8423012203443c087870ef220940158f9b0ae613aa015c375000a392c0f89425265e3b7c27893d919a23c540a1802b1f2102467cb8091028a0dd47c9844700ba108c01884b3074e0fd40a58f9d1f2e3e4c2238f99028a059c04880f308fe203c41084328297108c7cc80f300c215ec2b98f151f36176c0f8825902963b7a02ecf971f26111c7cc814502ce0014725802500b9059e1e6811f1f2505167cc8f97000a392c01280f300c23e5421481451aca059c1e593b282cf03cc0028e4b004a3e5c7cc8f95085205146b2806110c251c47c9414587b603da09cc0051c960094079922701ee108c84881f109e202e476f4121886a01848a6411f8796018409093b3023d04861e5837500c20484848850f027242147cb413988de0f2c00281cd181600c41d341218796018421793b30399047e6b2811f0796048421781cc82430ebc1ba806121223e2c8ae8b9718560e9c1d2870f1f2e00f49fd802d09a9047e1e580611f320f6c7cb907b085e14547c584908173001472580b90ebe1d843bc876b024201840a281431f363e442318e8b1a02085a006cea10276001472580b7011a0094079806118ba038c640878b236243042b7876b0f061ea485a80d1084612cc01883f3074e12441b48f9b03620032082c0e31d4103961ba803107e64332069c139000a392c05c8ea122d21e740058120818b0014058c111142d026604c841c811f11642b7806101623c540a691f104b20bc422c800500c20314045808f1aca3e1c3a692af06ea41ec8d3842f184e4b7428f40c588a6002c51540b1800a392c079813f011a059c3d491b121b23a8200fc56f000a392c05c84531062002e278907a801303cc0a88ea11a523c52002c0091f2e00147c98f99225635941ea80091f2e44ac6b291f51bd200ec07992270ebe1d948c68823001612cc06f80c104c1002e7cc80d30ade03cc2754009800a3e4c7cc80f300c2111c1e6800b101e202c3b1801f1f2a02c46f492271aca280c0828ea11e2a04ec00440b1886a2e4a005c0051f26002c0588f99079a111c237803b01a615bc07980c51aca025c18584791bd2108c91393b5075a1d941fc88230ba207d427740c5800a3e4c7cc8061140604145068f1481633e641e6844700c20dd49298f95003e203c0588d65276604141c28f15229a083c4df40b181a615bc04b830b041e11e200fcf99079a44a2005cf931f320f3422380d30ade0184005837507163e548a68de9012202c2005c4c509663e4c7cc83cd088e034c2b780f309d6207c4109181101e28f47ca84cd0aa6118c4eb8f03084637a40488478800b00ec7cc80d30ade03cc03080c5003e35941f48051218e3dcc2598ea1000a3e5c21f82e909d6207c0b88553231a0b440d34005803e35941f48ea1018a3dcc06980051bd2431c78a800b01e6316c62f80e51ae210e46e685850aba104c16882d9196e3b7a00fc0c501a6007c7cb83e5236e3dcc072839d04b503961f2845b00c2124a00fc0051bd2007c0628f9901a615bc07980e5084610a47ca90910e3611242a98f9a81cb03cc7cc83db244e1d9c40a87650f561d843b5808b01a615bc23c8449089611147cd8f9f1f2a44642128edf1f0e454403a8f14800b3e640798061227a2e4c8fa843508463e5c7ca844501ca359404b83db0616203c406876325ce047c0238f4b000a489411d8407153e2f9c42a40e580760184a4540c581a615bc0798061016a03047508edf028203146f48b9323ea3e5c17380e50f26205418593b31ac90c2e8fa8f9700c22e4c7cc80d30ade025c1ed821e85cf10d47ca844507960fa41f38d651f3a025c10f880b100a09641738880818b3a840608edf06e603cc06283cb07d222646b240c59d42030476f8141018a030c05a8f9901a615bc0798c5b18be03948d890c10f521d948a88f15218e359491383db07be3e5c7ce845b21790bb68958d64850f0f547cc421f884610d420b8478842f3e046228f8683f30f9467641cd9f2e35940c3c3db1f31049609d8d2900121e9207bd22701161eea069c0d300c203dc217821681ef3e5409280d307ca3e4c1f98d65079603cc8fa80f71bd1034e7508f971f32034c2bd8f15030e3e6c09283cb01e607e47c9821f07ea35941438f3b09e243045f08edf0a2a3e542bf80f70846073210fcea11f3207e40928f9701a615ec6eb8f1483f304947cb80d31f3215ec78a821f03f1034e7cb812505da3a84069821f888e3e4c1f383e900ea2a7a069c2ed0076034c0fc8f930616050410f420f885237a20fcc1871f36054401d8f97024a03cc030837307d2119c6b28097010e09647f58edf018207e48ec820f00350c2e7cc8f97024a0f2c07990c500121d7c1858c871ac90c2e58a82ed9f323e5c09283cb01e63c5404d82ed07d23e4c75084470efe04ec12c80090f4a202c83a947d066a2a947c34009a30246341da800901c90bb608a830a830f3e5c2248f990ae614fc09282ed1e2a3a840c38337062e359219bc3cb066d061e0a480f3231a061c5f0854b1dbe) (q (ReplayFast.packedGroup 6 0x1cfc00483970dba4cd416080db099e12b411e83e905360032004c00909960ef436c86f9001500363698d1280171b0c1cd85cd26cd002626583c3077a0efc36c87070e0a1c0c1cb873f23724f840048a1d07260fa41cd86bb266a0034005856c801b06048bf852b0816006c06c812b01fa290c006830f111205643f6822904aa0cf2006c2cd249a354a005cc2d01025022004c5ad143900160048f15000a108c00f802507ca3e5c005800d1f29001607980291aca00941e580051c96008400f83e51f2e025c0238767102a002c9f98f94804b01047cb800b1f2a007c0158be71f3e11440148d651f320f6c02e8f9b0ae6009202ec02900ba002478a800500c20544089817e80bb01047cb800b1f2a007c0158be71f3e11442b780291aca061c0124041803e018422d849308463a84030801f008237a402e806f1f3501760148d6501160014725802101e6052486c94450f1500ae0148d65003e01847ce802b1f2e3a840208de9011e001472580b7005235940798a5f244d010621d8cec80573a8407980291aca3e741ee80051c96008404b80470ebe46343b1846f003e002478a806121b22f840a48edf1f36119c01591f08053017400f402580123c540058f95000a392c0798021012e011c3b3881508f2108c006401f804a007c750800b1f2a3e4c03a8a3d01261e2c973834109e200a47cd84f91dbe002478a814d0292001472580b700163e5422680f302623e641e683d31f2e3e741bf91f501223e1c0208de880533e4c0058f9506d61134750801f00ea0eec049878b25ce101c312834109e21e443f385d7147a002478a806102a200a48d08f8100e202647c8809d1dbe04bc0ae800f002e0be4991409d84ca0cd42eb814105b60c3438b8688813311ac395869280533e4c0058f9506d61134750801f00ea0eec049878b25ce101c2d183410f221f9c51e83cb004a001472580b700c231747cf8e650cde177c314866d09f63d2c0148749031e026427a8ede80e300240388f148133002c7ca80051c9602dc1b580290e9206240048f1502a2113497384070c4a0d0427880991f22051c04e807193be01c47cb409d866a0c3416c813081330bac9bc40939d42001472580f30b7901d60028e4b01e61ff486085bc804b3a847c9800b1f2a001472580f31aca008403a8025147901d66b282871f2501be0048bc91e2900963fe87ff21821d9c03790d8803f00947cb84231f26002478a8061003e37a403a8d6507e6134c2c5849080eb002c7ca80f301f63e6200fc01f004b108c0058f9500123c54006c429220637a2004c061001a00946f4800908464532004c0091d4101c61e68f98801300147258009001a3e5c2bb809b00163e54227847d18a6203a006c009027e001472580f31d42038c8d887a9001a09640388165066a01d2006c0091d42001472580b7001a0f2c0058f95089e04fc079916d21f6024c7c393d51ac902460308259010e117c7cf826d04ce10547c8408f87be3e6203ac2890b1a3e1a006cf99001204fc0028e4b0aea0bb40108c9723d62eba004c15b00163e540028e4b1f32002422284511f2e3e7c00680751aca008464b875f231a041203ac15b00163e540048445018a3e5a006cf99000a109c0588d6480133e640ad80b91f3e00242138d65001a00940488de8801b02e47cf8f990012109c6b2800b1f2a023c0068de8801302e47cf80751f2204f47cc8f9b000a392c030809d1aca00840498c9701a21d843b2825f04d21dac3d58f87234202640048de90af608d45888f96813b056c0028111142e00140698ea11f32056c0798f97004a15ec6f48125013a3e4a069c09b22563e5a04cc13d000a392c079802504a202640b282211f0e0cd45ce40b9800a392c05c8de9011a01d47c8826d027a3e648e391691d4102e67cc815b0172034c0488d6481a701841ed83d51f2e3e4c21d81f881a3465c64b40b980ea3e441368f99003e018404d857b17f2205410f914c813b0fa4690408f87961fa203ac07505da3e6c0ab806100ea11746658f811f32001472580f30126023c2138f9f04ce4d8c750408f8126001472580211f36055c030807508ba332c7c08f99192e1d843b591f51bd2016c62282211f0e09cc24f40759f32001472580f31f2e15ec03a8d6500421c6a03acf991f2e01847cd80251bd232147cf815b012215ec0478f9300163e541b5809d1f3a0fd403a409d813a327a03ac02500e902768e2880f1419023e0308c851f3e055c233808f010e09641398f87013a204c41b867706e60fa46034091800a0f2c690408f801601842e481571996399203ac7e91bd100d62788420805702047cb8d65012e01840158f91028e2a7c03a92af291a3e02015cd01153d007e8fa8f968017002c0908de8801700d40128f9b00163b7c28a907a8017002c78a802501a63e62005cf9901e600ac6b2808f1f260f54913801f1dbe02e40058024803f0fec015801f1f361454047815120ba1342047c3fb0056007c7cd8d6506f6047c09c405d80c251c201ac3fb003e00ae00280e50049007e7cc8f95000a392c6b2802101e6007c5488f96803f018422c801f085e125200fc42f00c206548428a9f1b060f9401a8f931bd2023c00f8ede804b00147258025016e3a82012cf97000a392c01280f31f3205141ba81670056359407b92272376108c3b082210f06) (ReplayFast.packedGroup 6 0x210443786f70eb20b5c3f6881b0fb24c6c19e815b021e033425f9201144d007e99b839b07122be40a59327003e257c1c483930dd61b0c01086150b8e173c0a486be82b30e6c1c48af907261bac36185a9270217c452c81a10599052e1cd838915f20e4c37586c304c24e0435f85f10296296432f819b046628740ac84d28297052c19486eb0d8609841cd838915f217c49c08301266e0e5c2958393145e07dc01186670376093c01681ef275621b43ed8b19148907de19486c307360e241309381145e0e4c972814b0dd62be42f8831f06024cdc1cb852b229207dc016931d13f21d64160907907fe3f720fbc31f06521b0c1cd838904c24e045178301266e0e5c2958393035a08dc4fc875903ed08de1cb852b072606fc11b414b86521bac361826114c60e6c1c48af90be24e0418f8301266e052c3a5829a83ef214c83c87c703ee26c20a5c285072e14ac1c9802d14660a6c011814b275641e453c42618b9a08762e3802082931cec8a08a870292438413f89d30d19007e1cd838915f21bac36185d30ba217342a486bf0332007c16b831f21c1059e1e1801102ce2f946b14061843a23f4030868312d5097e1df93e724861342069c8f30c0a23ba068c0d101a634140f08de081a7079c069425b868e432c9ba41b59a6e040474c40c3836a0f1c25080d70186303c5d88d4102e305c419f8d3f26e9019e254905c80cb01940338023172909661ed894c84a30f544a6424997b630c412b423da312335211dcd010d5108de56e84fe846b480451b416982d223ca112c2750c6d087e7868d4503ce3c9210bd0431b15085666d949e841f478c51b41f98b5223a42b38da305a907c63618a630a0e006a0edc14b0035073634d8098825b159423990070e0a36c4579927d277604b43468cdb2409071e0db82bb0ff20a743eb40bf92ee02fa0d8c6ef05824f020d3c2fd017a1c8a0cec5a90dda0ddc6a541959086063e0db86a4830f139426f8af6804b003c012417f8b5e0b9209fc741027d05ee2d98a14808719f4021417186f611846328be882cf16cc55841658e8212120acc6b9052d05361a78dea8297198c6ef41498e66107a0a2c6ad0525050e1fa8df282830afc4e1413f80f605ea09cc0c915ad049638286f90aa9048660587050db102468c4812e805719ec0158090823f0ca415590eb08e24bda089c6c31f79044618c872f0cf62b5a082d1ad15fd03ee10a835681ef0e342cf40f385ae24e2073c73b1ee9039636286130b4e1b6437c83a307d9002630c800881b300f42ea40d383b6341a068cde71bde076468640c59ae63eec0f18f5481733f947b881e31b2102de32e87f4816306dc0d989f0809b06dc02640918e761b0c33d832101221cb204ec6cd02c600b204cc1bf0da1025e1c9802c81271b0c2a140918dd6197c6e5894b127d023e29c924e80eb36440ee8fe480e34f246c8406f9546193202ec62b009f0c0c2ec404d836622a2020c991121a267c0dc81bf133d00ae39d919480530674164401f803e19cc164401f8d8600a42d380210332007c2018a6c805300840cc8248804300241c9802d133d007e0148393005a45fc004801f07d20e6c1cb83890042013426990130baa4e74381870f0e2220bc015901327ce45c44b584d11cf20cac35e8ac5196606aa015c52b20261b0c7e093810661008600f839b07d20fcc014917f00121b0c8d5807d00fe0b5c2c880250d1a00848a087030e1e20bc394401f8052007c2ea83e92025007e015801f00960e24469402b87e61644014801f0096172c1c483e922fe0e4c026802d00121b0c5a482492702134426981cf093614fc4b5860b00b9007e00f8bdb00520e4c016917f00120e6c8d580a9014e00ac7af804106ce1d647ae8fbb13fa37da020c5d5202a165a015c0231be9007e0148393005a45fc0048c2f23562d2403e807f0d1a0fa400f40298ba617341c4839707260fa4015804d005200e461780090d8639e43a5819b009e0104030829b09a636f44b5406195ca48f2020c19b0c9201341f983e9033a267c017803900c2010436481bf15ba4e0416684d3159a0c0429f835f15824852020c1bf15ba066c0d68437008205c421f85590aa6021c4c4806f053647bc141841114e64e144fa406f81be039a030c10b13a101765a68ae10b062c8a027c03907260e24014874b1cf206742e683e9185e00bc361804f126a4e04188404f859a026426940418a562b745a481bf10822174904852b15422792015c029005e013c5d1823d00fe01f401c8c2f00120e4c1cb83891cf2174c0ce819b005601042b3899715ba31ac521899f0d9206fc53e921480831b0c5828a590d1a4502015c397005200bc027838926a639e40cd819d07260fa45d1807f00fa00e461780090d860b5c0158b0514b21a34306801f169225a43038e6680570024017804f00520b5c1cb93531cf2066c0c483e900fe339c3cc8bdb007230bc6d18237003e2d240df8f2b1cd6381480b8fc717563f8a014c02f0d860fa4012c0150d69007e0148b3f0bb9002600493e10dba46e400f872905a646aa010c5d507362e8a00fc00923724f84269839307f211743948494801735b432c8db28013002436c870300160c0426788a7215a12b42ea823d073626a4166400b80161b6439f93e1072e4cd40c080db00124f841f28f2f07d20cec475400b8db2))) (q (ReplayFast.packedGroup 6 0x3be408780c281831c2c3848587002e40cc220870d0e021b04362815500c6021c06580d102ba286429591d9021e03f40b488d107020302068c325024d032e422832b02a501e6032805f0d8a1aac38093e707ca003c00a825f095a18d426780270b0e01e4065884512ee054a065c70b0d5a1c34380870902aa11dc2068f49229604c41a8859a80f3019402f86c50d561ab400a84ad0c6a009c2c384cf055e01e41508745198901e63568709081e0b3202fc4ad0c6a01940138587099e055403c88e500be304c6138c0b0ac60c9c3828713065208fc08f872e80bf12b4013806527ce0f9c0518021099e1aac8c484ad0c6a161c03c88e50cc2003c00a825f02aa0abc065810f266a0104011830f059a340402f40cb801e161c03c84ad002e18d42cc80cb27c20b5a065c4ad0c6a060407e80d304aa1b4c71e40c18302048c05a8e3c81470fa49f34065804e01940078015002e1b0c10e80ca80cb009c00b800f002a1b0c06040218146009c2c384ad099e055403c800f002a4f9c31a825f07ca0fa41f388e702ba1454010831b010e019406885cd0d86298a068c0150d564fc43348063217d019618d801503aa29541a28d528043009c2c384ad099e18d4473815d0a2a28649f383e707d20f94157800f002a4c9c16681d51b3601f4672827101fa00848c480d300ca1e1402687e48043009c00b800f002a1b0c01080c18b9a032a051c0270b0e12b4267815500f20abc362839118260e5c6138eab284a158c31a832721da0c644938314804f12b4157800f002a009c05193e70c6a097c1f483e7018215c49f080d10e82036c1c88397098e2fc48c4816502f20c6c1668245058a05b47bf8db711f1034605193e707ce03049f084ad0c6a009c061c2af002a03cc72940c18146003c00a802701820ee406d40c181a2028c9f383e707d2003c00a825f095a18d426780270182036c3628391072e131c12a81f502b61b6c95c80f90b7e4f9c36d88e7095a0abc00a8a630bfa167407282cd256e32243df816d1682030c6d588f081f312b415784031b89034605193e707ce0fa4007801504be12b431a84cf004e030406d86c507220e5c26381f501a2005c0b88a630db612b407c41718806096c5b140f9855e1acc876814501ca0b342768ce502da030c47c40e58d66055c18f87a30c762022068c015095a18d40c080d126de233a068c6c503022d8c53184ad0c6a0abc16682c704720b5c6cd86d91662087c3aa8229036e26e205ac93d1139028e05184ad055e003c00a93e711820d64a1e80b5067e034205ac0a306b2005c007801511824f9c233943d01ca009c06d84ad07060abc05a8531063e462451685d3073a0d0c62480230696142c61686f923ea502a072c4ad055e005c9ba80d1964250aa05ac02701464f9c1ac800f287a036c25680d11e3a02d48c480e505ad0346051802701b603440078017095a4f9ca1e835907060abc93c83a918922a8c0c640d1801e00541ce81c48147009c2568017001e005402a80a31a06500c362853b27ce23042e2838308ce034437886fb0dfe0cfc9ba8c6526f21f3c83140d1801e015436293e70a76171400a88c1095a0abc85d9499059a055c06882731aa5034615786c527ce12b429d85c529320b3485d800f00aa02d46a98c9b0e320d1416b932104aa233a061cd0b01f206d205ac4ad055e29542019498814730e43618027001e01541578017002a036c1ce84c727ce23042e2892924f22ffc061939d067e418a013c017001e005494580270146439432a80b501a204240b888c081a312b41578015188e098205ac00f002a08cc05e8a2c814712b4157800f002a133c54d93e707ca028c05a8a55059a46243f081070b9a07c48d9926b211e30b205ac0a327ce0fa405a86c31872173453181b1080502d600a800f038a028e9f383e7266a0fa42568a9b099e005400784af004e005c94580ed018208dc16780210d5609a4211802107960abc00a82cd02ae01040b682210046358402f8d9d04e61d3c0684027802a005c94580ed01820abc05a800f035a099c08482d3020e4f9c460846702e20f2c25783e700421aac14182cd02ae009a02fc66904ae1f3c0318cca804f108c0d68d53119e09cc04380890146034401381ad008205b4110938f00be36743b68d3723620a32141c1ad001e0054134c2c103aa366c03e8271256a01943d8804082e34f9c23384ad055e005c00780150caa0d64a1e8c3912521fac5908bb102e1099e0d6823684c32c849b84237855e295400b800f002a4a2c9f388c108ce4f749b883c30fd508ce361852d11bd07de9bc80230ce1056657492ad0931052e25584d0825b2a1c74a873b0dd61b0c17e93bf0cce094c4db83630142422a00fc6eb0d860e241cd8af90296007c2e68298803f0e6c1c486c3025a16b49c0801e825b0e6c1c48af90dd61b0c10e85f0803f04b41cd838915f2052c0ac801f243e0b3200fc01f07360e2457c931d0042073c1f3896b09a504b600a86eb02920e4c1cd838915f2052c0ac812d26924bbc17b87071b6104b60118667158d007e3758149003e0e5c1cd838915f2052c0ac852b025905261cd838915f21b0c1e186150b4e05ec4a0412da66e0b341c4839300fe106c03e83970dd61b0c6ad868d142604b46cd84ed005a008439a87030e0e4bbc24d8b1f27560fd429f830f058e) (q (ReplayFast.packedGroup 6 0x4ea0aac52912c104ee05b8ae2814706fc904813b166a028c01281bf0daa138c4da894c814704ec0128017037e1b5404c86c9241227d459680a309c62cec1cb8aa8827706fc36a8025027615440d6801f073a005c7d2884512520dc484892c302421944687834c82770094036c0170169009609d8155037e1b54036802510a101b60aa81bf0daa01b409d88450a5621441e1897b09a614fc0ae84d9164e06fc36a84d901321a6462581b70b42194406b815b165d05762958afd01321a640df8c4b036e168432880d71612056e415934705bd055603680991d76026436481bf13161b5209dc13b00db026436481bf24122d2c0df86d5241201b431f414b837a046e1d0802c80db0f0c0a5813102aa01b41e184d3278a4f9c2ae811b003607440ff816682370e540fa406d804a06fc36a815b09c248240aa81310d9a05743318243049623ec1e184d3202601b49e285590aba021c0e9811b286105961e1943682bb05740d68025037e48240aa8a19164a056c29383c301321a6462584d309a2035c45881c90a7e1564415839509fa12bc1fd819b259248a463c415d804a06fc9048b42804b0f0c09886c3012e00941c4874a82b706fc9048b0e82ab06fc36a9209032104c60df86d501321b2490486cd02aa04c40aa81bf2412056c50c8b250a4e2c3a0adc15501321b240df92091696056c3768155037e1b5490486cd161e13744a681490081056e0aa81bf24124c1c04c86950fea43bc0aa81bf01321a6c90492ff13fd055604c8ebb037e1b543668851003e010209dcebb013104c65258aa1140202cc051888f1652028c4f5412fa23e3612093c6c51875048e01e895281af43bc42f80d6824313fc34a86a123c1003e39d82f91baa43cc18c8dfd065615ac09792ab001d047e2718af6821317447b54107a45e0d72037c7370dd61b0410a405780ae1c4c03740f3a832039a048c0912525038e3c481f4817f033c15c40ab804602fa024c04903ba07a47dc40498b023ffa000c7e91c0a4ecc04480ab0152029c80f8fe301c603b402480f31e563ad4812857b1c0a04ec1d98d290002483a071d3b3014e3cac0548fe30fd238145518ea31ede39ac864876d2362038c75a40f9879a2532079c221045639549318f6e81e3008441940d581aa186a019c4df1299003e098812f001e00ca072cce5104d035e0e682b6817f083405f81f8804f009c2c340d1830e2532061c0cf15ed03062f58a84816b1b3402040a3837e06e2032c2cf02dd01460ba894c806f29241274033a6460a541794021a4de095a00bc4a100ca00fc00b802100661acc4388ace8067005c362803f0942268a010c017007e01947d28d7108ce00842a283c500661bec37c86eb0dde0cfc9ba8c2d18ca461c0ab8a89090610ec0788a528067128436290b7231251da010cd711f4a119c00b803f00ca017c25086c5072218d41de858f0df21bac35986ef0dfa0cfc9ba80e5159d005e01f80c3094200dc31a816d00be030c010803303ea3e941b984a1006e18d402880170d8a019401f8b4907d20f941f3896500462e2c1978eab020e0304381940b257251044c9405196a20af45204037806600846b88fa508ce00fc032802309423184a01837309ee4a2c00d936b0e1e0c7401b8031059a095c680810e806700847d2806509420e443348c4f073e03cc08485f305910086010801701a2008400b8391007e019402f802309421b1438786fd0a663aac0518c7f136a2b5200bc391007e019402f802309421b14605838717ea1c3c37e8399002e4704060402180a200fc061806509421b149d280211aba03e2010c05101ae02d49d2803f018601940198c1309421b14010853b073e047c2018a5522a5047e3348d5d114500860bc848f026a13540108fb51ef6075c7fd40b581ae014403280331826030c25086c5023e1bf429d8ca9030207d440380b500620b5c794894f1e560f7c6a3411f894200cc2644051807e030c30f80330942313c01f80c30346014401186fb0c9a2e2a028c03f00ca017c3628adb1d5500ce01f80330cd21c3c6e04033807e030c032805f0046128436280510022004c0198963175218bc96185b91f4a52649e582cd0a620b5a07cd49909a10146011805101e7008c01f80650942134426783730a7e119c9b583a901e61be437586ef067e4dd4425824f04f230b40ab848281e71284362802722a5032e01d80ca8147028c15940d7807e030c311403f872e019401f89291d5500fe37e83970d6602f437786eb0df2019402f84a117ea0e3c972803f01ae13441e384cf067e03966168bf1230d035e25080e481871284061838f072e035c37c919b01cb447426840d78186019425080d3964209ea061c06509421b1406180d3267a0b4c16486f9222213da069c0c3181603469ef80cb804e035a061c06500be008c25086c50e1e1c1437e853b0db23aac1bc85e5018316e42c780a38022130a032c4a108320ab4155805f00464f7c38786f480bf017c03240799556253202fc03b184e3e9402f80650d760e7c33190910c8e00f45f381f50242267a032c25d00bd014678e8dfb00a1017e3768eab09421b140bf8017073224c2010c179269a13542478f7b1b5e07647da40178146019401084ad099e009c2c38017001e00549f3863504be0f941f3805f0e121b14360870b0d5601e481984410182) (ReplayFast.packedGroup 6 0x194449291e3035a06cc2ea8b690d76243445c81f7059901a6013802510b6217400380650a56259c4c7898d0dca168c3648841120e21144ba849d0ea20af448f4027804e2644012885d0fa21b34013804112ee3f444924027800e02740d6802510ba1f448f18925004a21743e88007013a06b42d482b70546197c2a683290599001e0488007004e01a433d8dcb03de169c36180650a561bac012885d0fba205c04b906d01ce0354156919f059a126c1808b19141e12ea06ad06d004a21743e8815521d206b498082cc812f19ec375813b24821c1c08292f68123001c013867b0af21ef401280d502a901a633d8c40804f019400386eb1336009442e87d10b4e14ac37288410cae24344b6815b124a478c0d6877b012d001e0328007129a038c29581bf004a21744218817132225b425d86a3036e170a003c00703ea0704012885d0fa2019400381f5035a044c4bb8027012201a2013c52b03f6009a089c00703ea06b4032907f004a21742958111908201de3798166800f001c0888b4500ee02d2088c065000e009442e81078a56475c420407780ca001c012885d105214ac19482ab0ee60824088810700ca14ac003802510ba20a4088832905561dcc102866924821cbc03b870509021104031896a82230ca415587730412148408c83fb0222490429f85150a0225ea088c2fb02221a1c523838502560c8a088c6eb065a04a43808ef4820f041c7ab92b709a5041e19482ab0ee6081429086690dd601dc8d684810d0e018c220870b03163d5a003c02510ba20a43cf897b00ca19ec00383fb0a560f0c26986350a7e126c27e40f38562222a04bc6c3004a217440b811b012e2be491a92a481cf009442e87d113aa4d7c51240e5856e0a8c2f84027804a009c42e40e389ba047a051c0a31355019600080650d9a038c77482ff14ca0102071cee91d8e06fc03281f5035a038c3ec88670261038e0b9812080cb25f4032897703ea009406ac85d0fa202ee0d68087a3c62492032c02510ba1f447208ee9145e25f40fa81ad00563b1c420402ba3c618b2009c1c11aa500068a18000801f1b3401680d52739000600782fd00021cec18f80130556453c0ad87768027004c000800f0226257c01f853c80271cec4af800102a6003c0d386cd003e00ac06d80130b0e4ebc31080f68057003c17e89b680270c7c39d913f0002003c361812d128a487c870400f8002257c009802b001e28bc18f91412286007c332839d00ca0b3c2af40658a5606fc45d8159239500ae8a08683000200ac366801302c6356c18f9361059901866398f3e8027450c4af8001005a003c36f913114b22b74517837124260092007c0010d860c52000c0010026021c330800f0e76257c0a9831f150e0e141c8913f00ca036c2c380b505fa01849df806300420c8a043c02500264504341885d150e003c4af897b0dce07d405d8087038102ee0fa81ad0fa20dc403488410123478c279406983ea06b4013c7d123c628e2009c065004a21743e88013150e45044b9873b063e284c8a1800f12be25ec3738ce506c60bf401392e32681009e4f1820e80270c7c39d913f0e761cbc3428321001e257c01382fd0d0e4efc09f83630026028400b80e3230611b46529442804f10f4971873b0e5e1a144af800112f61b9c53f83910a56210442e8130801f009c064800e804f37542b483190ad64efc17c873b06c6257c195896b01423224013809101c500068a0806900022f2422f80af11f9000600082fd00d202eca0d894d136e4cec6bb40698176000417e873b00d20394543868c81cb1a0400080e50e760bf49df831f06c5039639d82e280d309d403440278e760c649f280e701e6348a000c0bb283606fc8a180270002004c38980e5020e171445d4107838245147bf40e5863e2a1c167810680273a5418f873b136e03941b14001950e06fc05d941b087a04448438013129a0004167838b00aa33c2088c94d283602ec54381bf0792000416793a5129a506c54380bb07922132000c0011505009e21e914104ea450c9398a870176506c4a6802700320f240a64027a282450c9398a870176506c4a68111004e004c1e4914104ea2a1c0a6d2c729262132088c88701920aac0a64027a28209d418f80bb12be1cec0a98a13004e1dc205dd1430175021e18f8561027e021a05dd41b129a257c39d8335063e45049d7811102a605d493082cd05960d841678a93017505d639d895f283604440a9894d004a219441f8e950a7e4ebc18f81bf06420cd49e3921f02ea0b3c80680010f1a363c51b8be307a20f542be4111a75e3a5439d811100ee02441234175929a2a4c0a984c1017706fc81f8ecf1e0e2a347ec80bb04ca499a0b9d1e315a505c629590a282df27246a3416995be164a0b3c1bf024105763738c7a82b7035c2d382ab0de21b0c0a585f082ab2fcc61c802d0742287a024d0f90d4e2062005c049001504ee194907282672b7409040d7837616c2051c657147d024e29c80bd01250266012885d037e21048f786e7164900960df80990d92482401280170146393406b89f5037209ec59d40d7804a028c7268017037e48244ff80d7004a028c72681bf241206e45a140d7804a028c72681bf24120e742a88133035a2c9401280a31c9a005c0df920902aa035c0b9812081af00940518e4d01321a540df920901ae)))) (q (q (ReplayFast.packedGroup 6 0x4442918105122d016600f806d0056017404980591341024e17d815b1336268436686f10e86009442d905f037e024c3be81548127193c4cb8ba50d9625ea02ec05d121a195c4cd405d837e017401591ef012614ac0708370812700ac295839d00d9017600f89a0809f01fc378812e8057007c4d081bf0dc61b1c0158a19009e2b742ab9214809f01b41c9802b129a01b450c897b037e482442e8817073a37940df8ae91d7e47ba015c1bf00da199c0278093005604b42918128805701b40278093005a06b433382fd027a06fc904885d0fa21b8c015802d035a155c27f404f8266013c02cc925037e482442e87dd054a266c02e893a809f01b409981bf241221743e8804f124a01644b6404f8d8e1b8c0df9215241221743ee899b1276249438e9389009e43d425b863105b904ce03682ab05f606fc0ad814d05de266c4cb866d252221d2094c64f23dd046e485935f12450386036803f09461542036c0e11321017602e935a803f000400f806c8083005c020401f8002005c08d80010aa206b4251897b003e06fc1a9813282370e74000405980b2478a07dc5a9013a1dec08d80fb025105963da910509cd058e28c897a82b30abc9b8415590ea0c045be415385f64aec3a9414d8cce0bec15581bb04124c74635830e829728644bd410fa372156c3e48be709a500de08780fd0451007600e8036824b00740924147803a1ba209fc01d070504f600e8b9a827700741bc4135803a42ea098c01d0f4504b600e8cba825700749b34129803a2ec2090c01d09d9047e00e8a62823b00746014119803a0d6a089c01d2365041e00e9380820b00745c340f5803a454a077c01d211903a600e911081cf00746b440e5803a42da070c02510ba210c0df818e81bf2ba442040d589ba1d6c6f24097929a01842478c731b31024625980cf02e101ce272894c80d31f64433802480cb30e41d1816a80b306b42a8403b817e20ea018c5b7002a00443de847505fd0076018801d0d5e0dba018c01d0d861b143578031182a134200ec07300b200ec00e80690122038438480650e1a1b0c0e087cf0022094c8c486c10d8a28840f481dd18da31dc311809701da08f45de80ff18e1025e1e58c770bae1b1404a8f4918c6319c96f80df0ffe025c5de409180e61c24032870d0d8600ec03481c10f9e0044129918900b2175c00e86c10d8a328c5b78c571442039c6568623079625247a48ca7193a024496f80df0ffe2f0c04bc76726c9024603286c30d8a03b407f823d178501ce039819b007a1f82039c03b00d301a40398b6503ba30f2039c1e3122901a60328b6f1886076462b40598076019436186c10c3605b45c48cad03ba31da01dc0650d861b0401d861b02da366c5c48cad01d20194361870d0e120664072403ba86e016403485ed1712078c01d8c5080b301a42eb801d00ca32b46518b6f0bda17ac64c8cb100b22e8464882c1192a2fac136814700e6025a02cc06500761b0c38686c10e12016412b804080d300ec032809100d22dba04bcf49193902460f481e516ca00ee01e9452803b00ec048801d00ca07a4034c1e7188500ee048803b16f63d2421780968077007403483e50bfe50d401d8091012f2d940328b6f16aa08ac384870d04ae1b040fa890e807701a41f28b7706d6113404b809116ca01945b7803b07960074211843b16aa42c43b68769238a1fcc64f9413080e2e342eb862504fe1a32034c0d5003900ee00e85ff0d861ab43608068803b00ec00e809107e203ba04bc6af235d00ee36086c31712186c0b2801d81221b0c36086231712314467a801d129a01941ea81e319310076385870d0e021c2404b803b003a0db2077cc5100ca078c65640e983c63142073c06503c2077c5b740e58f9e0702070cb830d864624362801d22c62d6206ac6c30d8204d204bc6c30d8a0f9460a4091807a0194361870d0d8a1c240e0846d0fc20eb421d802080d317ec0b6406580ca01a4358925b0591019603286af012217b42684091839601a419a82850d82025c1a28355059e02446698c3717fa04f406a88f901d200948d888630f521edc7d481ea81ab1c2c38687010e1203d40778b890a820db2048c6c100ca1b0c3578090812f019436186c10d5e330c048c635026901a6358806904e60f82034d23100ca1b0c360858d053e2a94044806902ca25343a38135186e33bc13b8cc30bea0b5c1608cff01da334c5fe844b04da323a034c1650d821b0c4a68623026a33bc5c4830901c1019636186c10c36019202dc76b00b50196360899f132e1b0c360816d0d5a1b1400080650e124dfc68c8069176e33fc6cd8c770bc2337c1d786c500022edc67f85e119be024462881d907d22e22048c6c30d6d01a636280010d5a1c2403286af08ee373c968864680cb1b1400086c3037e1a2467f806519c2314403481b700ef2cf43368b4280d31b0c59c81bf19c206dc62840658d8a00040df868919fe265c0df8c8b0d8a0004361899b0cda18ac08e8b42804f16a40a5802510b6417c42e87d10d861bb40118c39004e06b40dd80e4804f16a40a5802d0ef6082c0ed401f9c9a0002003c29b1eb9000603280010b76009c012885d0a56041c0db8076800301a4013800700020ca415582cd1b364bbc3ba870704fe1222000c065004e007c00386cd0c420004012885d0fa214ac5a284131082) (q (ReplayFast.packedGroup 6 0x3be73f8251195e39ca06bc0a501ad038600082d30051032608080ff1c71025e019809681674f8400040658dba0002014c0010dba000405280650c3200a47b580b305361cc47ef81b70b6902ce0148065016600141fa82168167000401480651c4602cc063c023015502ce00080291ed6019430c8b171c46198c3449021036e003a055c0a5061d00a600080650c324624236803d00360664014409d962e0002032c001014a019498190a90e061c1c04e87e9007e09bc00080a500ca4c0c04e90a90e061c1c01f8f6b0fd246dc80d829b13c602cc030801713a900fe01f81c0813b005c00080650dba406c6c58251201217b40028095042d0196000901b197a03841d780ef1b16019480f90870106119c8548705013a02aca0f84ad018e0322077c0e1276601fc84340e388d21a42070d01b201209446c587e90002406c03682511b162c5c70093b3014a407c1bf8fdf00fa368c30e90210212174411581d7000a366c0a185e30f9a4cfc4fb40df802e2e6206cc0a50301001e05287cd000d035e100923081ab03e408640d380020024169930306b212c2065c0a50da6032a066d1b70001028e0518b8a8197060412a869c813f033c05f809e819304ec09a911a817b016426740bb9a9e353407c8d48816f1f3c0cc8b30816b016459040779eda09646ab405d9a3a39fc0328e82809b347474180771ce5010600a82b121c6066c938941e802f010400080170c2635f200bc0410002005c25086d90e061be45f680d28083005c05a87050a46017429d80410db217fc0268547036e1b9c2e0404d816a14dc02086db0e0a4cf40c080170dfa1284093805d0dce14ec29188950536151c3aa8f0d0e62278c976804c816b302c00080cb267a3e9499a83e7024902ae0559010814b1b6c000409381263cd47a180771a99024e052808701263542052cd49014a3ce2059ce011fbe08ac7b540aba03a13e477740a396f2024c5c0409d80b2058a023c3cb008d025e1f1894c81270f3c4a6408787a2253203bc3d7129901b61e9894c80d3183c4a6406587be2532030c4d71299017e288897a80bb14cc4bd4059895225ea027c0d70299010e375804e805b09f409040278fd2200a012cd771299007e2f68ab2800300044cf400f80ee2ce2000c001001e017c012400180022534308801f005a08644bd80d500850006007802500da0e5c0008663004e007c05580590fb2219c0df822680b302ec0fa402d804e07d40d6806d001e0094331801f000202ac02c802d044d016600780250cc6007c03680010156009c0fa81ad1382367c4d28dba8087003c0128663003e01b400080ab004e07d40d686090002089c42e8df11449009e0368393003e1b34310894d0c22003c03685a9004a198c00f917f073a06b400080ab081a089c4bd885d01aa1f440138a28807f1fa45e280f0804b009405a402d90ba1f440434025804a24340d98069010d009648681b3004a21743e882bb056e0a9c154869b0d4e219c3f8885b20be218c3db88290f8a06fc01682d9001e16a432f801f0c4a00fc0218423073a10343ab897b134224ec170828b11da49240f68305060e3014147822d134e1412021c90d0366009442e87d1056e1a8442f804314fa02dc4ae40438a9e003a01fc00f0cbe16a400f809d0a9a3d82016c0c9001d00ae4f9828b14e1007e036800f0b5e1bb40a4801f005a00ac755811d181100ae00f82a3004a21743e8802d035a0ada00fc3a10d9a003c00f802b008614e40e1865f0dda052461c803f00b203ec3bd852d027e006c6d4821100ba2f9c0a38bf322ee01ac21780ef26a210fa02ec2110a72070c32f86ed22ee01ac269815702620cca02cc5d10057010c29c8c390cbe16bc376917f01b20e3407b8233027e24d40e8891b02f6438421784cb22ee309421f836505ad007e007865f0dda05244a6802510ba20a461c81bf0b5e175c00f917f01b207cc29580e300560e3407b8233027e041c49a92630312074424d897b07f63b3c7ec8fb90a06098c66e402b812e046415f8060803f007c2e8802c803f003c61c801f00563dcc25385aa807f17ac0e8848c805714b4007801f0ba2003c2d7811312f6000432f86ed029225340df80fb0a5e0b3406a8301161e47f457b401f87160192007c01f0056003c036805d0aa206b402c80bd148600fc012885d0fa206fc251820f12f6149404991ef23c6028a02ec00f00da00fc007805d00da154400786ef00da28b4898812280bb25ec012885b20be00ac00f80b300ba0334012885d0fa2217c08d865702ba06cc10740cd95ae0162059c00f007e01b2007c05900da003c05980bd82b604e2059c059001e31ac15588d8801f00ac012885d0fa201b40df800f017a038c26c894d041e08d405982b5096a260c9168984801f0164012885d005614ac00f8a4301be01b442081af0cce1f4451291e3240206b406686d3059e003c80a852d0b560744164400f80b201b407a800e817b007c036802b00b2009442e8a430fa214ac07092ad124a478c9af81ad121a0e8405e800f113603d61678144817b02f4012885d102e169c08f852d224e03d2070c64f1081026600a815881274c1c420405d9216244448286cb12110166366801f005601b43a1805d0cce01640498099007e14aa04cc02510ba02644208535020a290a049c667005a06b4012885d1be2) (ReplayFast.packedGroup 6 0x1b40b440258006003c04480110002014c2e880a2801f000c000801100a616b400c80150e962be40d5820301c2028a001c043000200440298b130cca16b443f8199034202342c481cf01c201040828107001e031c001400f8a7204e2001c0431626199443f808d0b5a000c00880150002014c0cc81a10b12073c0708041020e03741608051003200945c2800f09a6144c02a80fd02a2035a02ac1470bde22ca012c4d100b20094039806111b9009659a8a37004a0c0c05440418d120334014805b00ee2cc405c8df9018a3694010822300c2279a001c0010022014c58986650006033402d8035014a0102001c0110002014c589866510fe0234082810702821c4c09c80d90005010e04e80010086073c160896b0215010e000801100a604242e880a302ce0382020c0010022014c00c8707020240ec99181110352041401a4021805209646bc400180020044020802100322be402187270591010e066809d0e5101060328001002200860838054800700843698002804302540104035822a032a009c25901f2361a000c001002a004400b8013013a041c06e803181fa226a009c01300fe006401883c90e51009606180248063005c0188539162500c600080171626122c08e4025946e207457b4013821a004a010c0bb04b2021c79b401380361c0c37c8707002603a407380e500fa043c0448d528027006c3838065021201fc03e801312361a3c03580f30691004e03d806680030284056807f004a006401890e700361c1c3818021079217d400a801115ce010c05380130baa2fb405a8041004a006403f80a10062439c1e4801b0e0602b405380010bea004c383802117da00d2009c7070e060084009403582320b32018c03100fe0064012810d079100c600c807f004a246c1e44025814e02bc050803100be009401a801a80bf00c40bd4035802e1c14381918516d22c4c0498440806300c4000872880630434000807f00fa02bc00b91850d22173c008801517462c4c050804300f60064080864b02ee42bc29c812900be00c401a405f8032004402f812a821b023400b91848003027400080d5820e0362051c10d01aa2232049c375007a17442e680a3002e019405993e7074e287c072819b00b2331401a810721960254049416984a236ba086c207021a094448940a5814a1912087c0a50ea5010e05280428003043c0004167844a00020a9c0a502a500de0528036805702940154031814a00c20b1c8cb0001057e052821a80df01bc000415da66a00020adc0a50521015e02b800082b302943e64157833a0002047c08f000105560528754829b029425c4149814a1a5a0a3c0a504510516052928482874c0c000413f814a1f7a09ec51d000104ee0528b0c827302940be4135814a295a099c0a5142104c60529350825f1e84000412d814a492a094c0a502bd049e0528aa4824b02949fc4123814a4fd208fc0a527ed0476990800082374f0c0004119814a447a089cac90001044605291d88217495c0004109a3720002083c2d30001041636b800082031cf400040ff814a298207dc0a5066503de052818281eb029453740e1814a0a7a06bc0a50309032605288b68153029445a408d8c260002045c61700010226052829a80bb1864000405ba1520002026c0a514d5011e0528a7a8007000c00b800100520b4c06d401b8db20002007c0e90035000e0018e5d001e011c68e804d03320774727404d809a32e4007404780ba0fd402640038002029400780e10442017402680291cfe1b5c25c82410006011c11d82251c722a940468d1d199e016a023c001001e00a40238d1d05a61e62023c00f01c20904001805d1cfe333c0458089008e03b406b80c881130294000805d009a1864007846d0c2e4fd47428d951c9e03841188e570326090400184b904421d7c3b087b90ed607f49bb8bdd0c4a1d7473b400f814a000402e804d01c2390c11080291cfe1b5c07a8e5d0972003c11d8225154a1d3c14f8d1d0006333c044805b8192011c02d8760801f39740db80a500020174026861727ea3a1405480e10c322cec00786630bce393c0ec85e11a3a0fbc73940a98002029402e804d09724a1407082210c2e186438b93f5036e3a1400786250cc6179c72781d91a3a0fbc0548e73255e17840b48e5681eb00041428e4301c2017402686170052078c0eb8d1d1c9e366c12682d317b50386052800100ba013430c829b1cba1d540e081b71c8502560528254809b0004741804d1d02025472e80e127c203d405282551c7103d60528312809b14fc741805d012a397402680f50ade03dc71c85751cfd03de05280951cba00a43359231021609c468e81e11c9d03d605280f50c0a02cc59583c307f2429c9fc85fa81eb00049f08b26812b077c0f481e51c9e347401c8e4280bb0004014805d1d0639fc04a8e7304a23474169871e81df17445cc4095814a017474180f11a3a03d40778017012a390c0f184b91cb903d600b800100ba3a0c2f68e4f0c2603c468e83730e42076472140f180020dcc1be807f195e184c00b83aa80bb17fc078805d1cba01349ea8d1d01ea00f40f38e4281eb005c60a40f19ce601b473f405d83d2077c68e85f31c9d01360528e83009a169c02e85f91c9e09d455281e11a390176052800927f20172004c00900010136000800927aa029402684b9210d))) (q (ReplayFast.packedGroup 6 0x5c29580050013005c4b680170da60052001c005000600644c840039136000c00b8009006625b2001c017001a000c33380091136011400d805701b6347c067800e8037005c00480db001e1b4c06c80951c76018401988ea8007005c48680050005006600c800e800300040064019800a08bc30288ae80271874006401181160032007c01712d90036002889b002e1d5c0598017001a03fc00784db0a56004407a81b723b9004607680950012004a007c04d001b005c00680b30a5600444b6816109b6003c2ca853f0179004e00b80d10a56011404f896c8023005c059852b001a1b8c57b80130022279c32d81b3001203448ee4013802e2bdc2958013012203440db8009164d004600b80b315ee14ac00680ed002203440228095013d005603481c680231944059801b00121be459391d5036e2cbc15d87d10fda004451b80951059004601182ab002205941068bf7244a007417a8066801b005c00a80b30a5603b40848b0f166a136c0b080bf013e1fb40228abb0012517c0f4800c802b0424023401380921a7c3508dd88023198c1068152801f058426d803b1f91003611e8e8680030414000400b802e000408380db0002003404582130016226a006c0010036040406a400b8002041c045800b0112005c0019455008a347c68a80330291002e00b808b011a0e94000800b020e19a406c8023011d002e5c28b5b16bd001e00081071135001608380008007036c11086d30006226c00280890516001c0e091451c7d001e0b18045274a3452002c89b00061b4c06d828b0442022406c81351c65000e06486d30442036c00181b305761f5c3cb8005008a034409a8102800b036400481c1026a38c2001c0db0da608840d982bb0faa211c001811302c602240e08e3f005631a40aa400385761f5c40d80ff006637740a54001800e001402d87070df2027400693e7001e000402181210d7a002c1634001802600040a181c100210006007800d27ce001c002805b0e0e1be403280cd002e02740ea861d0002000c852800b27350046009800d019a02740088019005100460a18089002203e47ed80371ecd004e007800500b61c1c3818065002a022c00981270072009a00acd5b0155004e0068007000a004c0a68c6f00f1004e00b805b0e060014383806501de02ac0a183a5000e0334401806301ee00d2007c431001b019400285ed0132001c02d87070df20274005813d010a32ba005cd9b04fa00b416180fb00b2507c8684007800a019404193dd26aa065a002c00b028a04dc041808100ca17fc04e80cd002e001c3718005001e0034021812f0d2210b49b9816f00ea09ac009802907d6225a009c09b0af6112c57b8b2b164e13a4855400d80160514041807b019a1c9401880292766007c006400f8016053c165400b801e002c03283ef112d002e007812f00162acc23680cd002e032c16487af15f1003e04e80cd00ca003c07887292765003e0328017001603bc559400b813a003a003c09d000e002c0218145029a022402d80230e06003c8c98f0a801f0b2c953812c80170274010800b02862d0c0db80df1ed9002e04e80cd000e04fc014814d0042048c0078b4b210e049448c4007813a001c032808b00b6040400b87070e06050c00a803f0081001e04e8b4b00ca002c012801300ba013c0038cbf06724dcc48c802f038a0a0452680e4800f004c02e8007004a002c042808100fa00f402d87030e0e092402580511662332c165405188da234a01ec01300ba0274012800500162acc8c4803d019a014c1c891630266045c08f816e807b033404e803c809f004c04e8025000a002c1f783eb26e600a4066803d966a15ec099816e8027004c012c00b04fe366c042807d013a03340e7805b0e061c1c01e8497004a00a40ac800f007222e201ec7070e06017405b8006804b02747f28fe10c3a2cd496e803c80170274005804f03aa356c0d280cd00b6019438180250b1205647f28fe11eba02c402e8b35007b005c0308da48017019400583f50027004c19c8021813a005c06680148027174430e400b953e2acc9b9800b013a1a2430180e30052004c01e805d038a001c0cd819f0cc63462005d373153e014402a802107d600a404e80cd166a15ec0058f208043008422d908680ab027400281dd019a0154844802880ab2cd42bd800b1a8d0146002805100e9014e04e80290276123c32080430c0604bc003804f000a01941f583f700ea2d2c028c0710bc23cf2003c09d038202c4003404f9b36356c598805a8087022c032401f80ca050c00980df003d01069b986531bf1004602d87070e0601940458143007e00449b985ed201500fe7f087e9007e3db412b8037836e0552018d37309f60ce2012c09d1b36030413f81a501d61c0c02d40198e5242942694015966a0184587401181f2021c6c6400f801a363404390872015003612c80f9210e361a005c2c905960aac098400380020044029801500064e4c00d815d26a60224381887f0019000e008801915f2000c0008053002a02341e4806f02ae0214041814d0016003c1668f0f0342010408380dd01ae014c018400f8006004400c8af900de0f24005808302ae000400a830102b64c3402780590dce034c295805301ba035c01b80fd093241e4064400b8236057a001c00f0112000c000801100a60094005873901f2) (q (ReplayFast.packedGroup 1 0x6000800d011a000e00189968003001400b8991000229f400440019322004c0008017001e002c529846f12da00342ff81951002001c0228096801f) (ReplayFast.packedGroup 0 0x80110005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40915 : (runProg 6 (evenMask 217) (s40915,get4 s40915 0) p40915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4109 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4110 u14 14) u56 56) u78 78) u120 120)
  have u5 := (R (R (R (R Z4111 u14 14) u56 56) u78 78) u120 120)
  have u69 := (R (R (R (R Z4112 u14 14) u56 56) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z4918 u14 14) u56 56) u78 78) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4949 u14 14) u56 56) u78 78) u90 90) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40915 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R Z7735 u28 28),(R u1 Z5 1)⟩,⟨(R Z1049 u5 5),Z5312,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1885,(R Z6232 u75 75),Z1885,Z1885⟩,⟨Z2668,(R Z6996 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5659,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,Z6468,Z2057,Z2057⟩,⟨Z2865,Z7164,Z2865,Z2865⟩⟩,⟨⟨Z564,(R (R Z4927 u14 14) u78 78),Z564,Z564⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,⟨(R u126 Z3200 126),(R Z7384 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5036 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1703 65),Z6012,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),(R Z6835 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3412,(R Z7568 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,(R Z7762 u28 28),(R u1 Z37 1)⟩,⟨Z1076,Z5545,Z1076,Z1076⟩,⟨(R Z1923 u69 69),Z6300,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7038 u75 75),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4771,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5693,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6512,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2944 57),(R (R Z7217 u28 28) u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R Z4974 u14 14) u78 78),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1588,Z5834,Z1588,Z1588⟩,⟨Z2347,Z6746,Z2347,Z2347⟩,⟨(R Z3232 u64 64),(R Z7434 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5055 u14 14) u56 56) u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1757 98),Z6058,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2512 57),Z6867,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3447,Z7599,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,Z7821,(R u20 Z158 20)⟩,⟨Z1114,Z5582,Z1114,Z1114⟩,⟨Z1974,Z6356,Z1974,Z1974⟩,⟨Z2758,Z7089,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4846 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),Z5716,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6560 u28 28),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7276 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4991 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R (R Z5860 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2403,Z6779,Z2403,Z2403⟩,⟨(R u126 Z3306 126),(R Z7479 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5257,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1797,Z6124,Z1797,Z1797⟩,⟨(R Z2582 u58 58),Z6890,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3524,Z7641,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z3861,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,⟨(R u7 Z1139 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6416,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2806 126),Z7126,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4867,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5750 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2258,Z6648,Z2258,Z2258⟩,⟨Z3124,Z7326,Z3124,Z3124⟩⟩,⟨⟨Z777,(R (R Z5011 u14 14) u78 78),Z777,Z777⟩,⟨Z1655,Z5968,Z1655,Z1655⟩,⟨Z2437,Z6804,Z2437,Z2437⟩,⟨Z3352,Z7516,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z980 20),Z5290,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1843,(R Z6176 u75 75),Z1843,Z1843⟩,⟨Z2632,Z6946,Z2632,Z2632⟩,⟨Z3608,(R (R Z7693 u28 28) u108 108),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7749 u28 28),(R u1 Z16 1)⟩,⟨Z1054,Z5519,Z1054,Z1054⟩,⟨(R Z1895 u5 5),Z6248,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u20 Z2675 20),(R Z7005 u108 108),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z334,(R (R Z4738 u14 14) u78 78),Z334,Z334⟩,⟨(R u20 Z1187 20),Z5668,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2069,Z6484,Z2069,Z2069⟩,⟨(R Z2872 u120 120),(R Z7179 u75 75),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z586,(R (R Z4932 u14 14) u78 78),Z586,Z586⟩,⟨Z1568,(R (R Z5783 u56 56) u120 120),Z1568,Z1568⟩,⟨Z2325,Z6725,Z2325,Z2325⟩,⟨(R u126 Z3204 126),(R Z7394 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z811,(R (R Z5040 u14 14) u78 78),Z811,Z811⟩,⟨(R u98 Z1741 98),Z6022,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2488,(R Z6842 u28 28),Z2488,Z2488⟩,⟨Z3422,Z7581,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7768 u28 28),(R u1 Z43 1)⟩,⟨Z1086,Z5550,Z1086,Z1086⟩,⟨Z1928,Z6316,Z1928,Z1928⟩,⟨Z2722,(R (R Z7049 u75 75) u108 108),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z366 71),Z4778,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5701,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6520 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7241 u75 75),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z641,(R (R Z4978 u14 14) u78 78),Z641,Z641⟩,⟨(R u91 Z1592 91),Z5842,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u62 Z2356 62),(R Z6751 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3247,(R (R Z7449 u28 28) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z856 65),Z5231,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1761 98),Z6076,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2538 121),Z6872,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,Z7618,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z178,Z3806,Z7830,Z178⟩,⟨Z1119,Z5586,Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6380,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2767,Z7096,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z431 65),Z4852,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5730,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R Z2185 u108 108),Z6576,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3020 57),(R (R Z7283 u75 75) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4996 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,(R (R Z5866 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2417,Z6786,Z2417,Z2417⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),Z6144,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2590,Z6895,Z2590,Z2590⟩,⟨Z3545,Z7654,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1146 7),Z5630,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6427,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),(R Z7134 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z4885,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨Z1485,Z5764,Z1485,Z1485⟩,⟨Z2262,Z6664,Z2262,Z2262⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7347,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5016 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R u107 Z2444 107),Z6812,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3372,(R Z7525 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z989 20),Z5296,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u98 Z1848 98),(R Z6188 u75 75),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2645,(R Z6961 u28 28),Z2645,Z2645⟩,⟨Z3613,(R Z7701 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z7754 u28 28),(R u65 Z22 65)⟩,⟨Z1062,Z5532,Z1062,Z1062⟩,⟨Z1902,Z6268,Z1902,Z1902⟩,⟨(R u20 Z2686 20),(R Z7023 u108 108),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4743 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1199 20),Z5683,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2078,(R Z6494 u28 28),Z2078,Z2078⟩,⟨(R Z2876 u120 120),(R Z7188 u75 75),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4936 u14 14) u78 78),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1579 u27 27),Z5788,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2332,Z6733,Z2332,Z2332⟩,⟨(R u126 Z3208 126),(R Z7407 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R (R Z5044 u14 14) u56 56) u78 78) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u98 Z1749 98),Z6030,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2501 u108 108),(R Z6847 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3752,Z7780,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1103,(R (R Z5563 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1954,Z6332,Z1954,Z1954⟩,⟨Z2732,Z7068,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z370 71),Z4815,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5706 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6530,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R (R Z7251 u28 28) u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z4983 u14 14) u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u91 Z1598 91),Z5849,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2377 126),(R Z6755 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3260 u123 123),(R Z7457 u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u26 Z869 26),Z5245,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z6878 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z7622,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3830,(R Z7837 u108 108),(R Z189 u67 67)⟩,⟨Z1125,Z5596,Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6394,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,(R Z7103 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R Z462 u14 14),Z4858,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1427 91),(R (R Z5740 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z6592,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7290 u75 75),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5001 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,Z5871,Z1644,Z1644⟩,⟨(R Z2427 u43 43),Z6791,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3323,(R Z7497 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u91 Z958 91),Z5271,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1825,Z6152,Z1825,Z1825⟩,⟨(R u98 Z2602 98),Z6899,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3564,Z7675,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R Z5644 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,(R Z6434 u108 108),Z2031,Z2031⟩,⟨Z2839,Z7143,Z2839,Z2839⟩⟩,⟨⟨Z548,Z4892,Z548,Z548⟩,⟨Z1496,Z5768,Z1496,Z1496⟩,⟨Z2295,Z6684,Z2295,Z2295⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7358 u28 28) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z791,(R (R Z5020 u14 14) u78 78),Z791,Z791⟩,⟨(R Z1680 u34 34),Z5988,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2458,Z6818,Z2458,Z2458⟩,⟨Z3378,(R Z7530 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z1024,Z5302,Z1024,Z1024⟩,⟨(R u98 Z1856 98),(R Z6200 u75 75),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2652,Z6976,Z2652,Z2652⟩,⟨Z3619,(R Z7719 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R Z7758 u28 28),(R u65 Z33 65)⟩,⟨(R Z1072 u69 69),Z5538,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1919 u69 69),Z6288,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2706,(R Z7027 u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4747 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),Z5689,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2082 u120 120),Z6506,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2940 57),(R Z7200 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R (R Z4969 u14 14) u78 78),Z599,Z599⟩,⟨Z1583,(R (R Z5829 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2342,Z6739,Z2342,Z2342⟩,⟨Z3228,(R Z7419 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5050 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1753 98),Z6046,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2505 u108 108),(R Z6852 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3441,(R (R Z7593 u28 28) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R Z7787 u108 108),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z5574 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u98 Z1962 98),Z6344,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2749,Z7077,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z392 1),Z4839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5712,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,(R Z6546 u28 28),Z2149,Z2149⟩,⟨(R u121 Z2961 121),(R (R Z7261 u75 75) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4987 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5854 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6765,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3293 126),Z7472,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u26 Z882 26),Z5251,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6114,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2556,Z6886,Z2556,Z2556⟩,⟨Z3517,(R Z7628 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3854,(R Z7850 u108 108),Z247⟩,⟨Z1129,Z5604,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6408,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),(R Z7114 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4863,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1447,(R (R Z5744 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2254,Z6632,Z2254,Z2254⟩,⟨(R (R Z3118 u108 108) u123 123),Z7305,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5006 u14 14) u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1651,Z5958,Z1651,Z1651⟩,⟨(R u107 Z2432 107),Z6799,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3333,(R Z7508 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z973 20),Z5276,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1835,Z6164,Z1835,Z1835⟩,⟨Z2619,Z6926,Z2619,Z2619⟩,⟨Z3570,(R Z7683 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3879,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5650 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z6448,Z2052,Z2052⟩,⟨(R Z2850 u56 56),Z7160,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z555,(R (R Z4901 u56 56) u120 120),Z555,Z555⟩,⟨(R u126 Z1530 126),Z5772,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,(R Z6700 u108 108),Z2310,Z2310⟩,⟨(R u126 Z3195 126),Z7367,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z803,(R (R Z5032 u14 14) u78 78),Z803,Z803⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6004,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2467,(R Z6829 u28 28),Z2467,Z2467⟩,⟨Z3385,Z7555,Z3385,Z3385⟩⟩,⟨⟨Z1038,Z5308,Z1038,Z1038⟩,⟨(R Z1869 u108 108),(R (R Z6220 u75 75) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2661 u123 123),Z6986,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3644,(R Z7723 u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R (R Z7737 u28 28) u108 108),(R u1 Z6 1)⟩,⟨Z1050,Z5513,Z1050,Z1050⟩,⟨Z1888,Z6236,Z1888,Z1888⟩,⟨Z2669,(R (R Z6997 u28 28) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),Z3886,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R (R Z5660 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2058,Z6472,Z2058,Z2058⟩,⟨Z2866,Z7165,Z2866,Z2866⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4929 u14 14) u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1557,(R (R Z5780 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2320,Z6713,Z2320,Z2320⟩,⟨(R u126 Z3201 126),Z7386,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5037 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1704 65),(R Z6014 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2480 u64 64),Z6837,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R (R Z7763 u28 28) u108 108),(R u1 Z38 1)⟩,⟨Z1077,Z5547,Z1077,Z1077⟩,⟨Z1924,Z6304,Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7043 u28 28) u75 75),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4772,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5695 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6514,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),(R Z7221 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R (R Z4975 u14 14) u78 78),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1589,(R (R Z5835 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2348,(R Z6748 u75 75),Z2348,Z2348⟩,⟨(R Z3233 u64 64),Z7438,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5056 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1758 98),Z6060,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u57 Z2518 57),Z6869,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3449,(R Z7601 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3776,(R Z7823 u108 108),(R u20 Z160 20)⟩,⟨Z1115,Z5583,Z1115,Z1115⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨Z2761,Z7090,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),Z4847,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1378 91),Z5725,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u98 Z2167 98),(R Z6562 u28 28),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7278 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4992 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R (R Z5861 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2404,Z6780,Z2404,Z2404⟩,⟨(R Z3315 u120 120),Z7481,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z913 u84 84),Z5258,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1799 107),Z6126,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6891 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3525,(R Z7646 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z289,Z3862,Z289,Z289⟩,⟨(R u7 Z1141 7),Z5615,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6422,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2807 126),(R Z7128 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4879,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1475,(R (R Z5751 u56 56) u120 120),Z1475,Z1475⟩,⟨Z2259,Z6652,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7328 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z778,(R (R Z5013 u14 14) u78 78),Z778,Z778⟩,⟨Z1656,Z5972,Z1656,Z1656⟩,⟨(R u107 Z2438 107),Z6807,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3353,(R Z7518 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z982 20),Z5292,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1844 u34 34),(R Z6178 u75 75),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2640,Z6953,Z2640,Z2640⟩,⟨Z3609,(R Z7695 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R (R Z7750 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z1056,Z5522,Z1056,Z1056⟩,⟨(R Z1897 u5 5),Z6252,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2680,Z7016,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4739 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R (R Z5669 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2071,Z6486,Z2071,Z2071⟩,⟨(R Z2873 u120 120),(R Z7182 u75 75),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z589,(R (R Z4933 u14 14) u78 78),Z589,Z589⟩,⟨(R Z1574 u27 27),Z5785,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2326,(R Z6727 u108 108),Z2326,Z2326⟩,⟨(R u126 Z3205 126),Z7398,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5041 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1743 98),Z6024,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2489,(R Z6843 u28 28),Z2489,Z2489⟩,⟨Z3424,Z7582,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7776,(R u65 Z62 65)⟩,⟨Z1088,Z5559,Z1088,Z1088⟩,⟨Z1933,Z6324,Z1933,Z1933⟩,⟨Z2723,Z7062,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4781 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5702 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6524,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2950 121),(R Z7242 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z644,(R (R Z4979 u14 14) u78 78),Z644,Z644⟩,⟨Z1594,(R (R Z5844 u56 56) u120 120),Z1594,Z1594⟩,⟨(R u62 Z2360 62),(R Z6752 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3257,(R Z7451 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z859,(R (R Z5232 u56 56) u120 120),Z859,Z859⟩,⟨(R u98 Z1762 98),Z6080,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 Z2541 121),Z6873,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,(R Z7619 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z182,Z3823,Z7832,Z182⟩,⟨Z1121,Z5588,Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2769,(R Z7097 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R Z436 u75 75),Z4853,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5731,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u107 Z2226 107),Z6580,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3029 57),(R Z7285 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4997 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5867 u56 56) u120 120),Z1640,Z1640⟩,⟨(R Z2423 u43 43),Z6787,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3320,(R Z7491 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z917,Z5266,Z917,Z917⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u98 Z2592 98),Z6896,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3546,Z7671,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z3868,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1148 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6428,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,(R Z7135 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z4886 u56 56) u120 120),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z1487,(R (R Z5765 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2264 u43 43),Z6672,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7349 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z783,(R (R Z5017 u14 14) u78 78),Z783,Z783⟩,⟨(R u1 Z1672 1),Z5980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),Z6813,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3373,(R Z7526 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5297,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1850,(R Z6190 u75 75),Z1850,Z1850⟩,⟨Z2646,Z6965,Z2646,Z2646⟩,⟨Z3614,Z7712,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R (R Z7755 u28 28) u108 108),(R u65 Z23 65)⟩,⟨Z1064,Z5535,Z1064,Z1064⟩,⟨Z1903,Z6271,Z1903,Z1903⟩,⟨Z2694,Z7024,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4744 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5684 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2079 u120 120),(R Z6496 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2877,(R (R Z7192 u28 28) u75 75),Z2877,Z2877⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z4966 u14 14) u78 78),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u91 Z1580 91),Z5819,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2334,Z6735,Z2334,Z2334⟩,⟨(R u126 Z3209 126),Z7409,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5045 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1750 98),Z6032,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2502 u108 108),Z6849,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,Z7782,(R u65 Z66 65)⟩,⟨Z1104,Z5564,Z1104,Z1104⟩,⟨(R u98 Z1955 98),(R Z6336 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2735,Z7071,Z2735,Z2735⟩⟩,⟨⟨Z386,(R (R Z4823 u56 56) u120 120),Z386,Z386⟩,⟨(R u121 Z1280 121),Z5707,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6532,Z2136,Z2136⟩,⟨(R u121 Z2958 121),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4984 u14 14) u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1603,(R (R Z5850 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u126 Z2380 126),(R Z6758 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3261,Z7458,Z3261,Z3261⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5247,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1777,Z6100,Z1777,Z1777⟩,⟨(R u121 Z2548 121),(R Z6879 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z7623 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3833,(R Z7838 u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨Z1126,Z5598,Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z7105,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z470,Z4860,Z470,Z470⟩,⟨(R u91 Z1430 91),Z5741,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6594,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7297 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5002 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R (R Z5872 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u107 Z2428 107),Z6793,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3325,Z7499,Z3325,Z3325⟩⟩,⟨⟨(R u91 Z961 91),Z5273,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1826,(R Z6154 u108 108),Z1826,Z1826⟩,⟨(R u98 Z2605 98),Z6900,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3566,Z7676,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5646,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,(R Z6436 u108 108),Z2032,Z2032⟩,⟨Z2842,Z7153,Z2842,Z2842⟩⟩,⟨⟨Z550,(R (R Z4895 u56 56) u120 120),Z550,Z550⟩,⟨Z1497,Z5769,Z1497,Z1497⟩,⟨Z2299,Z6688,Z2299,Z2299⟩,⟨(R u62 Z3181 62),(R Z7360 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z794,(R (R Z5029 u14 14) u78 78),Z794,Z794⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5992 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2459,(R Z6819 u28 28),Z2459,Z2459⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩,⟨⟨Z1025,(R (R Z5304 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u98 Z1857 98),(R Z6208 u75 75),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2655,(R Z6978 u108 108),Z2655,Z2655⟩,⟨Z3620,Z7720,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3713,(R (R Z7759 u28 28) u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5539 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1920 u69 69),Z6292,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7031 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4748 u14 14) u56 56) u78 78) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5690 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,Z6508,Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R Z7209 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z615,(R (R Z4971 u14 14) u78 78),Z615,Z615⟩,⟨(R u91 Z1584 91),Z5831,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2344,Z6742,Z2344,Z2344⟩,⟨Z3229,Z7421,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5051 u14 14) u56 56) u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1754 98),Z6048,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2506 u108 108),Z6863,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3759,Z7788,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1108,Z5577,Z1108,Z1108⟩,⟨(R u98 Z1963 98),Z6348,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2751,(R Z7078 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z398 1),Z4842,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5713,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z6548 u28 28),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u121 Z2962 121),(R Z7262 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4988 u14 14) u56 56) u78 78) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5856,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z6767,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3294 126),Z7474,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z897,Z5254,Z897,Z897⟩,⟨(R (R Z1791 u3 3) u43 43),Z6116,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,⟨Z3519,(R Z7633 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z3858,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R u7 Z1132 7),Z5606,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z6410 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z7122,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4864,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1461,Z5746,Z1461,Z1461⟩,⟨Z2255,Z6636,Z2255,Z2255⟩,⟨(R (R Z3120 u108 108) u123 123),Z7314,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z758,(R (R Z5008 u14 14) u78 78),Z758,Z758⟩,⟨Z1652,Z5960,Z1652,Z1652⟩,⟨(R u107 Z2433 107),Z6800,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z974 20),Z5287,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1836,Z6168,Z1836,Z1836⟩,⟨Z2620,(R Z6928 u108 108),Z2620,Z2620⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5651 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),Z6452,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2862,Z7161,Z2862,Z2862⟩⟩,⟨⟨Z557,(R (R Z4902 u56 56) u120 120),Z557,Z557⟩,⟨(R u126 Z1535 126),Z5773,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2313,Z6704,Z2313,Z2313⟩,⟨(R u126 Z3197 126),Z7377,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z804,(R (R (R (R Z5033 u14 14) u56 56) u78 78) u120 120),Z804,Z804⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6832,Z2472,Z2472⟩,⟨Z3386,Z7559,Z3386,Z3386⟩⟩,⟨⟨(R Z1044 u5 5),Z5309,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1871,(R Z6224 u75 75),Z1871,Z1871⟩,⟨(R Z2663 u123 123),(R Z6988 u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3645,Z7725,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z7739 u28 28),(R u1 Z7 1)⟩,⟨Z1051,Z5517,Z1051,Z1051⟩,⟨(R Z1893 u5 5),Z6240,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u20 Z2670 20),(R Z6999 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4734 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z5665,Z1182,Z1182⟩,⟨Z2061,Z6476,Z2061,Z2061⟩,⟨Z2868,Z7166,Z2868,Z2868⟩⟩,⟨⟨Z583,(R (R Z4930 u14 14) u78 78),Z583,Z583⟩,⟨Z1562,Z5781,Z1562,Z1562⟩,⟨Z2321,Z6717,Z2321,Z2321⟩,⟨(R u126 Z3202 126),(R Z7392 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z809,(R (R Z5038 u14 14) u78 78),Z809,Z809⟩,⟨(R u98 Z1739 98),(R Z6016 u108 108),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2482,(R Z6839 u28 28),Z2482,Z2482⟩,⟨Z3415,(R Z7574 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R (R Z7764 u28 28) u108 108),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5548 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1926,Z6308,Z1926,Z1926⟩,⟨Z2719,(R Z7044 u75 75),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4774,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5696,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2117 121),Z6516,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z7232 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z625 u5 5),(R (R (R (R Z4976 u14 14) u56 56) u78 78) u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u91 Z1590 91),(R (R Z5836 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2351 62),(R Z6749 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3234 u64 64),Z7442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z5222,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1759 98),(R Z6064 u28 28),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u57 Z2521 57),(R Z6870 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3469,Z7612,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3778,Z7825,(R u20 Z161 20)⟩,⟨Z1116,(R (R Z5584 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6360,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2764,(R Z7091 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),Z4848,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5727,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u98 Z2171 98),(R Z6564 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7279 u75 75) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4994 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5863 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2409,Z6782,Z2409,Z2409⟩,⟨Z3317,(R Z7484 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5260,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z6132 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2585 u34 34) u58 58),Z6892,(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3528,(R (R Z7648 u28 28) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z3863,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1143 7),Z5625,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6424,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),(R Z7131 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4883,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1476,Z5761,Z1476,Z1476⟩,⟨Z2260,Z6656,Z2260,Z2260⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7337,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5014 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1657,Z5974,Z1657,Z1657⟩,⟨(R u107 Z2439 107),(R Z6808 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3355,Z7520,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z983 20),Z5294,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u98 Z1845 98),(R Z6180 u75 75),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2642,(R Z6955 u108 108),Z2642,Z2642⟩,⟨Z3610,(R Z7696 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3690,(R Z7752 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1058,Z5524,Z1058,Z1058⟩,⟨Z1899,(R Z6256 u28 28),Z1899,Z1899⟩,⟨(R u20 Z2681 20),Z7020,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4740 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1194 20),Z5670,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2074,Z6488,Z2074,Z2074⟩,⟨(R Z2874 u120 120),(R (R Z7184 u75 75) u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z593 u75 75),(R (R (R (R Z4934 u14 14) u56 56) u78 78) u120 120),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1577,(R (R Z5786 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2328,Z6729,Z2328,Z2328⟩,⟨(R u126 Z3206 126),Z7400,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5042 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1744 98),Z6026,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2495,(R (R Z6844 u28 28) u108 108),Z2495,Z2495⟩,⟨Z3425,(R Z7584 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z7777,(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),Z5561,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1934,Z6326,Z1934,Z1934⟩,⟨Z2726,(R Z7064 u108 108),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z368 71),Z4782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5704,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6526,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2951 121),(R (R Z7244 u75 75) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z4980 u14 14) u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1595,Z5846,Z1595,Z1595⟩,⟨(R u62 Z2362 62),(R Z6753 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3258 u123 123),Z7455,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z864,Z5241,Z864,Z864⟩,⟨(R u98 Z1763 98),Z6084,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2542 121),(R Z6874 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3475,Z7620,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z185,Z3824,Z7834,Z185⟩,⟨Z1123,Z5591,Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6384,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2770,Z7101,Z2770,Z2770⟩⟩,⟨⟨Z440,(R (R Z4856 u56 56) u120 120),Z440,Z440⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5734,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6584,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3071,(R (R Z7287 u75 75) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4999 u14 14) u56 56) u78 78) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R (R Z5869 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2425,Z6788,Z2425,Z2425⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z5267,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1823,Z6148,Z1823,Z1823⟩,⟨(R u98 Z2596 98),(R Z6897 u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3550,Z7673,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3873,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1149 7),Z5636,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,Z6430,Z2024,Z2024⟩,⟨Z2836,(R Z7136 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R Z2265 u43 43),Z6680,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z784 u14 14),(R (R (R (R Z5018 u14 14) u56 56) u78 78) u120 120),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u1 Z1677 1),Z5984,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2451,(R Z6814 u108 108),Z2451,Z2451⟩,⟨Z3375,(R (R Z7527 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5300 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1851,(R Z6192 u75 75),Z1851,Z1851⟩,⟨Z2649,(R Z6967 u108 108),Z2649,Z2649⟩,⟨Z3615,Z7716,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7756 u28 28),(R u65 Z31 65)⟩,⟨Z1067,Z5536,Z1067,Z1067⟩,⟨Z1905,Z6272,Z1905,Z1905⟩,⟨Z2695,Z7025,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4745 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z5686,Z1210,Z1210⟩,⟨(R Z2080 u120 120),Z6498,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2938 57),(R Z7196 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z4967 u14 14) u78 78),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1581,Z5822,Z1581,Z1581⟩,⟨Z2336,Z6737,Z2336,Z2336⟩,⟨(R u126 Z3210 126),(R Z7413 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5046 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u98 Z1751 98),Z6040,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2503 u108 108),Z6850,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3433,(R Z7591 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7783 u108 108),(R u65 Z67 65)⟩,⟨Z1105,Z5565,Z1105,Z1105⟩,⟨(R u98 Z1957 98),Z6340,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2738,(R Z7072 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z387,Z4831,Z387,Z387⟩,⟨(R u26 Z1296 26),Z5709,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2140,(R Z6536 u28 28),Z2140,Z2140⟩,⟨(R u121 Z2959 121),(R (R Z7255 u28 28) u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4985 u14 14) u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1606,(R (R Z5851 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2382 126),(R (R Z6760 u75 75) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3263 u123 123),Z7469,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u20 Z877 20),Z5248,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6108,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u121 Z2550 121),(R Z6884 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z7625,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3835,(R Z7839 u108 108),(R (R Z191 u67 67) u84 84)⟩,⟨Z1127,Z5601,Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z6404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),Z7112,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z481,Z4861,Z481,Z481⟩,⟨Z1439,Z5742,Z1439,Z1439⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z6596,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7301,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5004 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z5954,Z1649,Z1649⟩,⟨Z2429,Z6795,Z2429,Z2429⟩,⟨Z3326,(R Z7502 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5274 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1827,Z6162,Z1827,Z1827⟩,⟨Z2608,(R Z6911 u75 75),Z2608,Z2608⟩,⟨Z3568,Z7677,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3877,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z5647 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z6440,Z2035,Z2035⟩,⟨Z2843,Z7156,Z2843,Z2843⟩⟩,⟨⟨Z551,Z4897,Z551,Z551⟩,⟨Z1498,Z5770,Z1498,Z1498⟩,⟨Z2304,(R Z6694 u108 108),Z2304,Z2304⟩,⟨(R u62 Z3191 62),Z7364,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z801,(R (R Z5030 u14 14) u78 78),Z801,Z801⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5996,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2461,Z6823,Z2461,Z2461⟩,⟨Z3382,Z7552,Z3382,Z3382⟩⟩,⟨⟨Z1028,Z5306,Z1028,Z1028⟩,⟨(R u98 Z1860 98),(R Z6212 u75 75),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2658,Z6980,Z2658,Z2658⟩,⟨Z3627,Z7721,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,(R Z7760 u28 28),Z35⟩,⟨(R Z1074 u69 69),Z5541,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1921 u69 69),Z6294,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7032 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4749 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5691,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6510,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),(R (R Z7211 u75 75) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z618,(R (R Z4972 u14 14) u78 78),Z618,Z618⟩,⟨(R u91 Z1585 91),(R (R Z5832 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2345,Z6743,Z2345,Z2345⟩,⟨Z3230,Z7428,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5053 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1755 98),Z6052,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,⟨Z3445,(R Z7595 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3760,(R Z7791 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1110,(R (R Z5578 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨Z2755,Z7080,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z404 1),Z4843,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1368 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2159 u58 58),(R Z6552 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2963 121),(R Z7263 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4989 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5857 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2396 u78 78),Z6773,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨(R u126 Z3302 126),(R Z7475 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z909,(R (R Z5255 u56 56) u120 120),Z909,Z909⟩,⟨(R u107 Z1793 107),Z6118,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2567,Z6888,Z2567,Z2567⟩,⟨Z3521,Z7637,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3859,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u7 Z1135 7),Z5610,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z6411 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),Z7123,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4865 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1464,(R (R Z5747 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2256,Z6644,Z2256,Z2256⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7316 u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z768,(R (R (R (R Z5009 u14 14) u56 56) u78 78) u120 120),Z768,Z768⟩,⟨Z1653,(R Z5962 u75 75),Z1653,Z1653⟩,⟨(R u107 Z2434 107),Z6801,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3341,(R Z7512 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z976 20),Z5288,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1837,(R Z6172 u75 75),Z1837,Z1837⟩,⟨Z2623,Z6940,Z2623,Z2623⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5653,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),(R Z6456 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2863,Z7162,Z2863,Z2863⟩⟩,⟨⟨Z559,(R (R Z4925 u14 14) u78 78),Z559,Z559⟩,⟨(R u126 Z1541 126),(R (R Z5776 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2316,Z6708,Z2316,Z2316⟩,⟨(R u126 Z3198 126),Z7381,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5034 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1700 65),Z6007,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),Z6833,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3388,(R Z7561 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z1046 u5 5),(R (R Z5310 u56 56) u120 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1876,(R Z6226 u75 75),Z1876,Z1876⟩,⟨(R Z2665 u123 123),Z6990,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3647,(R Z7727 u108 108),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z7748 u28 28),(R u1 Z15 1)⟩,⟨Z1053,(R (R Z5518 u56 56) u120 120),Z1053,Z1053⟩,⟨(R Z1894 u5 5),Z6244,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2674,Z7003,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4737 u14 14) u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1184,Z5666,Z1184,Z1184⟩,⟨Z2067,(R Z6480 u108 108),Z2067,Z2067⟩,⟨Z2869,(R Z7168 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z584,(R (R Z4931 u14 14) u78 78),Z584,Z584⟩,⟨Z1563,Z5782,Z1563,Z1563⟩,⟨Z2323,Z6718,Z2323,Z2323⟩,⟨(R u126 Z3203 126),(R Z7393 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R (R Z5039 u14 14) u56 56) u78 78) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u98 Z1740 98),Z6020,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2484,(R Z6841 u28 28),Z2484,Z2484⟩,⟨Z3420,(R Z7578 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7765 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z1082,Z5549,Z1082,Z1082⟩,⟨Z1927,(R Z6312 u28 28),Z1927,Z1927⟩,⟨Z2720,(R Z7047 u75 75),Z2720,Z2720⟩⟩,⟨⟨(R u71 Z365 71),Z4777,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5699 u56 56) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2119 121),(R Z6518 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R (R Z7234 u75 75) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,(R (R Z4977 u14 14) u78 78),Z637,Z637⟩,⟨(R u91 Z1591 91),(R (R Z5840 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2354 62),(R Z6750 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3246,(R Z7447 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z854 65),Z5227,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1760 98),Z6068,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2535 121),Z6871,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,Z7616,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3780,(R Z7828 u108 108),(R Z163 u3 3)⟩,⟨Z1118,(R (R Z5585 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R Z6364 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2766,Z7093,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z430 65),Z4849,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5728,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u98 Z2180 98),(R Z6568 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u57 Z3019 57),(R Z7281 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4995 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5865,Z1638,Z1638⟩,⟨Z2415,(R Z6783 u28 28),Z2415,Z2415⟩,⟨Z3318,Z7488,Z3318,Z3318⟩⟩,⟨⟨(R Z915 u90 90),Z5261,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1808 107),Z6136,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u98 Z2589 98),Z6894,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3531,(R Z7650 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3864,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6426,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),(R (R Z7133 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),Z4884,(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨Z1484,Z5763,Z1484,Z1484⟩,⟨Z2261,(R Z6660 u108 108),Z2261,Z2261⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7339 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5015 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R u107 Z2440 107),Z6811,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3359,(R Z7524 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z5295 u56 56) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u98 Z1847 98),(R Z6184 u75 75),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2643,Z6957,Z2643,Z2643⟩,⟨Z3611,Z7699,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7753 u28 28),(R u65 Z21 65)⟩,⟨Z1060,Z5525,Z1060,Z1060⟩,⟨Z1900,Z6260,Z1900,Z1900⟩,⟨(R u20 Z2682 20),Z7022,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4741 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,Z5671,Z1196,Z1196⟩,⟨(R Z2077 u120 120),Z6492,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2875 u120 120),(R Z7185 u75 75),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z4935 u14 14) u78 78),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R Z1578 u27 27),(R (R Z5787 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2330,(R Z6731 u75 75),Z2330,Z2330⟩,⟨(R u126 Z3207 126),Z7405,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5043 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u98 Z1746 98),Z6028,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2500,(R Z6846 u28 28),Z2500,Z2500⟩,⟨Z3427,Z7586,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R Z7778 u108 108),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),Z5562,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z1951 98),Z6328,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2729,Z7066,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z369 71),Z4814,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5705 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z6528,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z7246 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4981 u14 14) u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u91 Z1597 91),(R (R Z5847 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u62 Z2365 62),(R (R Z6754 u28 28) u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3259 u123 123),Z7456,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5244 u56 56) u120 120),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u98 Z1764 98),Z6092,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2544 121),Z6876,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z7621,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3825,Z7835,(R (R Z188 u67 67) u84 84)⟩,⟨Z1124,(R (R Z5595 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6392,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2771,Z7102,Z2771,Z2771⟩⟩,⟨⟨(R u26 Z456 26),Z4857,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u91 Z1426 91),Z5737,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6588 u108 108),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7288 u75 75) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5000 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R (R Z5870 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2426 u43 43),(R Z6789 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3322,Z7495,Z3322,Z3322⟩⟩,⟨⟨(R u91 Z954 91),Z5270,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1824,Z6150,Z1824,Z1824⟩,⟨(R u98 Z2598 98),Z6898,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3563,(R Z7674 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3874,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5640 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨Z2838,(R Z7141 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z547,(R (R Z4891 u56 56) u120 120),Z547,Z547⟩,⟨Z1495,Z5767,Z1495,Z1495⟩,⟨(R Z2267 u43 43),Z6682,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z790,(R (R Z5019 u14 14) u78 78),Z790,Z790⟩,⟨(R u1 Z1678 1),Z5986,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2454,Z6816,Z2454,Z2454⟩,⟨Z3376,(R Z7529 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1854,(R (R Z6196 u28 28) u75 75),Z1854,Z1854⟩,⟨Z2651,Z6969,Z2651,Z2651⟩,⟨Z3616,Z7718,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7757 u28 28),(R u65 Z32 65)⟩,⟨(R Z1070 u69 69),Z5537,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1911,Z6276,Z1911,Z1911⟩,⟨Z2700,Z7026,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4746 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z5687,Z1222,Z1222⟩,⟨(R Z2081 u120 120),Z6500,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2939 57),(R (R Z7198 u75 75) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4968 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1582,Z5828,Z1582,Z1582⟩,⟨Z2339,(R Z6738 u28 28),Z2339,Z2339⟩,⟨Z3211,Z7417,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z5048 u14 14) u56 56) u78 78) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1752 98),Z6044,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2504,Z6851,Z2504,Z2504⟩,⟨Z3437,(R Z7592 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3756,Z7785,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1106,(R (R Z5569 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u98 Z1961 98),Z6342,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2740,Z7076,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4835 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5710,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2143,(R Z6544 u28 28),Z2143,Z2143⟩,⟨(R u121 Z2960 121),(R Z7259 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z705,(R (R Z4986 u14 14) u78 78),Z705,Z705⟩,⟨Z1614,Z5852,Z1614,Z1614⟩,⟨(R u126 Z2386 126),(R Z6762 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3291 126),(R Z7470 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5250,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1788 u3 3),Z6112,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3512,(R Z7627 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3840,(R Z7844 u108 108),(R (R Z192 u67 67) u84 84)⟩,⟨Z1128,Z5603,Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),Z7113,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4862,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5743,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2253,Z6600,Z2253,Z2253⟩,⟨Z3115,(R Z7303 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5005 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1650,Z5956,Z1650,Z1650⟩,⟨Z2430,(R Z6796 u28 28),Z2430,Z2430⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z971 20),Z5275,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1828,Z6163,Z1828,Z1828⟩,⟨Z2613,(R (R Z6913 u75 75) u108 108),Z2613,Z2613⟩,⟨Z3569,(R Z7682 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5648,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6442,Z2041,Z2041⟩,⟨(R Z2848 u56 56),Z7158,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z553,(R (R Z4898 u56 56) u120 120),Z553,Z553⟩,⟨Z1499,(R (R Z5771 u56 56) u120 120),Z1499,Z1499⟩,⟨Z2308,(R Z6696 u108 108),Z2308,Z2308⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7366 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z802,(R (R Z5031 u14 14) u78 78),Z802,Z802⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6002,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2463,(R Z6825 u108 108),Z2463,Z2463⟩,⟨Z3384,(R Z7553 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z1032,(R (R Z5307 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1863,(R Z6216 u75 75),Z1863,Z1863⟩,⟨(R Z2660 u123 123),(R Z6982 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3642,Z7722,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3725,(R Z7761 u28 28),(R u1 Z36 1)⟩,⟨(R Z1075 u69 69),Z5544,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1922 u69 69),Z6296,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2716 u84 84),(R Z7033 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4750 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5692,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z6511,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2943 57),(R Z7213 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R (R Z4973 u14 14) u78 78),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨(R u91 Z1586 91),Z5833,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2346,(R Z6744 u108 108),Z2346,Z2346⟩,⟨Z3231,(R Z7430 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5054 u14 14) u56 56) u78 78) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1756 98),Z6056,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u57 Z2509 57),(R Z6865 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7792 u108 108),Z141⟩,⟨Z1113,(R (R Z5581 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1966,Z6352,Z1966,Z1966⟩,⟨Z2757,Z7084,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z405 1),Z4845,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1369 91),Z5715,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2161 u34 34) u58 58),(R (R Z6556 u28 28) u108 108),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7272 u75 75),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4990 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,Z5858,Z1633,Z1633⟩,⟨Z2401,(R Z6775 u108 108),Z2401,Z2401⟩,⟨(R u126 Z3303 126),Z7477,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5256,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),Z6120,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2581 u34 34) u58 58),Z6889,(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3522,(R Z7639 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3860,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1137 7),Z5611,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z6412 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2803 126),(R Z7124 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4866,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z5748,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2257,Z6646,Z2257,Z2257⟩,⟨(R Z3123 u108 108),(R Z7322 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z775,(R (R Z5010 u14 14) u78 78),Z775,Z775⟩,⟨Z1654,(R Z5964 u75 75),Z1654,Z1654⟩,⟨Z2435,(R Z6802 u108 108),Z2435,Z2435⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z5289 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1838,(R Z6174 u75 75),Z1838,Z1838⟩,⟨Z2630,(R Z6942 u108 108),Z2630,Z2630⟩,⟨Z3593,(R Z7692 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3882,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5656,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),Z6460,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2864,(R Z7163 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z561,(R (R Z4926 u14 14) u78 78),Z561,Z561⟩,⟨(R (R Z1547 u78 78) u90 90),Z5777,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2318,Z6710,Z2318,Z2318⟩,⟨(R u126 Z3199 126),Z7383,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5035 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1701 65),Z6008,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z6834,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3390,(R Z7562 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z1047 u5 5),(R (R Z5311 u56 56) u120 120),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1879,(R Z6228 u75 75),Z1879,Z1879⟩,⟨Z2666,(R Z6995 u28 28),Z2666,Z2666⟩,⟨Z3651,(R Z7728 u108 108),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40915 ok40915)
