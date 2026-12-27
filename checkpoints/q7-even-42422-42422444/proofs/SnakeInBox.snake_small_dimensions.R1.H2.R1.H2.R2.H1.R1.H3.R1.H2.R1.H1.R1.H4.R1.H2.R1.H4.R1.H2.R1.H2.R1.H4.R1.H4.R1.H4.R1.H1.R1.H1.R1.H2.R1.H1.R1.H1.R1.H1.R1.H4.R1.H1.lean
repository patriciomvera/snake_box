import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36558 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 1333122667527847944) (lf 1026906483659014172) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 990904631520952460) (lf 15704342612) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121032805) (lf 7010555464011580047382) (lf 8121032805) (lf 8121032805))) (node (node (lf 80999653353768227677749252) (lf 1053936877918584839) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 11543412780) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 792716006044074006) (lf 122609976631495) (lf 122609976631495)) (node (lf 1076488969238724782) (lf 7969903254934091546656) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 30238247673875) (lf 15436144742) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033730115) (lf 963875879145603136) (lf 5033730115) (lf 5033730115)) (node (lf 6241869853) (lf 747672307484622856) (lf 6241869853) (lf 6241869853)) (node (lf 17249018073) (lf 8560145025396877279270) (lf 17249018073) (lf 17249018073))) (node (node (lf 14966579355) (lf 131948912214040) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 126457259802696) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 8560289124092278980616) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 8781541999571487998020) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 131955757547606) (lf 16040845519) (lf 16040845519)) (node (lf 1117024664621465828) (lf 8560181045397803286550) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7527046286980775231620) (lf 963875882433953856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503480342) (lf 8634103141776224976940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769431) (lf 1071953476190060592) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753663541480) (lf 1044926379994693668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 48930482233367) (lf 1026906483658555416) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021443) (lf 8855446067257749012544) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034767) (lf 747672310303211528) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249018049) (lf 8560262118987189125158) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454623) (lf 1080989262411497496) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107668906183) (lf 8634058123372137234508) (lf 128107668906183) (lf 128107668906183)) (node (lf 127558718603460) (lf 8560009903114404757516) (lf 127558718603460) (lf 127558718603460)) (node (lf 3178821) (lf 8781623065464292442182) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 8412580083304722071596) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 8855473106447699329120) (lf 6107619411) (lf 6107619411)) (node (lf 130857655943338) (lf 1044919782925271066) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 1026932874287022156) (lf 1695919) (lf 1695919)) (node (lf 1556634) (lf 8486403093894271664182) (lf 1556634) (lf 1556634)) (node (lf 123709622509769) (lf 5903633718300100444168) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023651) (lf 972881979022753828) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 100061195714584) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 918844288368394372) (lf 8265060189303468556360) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1004422578034032798) (lf 8781442887394336833544) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293453) (lf 8781505959779352690736) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8855491109851092566092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 8560081960708442816524) (lf 131407277777095) (lf 131407277777095)) (lf 3490125))) (node (node (node (lf 900799099506311300) (lf 123154362794008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 8043699245025388494892) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 8855491124144743727206) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856929839) (lf 792721500716531744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 1117010364392734806) (lf 10805715081) (lf 10805715081)) (node (lf 35738356162593) (lf 125356540198966) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350171) (lf 7453178234893030866952) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130743) (lf 127550328799268) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 1026930672914726936) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 117661166649416) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564942040) (lf 891787498379329544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 8781695110963702595632) (lf 3391773) (lf 3391773))) (node (node (lf 1035923583015338118) (lf 900805693018800156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 1117012562409111636) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 7010483406417541988374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1116978477548601372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 9150566962934502342742) (lf 6376005711) (lf 6376005711)) (node (lf 8121032777) (lf 7231979443291280621590) (lf 8121032777) (lf 8121032777))) (node (node (lf 112709673787525) (lf 11543085063) (lf 112709673787525) (lf 112709673787525)) (node (lf 1080961229026328720) (lf 117659287601196) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 972865488697360416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856716849) (lf 1071944679627030560) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 15704342539) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 1053947873035190336) (lf 13356277955) (lf 13356277955)) (node (lf 6241820749) (lf 891787497707962376) (lf 6241820749) (lf 6241820749)) (node (lf 1007707) (lf 891803991053746214) (lf 1007707) (lf 1007707))) (node (node (lf 8191210140627843104918) (lf 1026938369496236056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745221) (lf 131954818023496) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 6124994649384040972300) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 1044942872669454404) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 9150620974244193681436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 123159932829786) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117024664621449416) (lf 1044917583902015510) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1187975) (lf 109960223162440) (lf 1187975) (lf 1187975)) (node (lf 12282290327) (lf 8855473077860397006892) (lf 12282290327) (lf 12282290327)) (node (lf 66526426882073) (lf 972885279906660420) (lf 66526426882073) (lf 66526426882073)) (node (lf 140753663492272) (lf 972870983906312228) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 1261056275853262856) (lf 864785690750451736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 55531042086981) (lf 9150611986836148224064) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913148743045081579550) (lf 8781397851398063046664) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1157561459784024256) (lf 8781695105466144456742) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 123708011454609) (lf 15435874328) (lf 123708011454609) (lf 123708011454609)) (node (lf 119310502109321) (lf 8634085144969901506636) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029942616135) (lf 972854491231846412) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 999910174259544138) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 9150449846254446313516) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 9150666047623862812768) (lf 14430134419) (lf 14430134419)) (node (lf 7315742821) (lf 855771894291660832) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 117656804573268) (lf 2214731789) (lf 2214731789)) (node (lf 4362575901) (lf 9150503894947532996662) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570696) (lf 7010438362724686807048) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 991349) (lf 909834881834975268) (lf 991349) (lf 991349))) (node (node (lf 10478164998020239958042) (lf 105558753935384) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 53332689952801) (lf 7969849198544423469064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 891809488611885104) (lf 3244303) (lf 3244303))) (node (node (lf 6778298403) (lf 9150359765465805717532) (lf 6778298403) (lf 6778298403)) (node (lf 120410282221763) (lf 131955086458956) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608413863) (lf 8560145011103226118156) (lf 128108608413863) (lf 128108608413863)) (lf 3342673))) (node (node (node (lf 109960827576452) (lf 1105944) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362477613) (lf 8633995055385167888428) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 136354877866086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090855) (lf 8781442900588476366880) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3422740499) (lf 14630838362) (lf 3422740499) (lf 3422740499)) (node (lf 1441187619047604256) (lf 9150666024534118629430) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066907) (lf 720650709586149384) (lf 122610245066907) (lf 122610245066907)) (node (lf 1117028512710705334) (lf 1044957166320730148) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612447) (lf 13422362648) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489772093574) (lf 8486511190180933402696) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1153045214564909216) (lf 8781541966586139164680) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178785) (lf 8560172060188781084734) (lf 3178785) (lf 3178785))) (node (node (lf 3288653861) (lf 8486403079600620503068) (lf 3288653861) (lf 3288653861)) (node (lf 44535388872717) (lf 1080987063388209236) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 747680004066017302) (lf 66527500755045) (lf 66527500755045)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 117658213859356) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 123159664394326) (lf 7449731147) (lf 7449731147)) (node (lf 136905372803303) (lf 8560145016600784257046) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 100064618512438) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405331) (lf 9150566939844758159404) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 91267720151078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488510992464) (lf 8560289137286418513952) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145171) (lf 16643981323) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 8265105220901695832128) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 999873890375467016) (lf 14832853197) (lf 14832853197)) (node (lf 893021) (lf 8781541983078813581350) (lf 893021) (lf 893021))) (node (node (lf 53330676293661) (lf 1117012562409111576) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 1053954470104957004) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678076773038304280644) (lf 8559964867118130970636) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 8560199086184591867974) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3473779) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 9150666010240467468316) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 8855491117547673960538) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 109412288176133265261609002) (lf 8781695096670051434518) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302667) (lf 1035937874518523976) (lf 1302667) (lf 1302667)) (node (lf 1107989974220062870) (lf 9150638997438796218412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426865737) (lf 630578717038575624) (lf 66526426865737) (lf 66526426865737)) (node (lf 974947) (lf 909823886718533668) (lf 974947) (lf 974947))) (node (node (lf 10404098780955983101962) (lf 963864884028997656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 112713432342723) (lf 8855491103254022799424) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025162959) (lf 7010555456314998652936) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 7231979454286396899370) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079184) (lf 1117024657037197336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972888033719779464) (lf 8634103159368411021388) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61029808136231) (lf 7231871351402665394188) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 1044953867785797712) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 7896107278036934131756) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 9150621013826612281444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194637) (lf 1044923081459793952) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473609) (lf 136348502523988) (lf 3288473609) (lf 3288473609)) (node (lf 1432179319744348190) (lf 12214501430) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1117015867454570696) (lf 7969669054559328321544) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147495) (lf 108857020432420) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 1053947873035026456) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 1026930672914825288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944727638820388896) (lf 7305793433487435923464) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162391) (lf 972874282441506864) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1053959967663112276) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726941383) (lf 8560262104693537964044) (lf 135805726941383) (lf 135805726941383)) (lf 3473749))) (node (node (node (lf 352267) (lf 85770967351324) (lf 352267) (lf 352267)) (node (lf 7583834161) (lf 963864884029325356) (lf 7583834161) (lf 7583834161)) (node (lf 119311441748167) (lf 136355548954736) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192058031) (lf 882793493264105504) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1728659) (lf 15033171975) (lf 1728659) (lf 1728659)) (node (lf 17248559295) (lf 7896107289032050409536) (lf 17248559295) (lf 17248559295)) (node (lf 999920078253867162) (lf 7231844327605877866504) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1693419988264583256) (lf 792724799251415078) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375596055) (lf 1080976068271767576) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 8486529204579442917448) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181475939) (lf 8560199052099731406856) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 972881979022901310) (lf 3260711) (lf 3260711))) (node (node (lf 7046832167) (lf 8265060165114212745244) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939109294114897932) (lf 1080989262411497556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161895) (lf 972859988789985302) (lf 7584161895) (lf 7584161895)) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 119857237147676) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 126458199326806) (lf 14966972619) (lf 14966972619)) (node (lf 132506789388489) (lf 8781532967083465801750) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6346382602072256233604) (lf 12214919222) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65425170161687) (lf 8855446056262632734764) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603593) (lf 96765278289968) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363561) (lf 891803990382395428) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870385950048390) (lf 900805692213133336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235375299) (lf 9150566950839874437184) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 7010510420318724866056) (lf 14832738461) (lf 14832738461)) (node (lf 2105565) (lf 999890383050244134) (lf 2105565) (lf 2105565))) (node (node (lf 87046200935750735069642768) (lf 1080987063388209176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99135754527527676485861384) (lf 8043744298613848326220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 107598678076773038304034852) (lf 6125039685380314759180) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473729) (lf 1044943972181082182) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 11611226252) (lf 7379562415175108132908) (lf 11611226252) (lf 11611226252)) (node (lf 5839167571) (lf 136354072559706) (lf 5839167571) (lf 5839167571)) (node (lf 131407411765419) (lf 792718202181648410) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 13422362635) (lf 1433735) (lf 1433735)) (node (lf 2040001) (lf 136350985551916) (lf 2040001) (lf 2040001)) (node (lf 53332287234073) (lf 630578719991365640) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007699) (lf 1071953475719790628) (lf 1007699) (lf 1007699))) (node (node (lf 14698127515) (lf 1080958476085461016) (lf 14698127515) (lf 14698127515)) (node (lf 112713432342661) (lf 131954281152576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926708973774) (lf 792708306576998408) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227913) (lf 7305766433879904206896) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296242312) (lf 8634112166567665778764) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131407277777123) (lf 8191120057635816423436) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 8781695132953935151192) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899151881) (lf 105562176487448) (lf 4899151881) (lf 4899151881)) (node (lf 12819226795) (lf 8633977040986658373676) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262711230532) (lf 128658162139236) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7315497005) (lf 7969741125347505913888) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 1138772) (lf 5436219409) (lf 5436219409)) (node (lf 12819292335) (lf 9150593966940080570422) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961290) (lf 693629111821877256) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798647) (lf 972888576092618788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805813389) (lf 918844280247222296) (lf 10805813389) (lf 10805813389)) (node (lf 118211393167559) (lf 13422461000) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025179297) (lf 8191237149027105013768) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490073) (lf 8191327243009885143088) (lf 3490073) (lf 3490073))) (node (node (lf 127005338427555) (lf 8855301932278463594524) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058124478226456714) (lf 1008926169741606996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870068535266394310) (lf 7969687076654419230742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408215))) (node (node (node (lf 1400971) (lf 10469212171) (lf 1400971) (lf 1400971)) (node (lf 132503030849709) (lf 1035922479140995116) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1044909888595886088) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317913796782) (lf 891800692518862880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286291) (lf 1117018061242564708) (lf 1286291) (lf 1286291)) (node (lf 17248559281) (lf 8265060184905422045248) (lf 17248559281) (lf 17248559281)) (node (lf 1810525) (lf 7969714090555602108424) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 7231979452087373643814) (lf 16712130793) (lf 16712130793))) (node (node (lf 12819112095) (lf 123151745450008) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874311) (lf 125357748158536) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369789635) (lf 1071931485487497224) (lf 15369789635) (lf 15369789635)) (node (lf 3522857) (lf 891820483728162884) (lf 3522857) (lf 3522857))) (node (node (lf 7046733833) (lf 112160655638556) (lf 7046733833) (lf 7046733833)) (node (lf 120960038027460) (lf 1117019159478976596) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528037642341) (lf 747680006884605974) (lf 66528037642341) (lf 66528037642341)) (lf 3375461))))) (node (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 1333122667527831560) (lf 1035913683047972892) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 120960037978252) (lf 1117024657037197396) (lf 120960037978252) (lf 120960037978252)) (node (lf 7047258185) (lf 792716003158392854) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000833945388945089052676) (lf 1080958476085460999) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607889) (lf 8265105209906579554348) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631447) (lf 882787998591647766) (lf 122609976631447) (lf 122609976631447)) (node (lf 1974385) (lf 8560199065293870940192) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 15435874315) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570601027) (lf 1008911876090396736) (lf 5570601027) (lf 5570601027)) (node (lf 6510321749) (lf 792708304429416456) (lf 6510321749) (lf 6510321749)) (node (lf 16712016089) (lf 7969876236634862157862) (lf 16712016089) (lf 16712016089))) (node (node (lf 12819095703) (lf 136347495596056) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 9150639012831959007304) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442819) (lf 8781650052977196253192) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 8560199085085080240196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 8634103132980131954716) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998051014) (lf 136353804124246) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080992019110461640) (lf 8781541974282720559126) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 139275) (lf 12886007872) (lf 139275) (lf 139275)) (node (lf 12819292327) (lf 8855464070661142249516) (lf 12819292327) (lf 12819292327)) (node (lf 53332287348761) (lf 891820486613844036) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153054011731804336) (lf 1071947978161569828) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 48929945346057) (lf 1080949679992307736) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 123158187999296) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034719) (lf 7969741112153366380552) (lf 53332690034719) (lf 53332690034719)) (node (lf 17248952545) (lf 8781623047872106397734) (lf 17248952545) (lf 17248952545))) (node (node (lf 106113677893777) (lf 1117018059967332376) (lf 106113677893777) (lf 106113677893777)) (node (lf 119310502125705) (lf 8855419052257054507084) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369781444) (lf 747674506507878412) (lf 15369781444) (lf 15369781444)) (node (lf 3195205) (lf 8560289158177139441734) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 8486367059599694495788) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 126458870415456) (lf 6107586579) (lf 6107586579)) (node (lf 129207784521898) (lf 1071941381092147226) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7600842271574581133446) (lf 13690830855) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752076954) (lf 9150485880549023481910) (lf 12752076954) (lf 12752076954)) (node (lf 136904298930391) (lf 675614713312362504) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023635) (lf 1044939574134423588) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 963870381587218456) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 8412634141893413404744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1843297) (lf 7231979435594699227144) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 882802289357127728) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 8486276978811053899804) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 9150639015030982262860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777063) (lf 8781442889593360089100) (lf 131407277777063) (lf 131407277777063)) (lf 3178833))) (node (node (node (lf 900799099506311300) (lf 126452897726488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 8265060173910305767468) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 128658296356966) (lf 47834326425623) (lf 47834326425623)) (node (lf 110620845065368920025317422) (lf 7969786161343779700768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 14362402902) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702576) (lf 8855473083357955145782) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 121510733439131) (lf 7969687068957837836296) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 999917870841004068) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 1035937872303685656) (lf 2214846491) (lf 2214846491)) (node (lf 7896134315035445444742) (lf 8265123239698251857992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714764448) (lf 7969885227341442498568) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 7305793463174249873470) (lf 3440925) (lf 3440925))) (node (node (lf 1035927981061849222) (lf 7896107269240841109532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 14630469716) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 7969714098252183502870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 10469670940) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449747535) (lf 119861129461846) (lf 7449747535) (lf 7449747535)) (node (lf 132506789404901) (lf 7305766419586253045782) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855301943827497320592) (lf 8265123224305089069100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8191327264458147414166) (lf 792724801734443046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129722695761) (lf 8191327234213792120864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 1080969471202066496) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 909801896485879816) (lf 6241820701) (lf 6241820701)) (node (lf 1007725) (lf 7969885243834116915238) (lf 1007725) (lf 1007725))) (node (node (lf 1318945) (lf 1080981565829988376) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 136352864600136) (lf 48933166948361) (lf 48933166948361)) (node (lf 55531981545509) (lf 6272568601973985820684) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 8191327254005001420868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 126454307012636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 9150612001129799385178) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925227) (lf 8191327228716233981974) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 963880280480464968) (lf 1302673) (lf 1302673)) (node (lf 16577388711) (lf 9150620983040286703660) (lf 16577388711) (lf 16577388711)) (node (lf 53332287332425) (lf 999906877670932548) (lf 53332287332425) (lf 53332287332425)) (node (lf 958563) (lf 1044928579017981988) (lf 958563) (lf 958563))) (node (node (lf 10330573015638421454856) (lf 900814488306286616) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 55531042021381) (lf 125357211287616) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195735) (lf 7969759126551875895304) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162371) (lf 7010555475006696325162) (lf 3162371) (lf 3162371))) (node (node (lf 864779649745649808) (lf 1080992560946429976) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128106595131529) (lf 8855446073854818779212) (lf 128106595131529) (lf 128106595131529)) (node (lf 61029942616103) (lf 1044912086343516172) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 8191327257303536304202) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 131956428636256) (lf 14698569923) (lf 14698569923)) (node (lf 7315742797) (lf 87966299226144) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 123154362794068) (lf 3288473613) (lf 3288473613)) (node (lf 4094009373) (lf 112162400469046) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687688) (lf 7231799291609604079624) (lf 123159866687688) (lf 123159866687688)) (node (lf 958565) (lf 107757508788260) (lf 958565) (lf 958565))) (node (node (lf 85837127663781805736280076) (lf 963875879145439256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687899719) (lf 112163608428616) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 8191210127429340741640) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 7969885249331675054128) (lf 3260687) (lf 3260687))) (node (node (lf 6778363941) (lf 94568469331996) (lf 6778363941) (lf 6778363941)) (node (lf 129206375243971) (lf 136353133035596) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526599) (lf 882782498147827724) (lf 131407143526599) (lf 131407143526599)) (lf 3375445))) (node (node (node (lf 1138699) (lf 196619) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 8855355984270085161004) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 9150666053121420951658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192090831) (lf 7969849211738563002400) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5570224147) (lf 14630469643) (lf 5570224147) (lf 5570224147)) (node (lf 1441187618913386528) (lf 131953610063926) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245001371) (lf 6125039683181291503624) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 1071984262045827108) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 112155823800344) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 8634085142770878251080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214430691488) (lf 909801896888844296) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244321) (lf 891817185193279550) (lf 3244321) (lf 3244321))) (node (node (lf 2617548809) (lf 9150485866255372320796) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939109294114947140) (lf 1117015860944044116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274597) (lf 792716001010810902) (lf 7047274597) (lf 7047274597)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 8265123215508996046876) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 8855464093750886432854) (lf 6375989319) (lf 6375989319)) (node (lf 132506789404873) (lf 7305793441184017317910) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479093893) (lf 963870384875814966) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 882798993707925546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312605488510992432) (lf 8781695102167609573408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782210711) (lf 16644137080) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161600707) (lf 9150548936441364922432) (lf 14161600707) (lf 14161600707)) (node (lf 14832853149) (lf 1044909887320260616) (lf 14832853149) (lf 14832853149)) (node (lf 892989) (lf 8560199068592405823526) (lf 892989) (lf 892989))) (node (node (lf 35736342700049) (lf 14630469656) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729796874249) (lf 1080976068271833164) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280612) (lf 5903651734897633214476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 8781560015069509140550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 96768634470540) (lf 131951865233436) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901283135817486237712) (lf 9150639022727563657306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 109412288167125515646877738) (lf 7010483408616565243930) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433739) (lf 1117002667811340360) (lf 1433739) (lf 1433739)) (node (lf 1581239) (lf 128654404042796) (lf 1581239) (lf 1581239)) (node (lf 48933972287513) (lf 6124949611188743929864) (lf 48933972287513) (lf 48933972287513)) (node (lf 974931) (lf 96762392346660) (lf 974931) (lf 974931))) (node (node (lf 10671595675) (lf 1008900880973791256) (lf 10671595675) (lf 10671595675)) (node (lf 125907571876035) (lf 9150639008433912496192) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162911) (lf 7231916385199915925512) (lf 123710025162911) (lf 123710025162911)) (node (lf 3449251) (lf 7305766430581369323562) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453062800) (lf 16107044888) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044945627757707400) (lf 8855464088253328293964) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108203214782563847118798918) (lf 8560036924712169029644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490121) (lf 1071975465952673872) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1677795333) (lf 3539325) (lf 1677795333) (lf 1677795333)) (node (lf 12819243183) (lf 8265042159511796252716) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262711230546) (lf 126459138850916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584194605) (lf 6494001599448057430048) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957257) (lf 688135) (lf 5435957257) (lf 5435957257)) (node (lf 12953575607) (lf 117659958689846) (lf 12953575607) (lf 12953575607)) (node (lf 136354476007624) (lf 8191029983444245594120) (lf 136354476007624) (lf 136354476007624)) (node (lf 8121147479) (lf 972886377069330468) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682651) (lf 1080969471201902616) (lf 121506840682651) (lf 121506840682651)) (node (lf 113812943986883) (lf 1035937872303784008) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025212121) (lf 7453367386077380771848) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 999895880608383024) (lf 3227927) (lf 3227927))) (node (node (lf 6912598055) (lf 864776895999770652) (lf 6912598055) (lf 6912598055)) (node (lf 129207314768067) (lf 1080981565829988436) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941351) (lf 5903651740395191353366) (lf 135805726941351) (lf 135805726941351)) (lf 3490133))) (node (node (node (lf 614411) (lf 1026906486007955484) (lf 614411) (lf 614411)) (node (lf 7583703057) (lf 981879282807242796) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 720650715424620552) (lf 119311441748119) (lf 119311441748119)) (node (lf 131407411994831) (lf 7969876233336327274528) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (node (lf 106115691323553) (lf 8265042170506912530496) (lf 106115691323553) (lf 106115691323553)) (node (lf 999920078253801626) (lf 7305631303900850290696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1693419988130267224) (lf 7969786164642314584102) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375858207) (lf 1117004865827602456) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 8634103157169387765832) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181492323) (lf 972852292208951304) (lf 7181492323) (lf 7181492323)) (node (lf 3375401) (lf 1044939574134571070) (lf 3375401) (lf 3375401))) (node (node (lf 7046750217) (lf 8412634117704157593628) (lf 7046750217) (lf 7046750217)) (node (lf 121509793849541) (lf 1117018059967332436) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500755017) (lf 1044917583901655062) (lf 66527500755017) (lf 66527500755017)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 15771984035) (lf 8412724189696705167388) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 9150639020528540401750) (lf 16040714443) (lf 16040714443)) (node (lf 136904835899593) (lf 891795194960723990) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7526974222789667537028) (lf 12214255627) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 9150593961442522431532) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 972874284387729456) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192074417) (lf 91264834125860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386419851398) (lf 85767544340504) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8338874188302428700867) (lf 119859653066816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008927827197264028) (lf 7231871349203642138632) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2097372) (lf 1044926379995037734) (lf 2097372) (lf 2097372))) (node (node (lf 87046201075363972919787536) (lf 1117015860944044056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119310502125765) (lf 117661435084876) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474425541) (lf 6272613637970259607564) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 1071965570347958342) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 11812577420) (lf 7527136367765052981292) (lf 11812577420) (lf 11812577420)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 129207851638955) (lf 8781541976481743814682) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 13422911560) (lf 1695879) (lf 1695879)) (node (lf 16644571318) (lf 8855301946572114755638) (lf 16644571318) (lf 16644571318)) (node (lf 66526963769369) (lf 7969624018563054534664) (lf 66526963769369) (lf 66526963769369)) (node (lf 811091) (lf 882809985133166628) (lf 811091) (lf 811091))) (node (node (lf 10671579283) (lf 1116987273641295896) (lf 10671579283) (lf 10671579283)) (node (lf 125907571875973) (lf 136352327729216) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708973726) (lf 7969786148149640167432) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178765) (lf 855780691592855600) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 774704903452196892) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 128108608643271) (lf 8560054939110678544396) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375437) (lf 8781695136252470034526) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 9150666049822886068324) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 8191102054232423186464) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 12819292319) (lf 123157516910646) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 6125012661583527231496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 1044946171204288548) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832378013) (lf 109956800512024) (lf 14832378013) (lf 14832378013)) (node (lf 127007486189767) (lf 8265105225299742343240) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345490593) (lf 8560172030501967134728) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522841) (lf 8560262124484747264048) (lf 3522841) (lf 3522841))) (node (node (lf 127005875298467) (lf 9150449837458353291292) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 1026940568519524436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076870068535266394278) (lf 720658406167543830) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841))) (node (node (node (lf 1663115) (lf 900814492534374444) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 1053936877918912556) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 720652914447876108) (lf 135804250415303) (lf 135804250415303)) (node (lf 8855513644349823500462) (lf 7969885240535582031904) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286277) (lf 15301927012) (lf 1286277) (lf 1286277)) (node (lf 17248559265) (lf 8486421113790339317824) (lf 17248559265) (lf 17248559265)) (node (lf 6510321755) (lf 8191075019440519381000) (lf 6510321755) (lf 6510321755)) (node (lf 16712130777) (lf 7305766428382346068006) (lf 16712130777) (lf 16712130777))) (node (node (lf 14966595743) (lf 125351037141016) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 8634112164368642523208) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789603) (lf 8191327221019652587528) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 7969885260326791331908) (lf 3195179) (lf 3195179))) (node (node (lf 7046832137) (lf 963856087936303132) (lf 7046832137) (lf 7046832137)) (node (lf 990904631520952460) (lf 15435874388) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454227529) (lf 7969741119849947774998) (lf 62129454227529) (lf 62129454227529)) (lf 3391845))))) (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1053928081825890332) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 16107044948) (lf 5436465227) (lf 5436465227)) (node (lf 8121098345) (lf 7969786155846221561878) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017446539126980612) (lf 1080958477629521964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 8855401020266358947884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 792721503199559712) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913489) (lf 972865486348484640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836387863) (lf 1117021359777448042) (lf 47830836387863) (lf 47830836387863)) (node (lf 5033746499) (lf 1026926274868314176) (lf 5033746499) (lf 5033746499)) (node (lf 6510321741) (lf 855758700152127496) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410315186392) (lf 8560172046994641551398) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14966579351) (lf 688152) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 128656283091016) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772442787) (lf 8781695088973470040072) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 972885277557784644) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 125354795368476) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117020816129425608) (lf 972859988790345750) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819292311) (lf 9150611975841031946284) (lf 12819292311) (lf 12819292311)) (node (lf 66526426882121) (lf 909834885123358788) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507124957360) (lf 792726996127137828) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 48930482233353) (lf 1116978477548142616) (lf 48930482233353) (lf 48930482233353)) (node (lf 55530505183301) (lf 8634103152771341254720) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690001951) (lf 8191102041038283653128) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248952513) (lf 8560289140584953397286) (lf 17248952513) (lf 17248952513))) (node (node (lf 123705863938193) (lf 15301640216) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147913) (lf 9150566957436944203852) (lf 128106595147913) (lf 128106595147913)) (node (lf 15571132612) (lf 855760899175383052) (lf 15571132612) (lf 15571132612)) (node (lf 3227973) (lf 8781650087062056714310) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 8633941012189639344172) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 8855491120846208843872) (lf 14698602707) (lf 14698602707)) (node (lf 1071985919098699946) (lf 747685501624156192) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 1392794) (lf 109963377180726) (lf 1392794) (lf 1392794)) (node (lf 136903762043081) (lf 6124994647185017716744) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859795) (lf 1071961172301299748) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 12214255640) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 8486421118188385828936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018385) (lf 7305766411889671651336) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 7969876242132420296752) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 8633850931400998748188) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 128656551526476) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 7231979437793722482700) (lf 135805324288199) (lf 135805324288199)) (lf 3211601))) (node (node (node (lf 109960357789828) (lf 131950455947288) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477615) (lf 8412634126500250615852) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 9150666050922397696102) (lf 52232641372183) (lf 52232641372183)) (node (lf 13503521126143398363182) (lf 8191147090228696973344) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 14362001419) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047702560) (lf 126456051843126) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 121510733373595) (lf 8191047997842755108872) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 1044953867785797668) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 1080973869248479256) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191840) (lf 8191246156226359771144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490077) (lf 882809985938522174) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981531652230) (lf 8265042150715703230492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 1026943867054456916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 8191075027137100775446) (lf 1908841) (lf 1908841)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 8855401011470265925660) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 8412724221582542372950) (lf 5302214727) (lf 5302214727)) (node (lf 136904835916005) (lf 855766397941694486) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112710479126669) (lf 11543085067) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564880016) (lf 8634058105779951190060) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571222) (lf 792724802137096230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129722695729) (lf 8560262115688654241824) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517546408279848181766) (lf 16107044875) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161584323) (lf 1116998268757901376) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 74772159692808) (lf 6241755165) (lf 6241755165)) (node (lf 1007709) (lf 8191246172719034187814) (lf 1007709) (lf 1007709))) (node (node (lf 35736342732825) (lf 1117010363385823256) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 1008918473160163404) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139018789) (lf 7010438364923710062604) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 8560262135479863541828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 8855491083462813499420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192777) (lf 125358956118106) (lf 62128917192777) (lf 62128917192777)) (node (lf 61030076604459) (lf 8560262110191096102934) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 1008916276754251848) (lf 1433745) (lf 1433745)) (node (lf 16577388695) (lf 126455380754476) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769429) (lf 118755510911056) (lf 66526963769429) (lf 66526963769429)) (node (lf 958547) (lf 855780690384781348) (lf 958547) (lf 958547))) (node (node (lf 1261056276323049480) (lf 918828887084204056) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 97926090784102505085681668) (lf 8855473088855513284672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025195727) (lf 8191120055436793167880) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195139) (lf 7969786166841337839658) (lf 3195139) (lf 3195139))) (node (node (lf 1008894837821505680) (lf 1117021358502264856) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107668906121) (lf 9150593979034708475980) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731273252903) (lf 6494001588452941152268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 8781695125257353756746) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 7527172396562072010796) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 7315742765) (lf 972865486348124192) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 125353386082388) (lf 5435957261) (lf 5435957261)) (node (lf 1423172670715166748) (lf 1026920777310175286) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 136354476007638) (lf 7305586267904576503816) (lf 136354476007638) (lf 136354476007638)) (node (lf 958549) (lf 972885277557686308) (lf 958549) (lf 958549))) (node (node (lf 10478164998020038606860) (lf 1008911876090232856) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98530627489893313900199942) (lf 963880277192114248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517712) (lf 8560145008904202862600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 7969903263730184568880) (lf 3293455) (lf 3293455))) (node (node (lf 6778298373) (lf 9150404801462079504412) (lf 6778298373) (lf 6778298373)) (node (lf 129207314784459) (lf 1008923970718318676) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143526567) (lf 8560172032700990390284) (lf 131407143526567) (lf 131407143526567)) (lf 3391829))) (node (node (node (lf 106507) (lf 900805696441352220) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 9150503889449974857772) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 131957099724906) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192090799) (lf 8560145022098342395936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237139) (lf 14630871130) (lf 1237139) (lf 1237139)) (node (lf 12953575601) (lf 136351656640566) (lf 12953575601) (lf 12953575601)) (node (lf 120410684874907) (lf 6493974564656153624584) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164312) (lf 7010555472807673069606) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228112411) (lf 1008918473160097816) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 1859683) (lf 7969903241739952013320) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 7969885257028256448574) (lf 3211559) (lf 3211559))) (node (node (lf 7046750245) (lf 109961632350236) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939109294114947084) (lf 15033172052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 855766396733521942) (lf 66528037642343) (lf 66528037642343)) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 8855419025868775440412) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 9150611998930776129622) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915977) (lf 882787995705966614) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 1008906381149601846) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680279) (lf 8412724198492798189612) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 891809491497566256) (lf 1777753) (lf 1777753)) (node (lf 13577312605488510795824) (lf 792724797103849508) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 819742003734659206) (lf 774704900767711256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 117660629778496) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 1071931485487136776) (lf 15101305037) (lf 15101305037)) (node (lf 761917) (lf 8781559997477323096102) (lf 761917) (lf 761917))) (node (node (lf 53330676293657) (lf 1026943867054456856) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333745161) (lf 1117004865827668044) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678058756990325784612) (lf 6272586616372495335436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408193) (lf 972886377069412422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (node (lf 11812577450) (lf 136349911810076) (lf 11812577450) (lf 11812577450)) (node (lf 101553901350691461298487312) (lf 128657491050586) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411962059) (lf 7453205266386399789082) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 13422362631) (lf 1695883) (lf 1695883)) (node (lf 2039991) (lf 9150666019036560490540) (lf 2039991) (lf 2039991)) (node (lf 66526426865689) (lf 7231754255613330292744) (lf 66526426865689) (lf 66526426865689)) (node (lf 974899) (lf 972874282441244708) (lf 974899) (lf 974899))) (node (node (lf 10537361555) (lf 1026915279751708696) (lf 10537361555) (lf 10537361555)) (node (lf 125907840311491) (lf 128655746220096) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 7305703361494888349704) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 855777393057972266) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 16643981336) (lf 1335331) (lf 1335331)) (node (lf 8560262138234951729288) (lf 9150611993433217990732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108203214782563847118798886) (lf 7010528436916257636364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 8560289168072744091736) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 1677860873) (lf 1677860873)) (node (lf 16040468655) (lf 8412616112101741101100) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623812) (lf 8855491123045232099428) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7315693645) (lf 7010510433512864399392) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 1106004) (lf 3288604689) (lf 3288604689)) (node (lf 12953575599) (lf 119858981978166) (lf 12953575599) (lf 12953575599)) (node (lf 1794139) (lf 8559964864919107715080) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 999907975236206628) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361549) (lf 1116998268757737496) (lf 10537361549) (lf 10537361549)) (node (lf 118210990497987) (lf 1053952271081701448) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212065) (lf 882780299124572168) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 1044931877553176624) (lf 3277079) (lf 3277079))) (node (node (lf 6912663591) (lf 8412580074508629049372) (lf 6912663591) (lf 6912663591)) (node (lf 8043708269824413548682) (lf 1117010363385823316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143297191) (lf 7010456384819777716246) (lf 131407143297191) (lf 131407143297191)) (lf 3539285))) (node (node (node (lf 1155211) (lf 1035913685262712860) (lf 1155211) (lf 1155211)) (node (lf 62126769446929) (lf 1008900880974118956) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610110881991) (lf 747672313188892680) (lf 122610110881991) (lf 122610110881991)) (node (lf 131407411994799) (lf 8560172043696106668064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161207443) (lf 15033171979) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744817) (lf 9150485886046581620800) (lf 141300197744817) (lf 141300197744817)) (node (lf 990912328639266970) (lf 7453205256490795139080) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018103) (lf 8191147093527231856678) (lf 17249018103) (lf 17249018103))) (node (node (lf 10805829787) (lf 13690830872) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 8855464086054305038408) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023779) (lf 999873890375827464) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 8560262132181328658494) (lf 3408169) (lf 3408169))) (node (node (lf 3288637449) (lf 8855355975473992138780) (lf 3288637449) (lf 3288637449)) (node (lf 112713566560397) (lf 15301640276) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032807) (lf 6494001593950499291158) (lf 8121032807) (lf 8121032807)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 8855446047466539712540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 128657222615126) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803273) (lf 7969885235038023893014) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 900825487650652224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437260579116744491030) (lf 123156845821996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603545) (lf 972874284790382640) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419363505) (lf 972868784883023908) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026205551422750854) (lf 963856087935844376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 1071947978161913894) (lf 17249018097) (lf 17249018097))) (node (node (lf 106113677910173) (lf 15033171992) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147973) (lf 8265123241897275113548) (lf 128106595147973) (lf 128106595147973)) (node (lf 127558718603460) (lf 7010483400919983849484) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522881) (lf 8191327255104513048646) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 864785692092792876) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 9150612004428334268512) (lf 5704933443) (lf 5704933443)) (node (lf 130857656139978) (lf 909811792493494298) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 112159246417996) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 105565330604086) (lf 12819194011) (lf 12819194011)) (node (lf 66526426767385) (lf 8559919828922833928200) (lf 66526426767385) (lf 66526426767385)) (node (lf 679987) (lf 891817184522125348) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 11543085080) (lf 14698143899) (lf 14698143899)) (node (lf 125907840311429) (lf 918844280784126024) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008928926708908190) (lf 8191147077034557440008) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 7969849220534656024624) (lf 3195149) (lf 3195149))) (node (node (lf 3422871587) (lf 8043555121041219354652) (lf 3422871587) (lf 3422871587)) (node (lf 58829174317131) (lf 9150621000632472748108) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643239) (lf 7010555458514021908492) (lf 128108608643239) (lf 128108608643239)) (lf 3391821))) (node (node (node (lf 110510650499205) (lf 9060384792) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 109962706092076) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 131956697071716) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856929895) (lf 8560036935707285307424) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 104576584816600607743361050) (lf 6493947543058389352456) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130791) (lf 118753162035236) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832345229) (lf 963880277192015896) (lf 14832345229) (lf 14832345229)) (node (lf 127008023060679) (lf 8634040106774604464200) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961569) (lf 8781532959386884407304) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244315) (lf 8781623053369664536624) (lf 3244315) (lf 3244315))) (node (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1053962166686400596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8781695141208057757862) (lf 6125039690877872898070) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359067))) (node (node (node (lf 1155085) (lf 94567060373548) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 1080958476085788716) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 882782501033508876) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913600174) (lf 8560181050895361425440) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10470178948) (lf 15301640203) (lf 10470178948) (lf 10470178948)) (node (lf 1153027620231053472) (lf 9150503900445091135552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241869909) (lf 8560009900915381501960) (lf 6241869909) (lf 6241869909)) (node (lf 141303956185305) (lf 855775194034716710) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10671579287) (lf 126450682986520) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 8855473093253559795784) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772475619) (lf 8560262102494514708488) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 8191246189211708604484) (lf 3244331) (lf 3244331))) (node (node (lf 1333122667527847972) (lf 981870486714220572) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 112713499443340) (lf 1080992560946430036) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584161893) (lf 8191102048734865047574) (lf 7584161893) (lf 7584161893)) (lf 3424613))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 1080949679992766492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 16643981396) (lf 5436465223) (lf 5436465223)) (node (lf 7584161865) (lf 8560081966206000955414) (lf 7584161865) (lf 7584161865))) (node (node (lf 95117487743109) (lf 1116987274648551468) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475564880044) (lf 9150548925446248644652) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804653068487) (lf 792721503602212896) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856913457) (lf 1044923081460154400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447000599) (lf 15704580202) (lf 47832447000599) (lf 47832447000599)) (node (lf 5570617411) (lf 1035933474257272896) (lf 5570617411) (lf 5570617411)) (node (lf 6510321693) (lf 882780298319003656) (lf 6510321693) (lf 6510321693)) (node (lf 1007723) (lf 7453376409769309945894) (lf 1007723) (lf 1007723))) (node (node (lf 14966841503) (lf 1008923970718318616) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 9150666034429723279432) (lf 44535120437257) (lf 44535120437257)) (node (lf 8634112179769926238370) (lf 5903633720499123699724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 999906875724660804) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 8855473069064303984668) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 9150593986731289870426) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117024664621465800) (lf 999881586957221910) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187979) (lf 918844284206678088) (lf 1187979) (lf 1187979)) (node (lf 16577454263) (lf 125355869110316) (lf 16577454263) (lf 16577454263)) (node (lf 48934106505241) (lf 107760394567748) (lf 48934106505241) (lf 48934106505241)) (node (lf 140753663541424) (lf 855777391849848868) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1261056276323049494) (lf 10469212184) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 55531042054213) (lf 8855464081656258527296) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393488019486) (lf 8560036922513145774088) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17248821441) (lf 8781650069469870669862) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454621) (lf 1080990361923141656) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107668906181) (lf 119860458373196) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 882782497342259212) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8781695123058330501190) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 8855301941074556616748) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 128657893703776) (lf 14430134467) (lf 14430134467)) (node (lf 7584194667) (lf 792721498568949792) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957193) (lf 13690830859) (lf 1140957193) (lf 1140957193)) (node (lf 4362575917) (lf 8633995060882726027318) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930377) (lf 6493929528659879837704) (lf 136904298930377) (lf 136904298930377)) (node (lf 16510632146) (lf 891820483057057828) (lf 16510632146) (lf 16510632146))) (node (node (lf 33537319477275) (lf 900825483422728216) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026932878649892996) (lf 8633995070778330677320) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018337) (lf 855758701360300040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 8560172052492199690288) (lf 3211535) (lf 3211535))) (node (node (lf 124256223805603) (lf 8855211860285916020764) (lf 124256223805603) (lf 124256223805603)) (node (lf 129206509478091) (lf 9150666036628746534988) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805324288167) (lf 7969849200743446724620) (lf 135805324288167) (lf 135805324288167)) (lf 3244369))) (node (node (node (lf 109960827576454) (lf 136348502523928) (lf 109960827576454) (lf 109960827576454)) (node (lf 7583703087) (lf 8486421102795223040044) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 131956831289446) (lf 65426780905495) (lf 65426780905495)) (node (lf 13503516619794991923246) (lf 8560081971703559094304) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (node (lf 11806208975238779502624) (lf 128655075131446) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122610245066955) (lf 8559982879317617229832) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577650871) (lf 1071975465952673828) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 1117002666804314136) (lf 4228128799) (lf 4228128799)) (node (lf 8486466154191170060422) (lf 119860189937736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564941984) (lf 8560181037701221892104) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 7969876249829001691198) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 8412616103305648078876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 1035951066443415636) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454243941) (lf 8560009908611962896406) (lf 62129454243941) (lf 62129454243941)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 9150548916650155622428) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 9150593984532266614870) (lf 6375989323) (lf 6375989323)) (node (lf 128108608659657) (lf 7969849206241004863510) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552868493) (lf 864791193073483830) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475564863632) (lf 8855419034664868462636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076770979996205891734) (lf 882796794684669990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129454063665) (lf 8781623044573571514400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 12885590080) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 972852292208590856) (lf 15101305051) (lf 15101305051)) (node (lf 1007677) (lf 8560181054193896308774) (lf 1007677) (lf 1007677))) (node (node (lf 53328528777241) (lf 14362001432) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333810761) (lf 1026932871938080844) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930162274341) (lf 7969669056758351577100) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309885) (lf 8781695121958818873412) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 128653330300956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750363153) (lf 126458467762266) (lf 53331750363153) (lf 53331750363153)) (node (lf 109412288176133265261609034) (lf 8560289131788860375062) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695889) (lf 1026930675263766600) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 8855491092258906521644) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 5534653800828964536328) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007735) (lf 891809487940616228) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 94563637493784) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 126456722931776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195679) (lf 8560054936911655288840) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227907) (lf 8560081977201117233194) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453079196) (lf 15704342552) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044953874296258756) (lf 123158993305676) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61029808365639) (lf 7010510422517748121612) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 999917870841004112) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 900814489111822380) (lf 11879702699) (lf 11879702699)) (node (lf 981902380672499858) (lf 8855473108646722584676) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584194661) (lf 999887084515000352) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731785) (lf 126452897726548) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 1116992771199762486) (lf 1564735) (lf 1564735)) (node (lf 136354006221000) (lf 675614716265152520) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023543) (lf 1044942872669356068) (lf 2023543) (lf 2023543))) (node (node (lf 10805813403) (lf 1026926274868150296) (lf 10805813403) (lf 10805813403)) (node (lf 98531217785703672605851654) (lf 1008916274136907848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517664) (lf 8781505937789120135176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326223) (lf 8781560002974881234992) (lf 3326223) (lf 3326223))) (node (node (lf 55528357404677) (lf 100066027552796) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416439491) (lf 1026938369496236116) (lf 120410416439491) (lf 120410416439491)) (node (lf 127008828350631) (lf 1044912086343876620) (lf 127008828350631) (lf 127008828350631)) (lf 3424597))) (node (node (node (lf 221195) (lf 918820094950866972) (lf 221195) (lf 221195)) (node (lf 4362477585) (lf 112161729380396) (lf 4362477585) (lf 4362477585)) (node (lf 122610110882003) (lf 136355146301546) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192058063) (lf 7305793446681575456800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269907) (lf 1035951068658057312) (lf 1269907) (lf 1269907)) (node (lf 12953575585) (lf 900825484228100160) (lf 12953575585) (lf 12953575585)) (node (lf 999920078253867210) (lf 7010483398720960593928) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1693419988264583272) (lf 7305703377987562766374) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4228112407) (lf 1026932871938015256) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 123158724870216) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040483) (lf 8191264170624869285896) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 8560181067388035842110) (lf 3227943) (lf 3227943))) (node (node (lf 3288653833) (lf 918820091528314908) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939107644646129676) (lf 1053967664244621396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243913) (lf 82468741087254) (lf 62129454243913) (lf 62129454243913)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 9150566931048665137180) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 125358687682646) (lf 13893198023) (lf 13893198023)) (node (lf 136905372803301) (lf 8560172038198548529174) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 909823890007081008) (lf 53332287348821) (lf 53332287348821)) (node (lf 13577312604388730732592) (lf 855775192826560548) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963857191810515078) (lf 864776894657298456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161633475) (lf 8265123235300205346880) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 6494001586253917896712) (lf 15101304989) (lf 15101304989)) (node (lf 14020074998952721350716) (lf 972868784883367974) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 53330676293649) (lf 1035951066443415576) (lf 53330676293649) (lf 53330676293649)) (node (lf 99135754527523827993837576) (lf 13690896460) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 107598678076771388835266596) (lf 7453178237092054122508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 999907975236288582) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 96768634470540) (lf 100067101294636) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 131407411962027) (lf 765696604417376282) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (node (lf 16711688375) (lf 131952938975276) (lf 16711688375) (lf 16711688375)) (node (lf 66526963769417) (lf 7453115184498247565320) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007715) (lf 1044931877552914468) (lf 1007715) (lf 1007715))) (node (node (lf 120407060603027) (lf 1053936877918584856) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840344261) (lf 9150666030031676768320) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099679) (lf 7453277314084833198088) (lf 122610245099679) (lf 122610245099679)) (node (lf 3514795) (lf 7231979457584931782704) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874296258696) (lf 125358016593996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108203214755541699262988326) (lf 7969759128750899150860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 8781650096957661364312) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 100064618266648) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 8486403088396713525292) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 9150639028225121796196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7315693613) (lf 747685504442744864) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 688139) (lf 5436088337) (lf 5436088337)) (node (lf 12953575583) (lf 8855446061760190873654) (lf 12953575583) (lf 12953575583)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986798679) (lf 1044943972181000228) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832345243) (lf 12885426200) (lf 14832345243) (lf 14832345243)) (node (lf 127007083520195) (lf 1117002666804412488) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345490649) (lf 7969876220142187741192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408153) (lf 1071953475720052784) (lf 3408153) (lf 3408153))) (node (node (lf 88859811120685952352403462) (lf 8486367050803601473564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 14362001492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805189808295) (lf 7453178242589612261398) (lf 135805189808295) (lf 135805189808295)) (lf 3359063))) (node (node (node (lf 1269899) (lf 1116978478555529244) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1026915279752036396) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653084887) (lf 1044909888193232904) (lf 135804653084887) (lf 135804653084887)) (node (lf 1080995317913796814) (lf 8781532972581023940640) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 12953460897) (lf 109964048269376) (lf 12953460897) (lf 12953460897)) (node (lf 999919527894007962) (lf 720650712538939400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 136905775456473) (lf 8560081975002093977638) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829783) (lf 117653516222488) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 9150611991234194735176) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772459235) (lf 1044909887320621064) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 8781695118660283990078) (lf 3457321) (lf 3457321))) (node (node (lf 7046832165) (lf 9150503880653881835548) (lf 7046832165) (lf 7046832165)) (node (lf 121509793800333) (lf 1080990361923141716) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047274569) (lf 7010510428015306260502) (lf 7047274569) (lf 7047274569)) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 9150666042126304673878) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052579048063176) (lf 8191246163922941165590) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7527046286980976582794) (lf 105562176651328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503578646) (lf 8486529189186280128556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 1044931878828441648) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419314353) (lf 999890383049900068) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18143619768329) (lf 1008892084880637976) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505150531) (lf 8634085138372831739968) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018081) (lf 8191327237512327004198) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863954589) (lf 1035953265466703896) (lf 123705863954589) (lf 123705863954589)) (node (lf 110514274869385) (lf 8412697194487219961932) (lf 110514274869385) (lf 110514274869385)) (node (lf 15571132642) (lf 7969714092754625363980) (lf 15571132642) (lf 15571132642)) (node (lf 3547567) (lf 8560262136579375169606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 8265006130714777223212) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 125359358771296) (lf 5704933395) (lf 5704933395)) (node (lf 130857656139946) (lf 8191264180520473935898) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 981896878013235276) (lf 1695903) (lf 1695903)) (node (lf 1556650) (lf 7527172402059630149686) (lf 1556650) (lf 1556650)) (node (lf 103972048137830297584074776) (lf 5682272789415183171592) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 111830139851395718072385586) (lf 104458973855780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111123) (lf 864791188308672536) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878649893058) (lf 7896125307828606435400) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1008928926440472734) (lf 8560081958509419560968) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244301) (lf 8560145030894435418160) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 8264916049926136627228) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 126457528238156) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726957799) (lf 7969786150348663422988) (lf 135805726957799) (lf 135805726957799)) (lf 3457357))) (node (node (node (lf 79174032212100) (lf 117656804573208) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 918828887621337132) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 136354743648356) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856929871) (lf 7010555469509138186272) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 1035945571099918422) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 8855464076158700388406) (lf 1581121) (lf 1581121)) (node (lf 122610379350219) (lf 7305604282303086018568) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130775) (lf 122052099571748) (lf 16712130775) (lf 16712130775))) (node (node (lf 990879889489084556) (lf 1008916274136809496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023044291) (lf 9150548940839411433544) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345441441) (lf 7453376393276635529224) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375389) (lf 8560289146082511536176) (lf 3375389) (lf 3375389))) (node (node (lf 819750800901554310) (lf 7527172387765978988572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1080983764853276756) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 6493974572352735019030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391835))) (node (node (node (lf 42334217805837) (lf 963864887317676076) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 1116987273641623596) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 747680009770287126) (lf 135804250415255) (lf 135804250415255)) (node (lf 1080995317645164718) (lf 8781541979780278698016) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1237015) (lf 15301959780) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 112163071557696) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 8781370829800298774536) (lf 6241869901) (lf 6241869901)) (node (lf 17249018089) (lf 7969849215037097885734) (lf 17249018089) (lf 17249018089))) (node (node (lf 12819095707) (lf 128649974677528) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 9150620998433449492552) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 8781623031379431981064) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 8560181070686570725444) (lf 3309867) (lf 3309867))) (node (node (lf 1333122666856742920) (lf 1008892084881096732) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 120960038027404) (lf 1117021358502264916) (lf 120960038027404) (lf 120960038027404)) (node (lf 66527500738633) (lf 8560036930209727168534) (lf 66527500738633) (lf 66527500738633)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p36558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efa3ffc8270ffd1cbe42a872e900b215440647eb90aa20123c9c79310391f263c987c8859b1fac16648198fd6206a3f4c8190fd11cb6422872c8f4721143d1471790a61c5a424c8510e2d211e42487169063211c38b482d909e1c5a3c7c84d0e2d1afe41886be8e5f20b435f42cd8f1e0b32003c72f000d1cb63968006a0ff013483f50898e124222816c0792059409e03c9026a0771c7481d43d580f60f52050c0750141027603a809c83bf01340ef43d780f60f5a1edc07b07b5079e02681e683c701340f141e1809a07820f2c04d03c9087603c821c86cb013c1b241158096045208dc04b02350476025811c80cf0124033409b80ea026a04cc0750131027e03a809e8233012c08c41178096045a031c04900c53f3e03b8fce828301dc0a04367809e0d9a1b4c04f06d10d8e0278362a07f1b7481f50038622400a85dc1770ee3012c3b850b98b06009285bc7290e351e1e4138786a16b1c8c35450b3809605dc08a50b1898a1b7c38250af8e4e3f5a856c79105a142ae2ae855f8abe1c6a1b5c04f06d542a629e853f214f111427a47918fd61e423dcc7930f71429603680cb044e00b404050a380420d12850c35d091d41be34385ab18cd1d2e12d8680814b1d2c052405f8066012402f4fe1a0de0212034c03700d115662ac848e8e63010403987311fc120ae415879f0f3a0baa80dd01b0bc51ed63d488450f69427e03c824f01850f6603d83d8a13b01644c9509b8502030a1eec07b07b942660b6806f01ce0a5c8065097815e0a327f0c40500820c141bd834e8f871f0c219474fa0de020214cc74f01490a5614c82951fc1425619a85a2905f09a459c47458e8a02923b4c84b105e1afa3aec0a50ed2066a3a9c7530eb91d1e00380a50e8e1cb2849c2550d011e9641987a4a12303b43bd47af8f261eba837d06f0149423e12a86a0a11b4204175508b8082031c040805b0e721cfa844c4fb0882147c26d50878a3e30fa103c071040d4216163826905d5420e3a9876aa0bb012401a905ca0eb012483a477f8f921e4c3a147418efe1fac3a0508190721e5a83fc25103bd41f6377907b8e2e20dc42588488eef209c3bb5069815602dc83446f18d9210ec25a84fd0de11cde39b87d2a0f3408c2a747df90961f7a83bc27105c520e641d88388e9b1d3405247cd90961f3283ac0e320d141ce2f48fdea0bf037482f506d884214f2832c0db20d91dee025818320c9082610480a50e8e1dea3b7c8330edd1ce6419873880bf036c02f500d80860294806810e80c300d4030473d908a1cf27f0c6bf0e2e3f844165071908a1dea837c74510861cea836c07500660262398c7af014a1cc43a747498e9202923d5c8330f5541ae0ac81aa8213039c0845069806a017a084c10901491d4e4198752a0c3184c351500d8ea620cc3a441098e964034084505f80ea056482f475190861d423d3c8430f4d1d1e42287468ed341843b4506781560a123b8c0ed02291d563aa88190ee1400603d9000901f212c4075065854a0452831c3a900c941864218744a0bf00e404c406580920192412c6930e6b1cd4412505d81c2017a82dc1c30d8d40ae28c902aa0b3185438246f188a61f4c37887378e6e20fa82bc507031e153a82ac08d080517ce36885f30dd91cce41c87330f2e0b8a234c6d7069611a281fc71d207d414e0ca8934a0a3153c36684390fe21f3c229504f84e22a8a3c5c8550f15413630e86a0a0971534824c7cd10961fba823c6c90de11f76288871a8ec71d8c3e7c83b0f9d1d7e3ee88550ebd1d6639b8758a08b01642538cd0a0871f2c820c8550fb940fe3088704a07b0394142503b8c3a1c1281cc1a70ad540de23490358f961f5e42a87d6a06340c43635033850609ec0615031803e00842c3502f8a3202340d2815ea05b071412d821ca057068c046815ea0531b6c2518275820e11aa0c9c27503260baa813c25704391cae19680070f42210c39550258a220f341fc5023907220ec3f850218d9a126421c8450a03f00340108340a03b0124071805e89230c44248501b80f6105c18883dca03316ec3635017a02e35cc1bc8d62a02f40446bb837d1ac1405638f87230c51404e05580af0a7940461c783771acd018602480e100c1403e3d6900d90321d52805c3650b8b16ec2e286c6a01302d405d8024a00f1b2c2cc90058e2e1ff441d884ca007013c20b8362a00310641ee4fff809e1c1436e86df06d53ff638184d29ff71a8435482551ff310840614ff781e2113a7fac51507fd3fce36086c509193fc60708fef8092017a21ac409086a149c3e187e790861f9a7f6c0ed01f906ce28a8402835f06cc05581ae9fd7039417b828c9fd3095433f449180f6105c1ea448b89221b0c245453b82f606ac0d687270aaa1c6a29cc53b017e14e27f3c71705c6212442587949b8f1b5425d86f09b1b36340908dc69fcb146438d4fe389fe1c241df864b09b21c5c3ee8fe190aa211a7efc6c90dde164c7eec8370ff7212c3fd4fdb84523f6638b8787104e213a7ebc5150e353f5638484ff077e13727e9c4fb09b53f4636486d309521bc27e7c0f702813f3636286c30bbe176412f81de9f971b2430484b70de53f2636486d50de13f1e329826d0d2d3f1627d87090a3e110426c4fc38ca214141f54fc184da194c1144fbf83aa07f2376c6c90dd93ef6214842d1759) (ReplayFast.packedGroup 6 0x19742b9862ea42f025c11b521586660cec01250a3801a428a909c657058e072c134822ea42300ec05050cf80f601e486741fd90061de40fe520f8fea208a906c7cb24171f5c23552098a16475a903c60f0b3948160e58598a40701ec03b851309e548068c4854ea3ff14548f451fd8fa611428fdc3bf1f8947e628c83fea3ef19a435151f58aea167a8f9c07500f208e28f1c07500f209fc11b50a180ea01dc8f14f2b8dc6428240ccf2b044e36d2332c66510321d3286dc0a721b547c6887878ea3df143c0d651eba3d608941108dbca3db02d4058807b00ee472429f84f2a3d736941118eaca3d301ec03a83fea3cf15c42c951e58c0a1bba8f1c517034e057a8f0c3bf0c5d477e2fe8592a3bb0efc26c51db895e476621d8452a3af10e424e8452a3ab11ac81a8452a3a7006400580fca3a30efc31945b98b721b1a412c8251059473e41687ff0b21473611b80b3014e0a32895d12b0c61472e41687350d29472603d8077214d471e39b8452a38b00640588114a3871cd441651c1a26a1e3a8dfd16108a146f636486ed106e46ee3fd87bd0d6e164a8dcc257038207828dbc03b0139210e20e8842a36b071436351b38d8e071416251b1881a0c141a891af8f6a0f0a8d6c411060a16c41a851ab8a8e152c6ba51a981ca05e406151a781ca05ec06151a5883e0da28d1c24f0c7a08728d0c02101f9467e3279172a33b17e42cc919b9fba1bba8ccc2c705c9465e2238487062a1b1a150c04b05414656222913a918315c42cb48afa30e030c03b82c4914f22bc4538327118122be1948323115d464e163826d1fcd464688a8630a31f1a4c8c6c735107945b68b681790356053c16242a1809e122a14ec29d0d6a0a82098c16b01ce04c28c5c25305b946263f98848a30f01e412c80c2a30b09740ef51838afe460637286c6a2ff02bc056867ca2fb09f40478236a2f711d48bcc41d06d145a620b9168a2ef0b3c8bac205057d0a3e2608340850f0a3c0568286a0a31c5424b9050a2e715bc2c951718fd61fe28b7c44509e145b60bc916b84b20b728b4c31106c90d1e38e871a867f0cfc0088346a2cf20b439a8696a2cb00ec1fa830b0681458e38286c10b3d45863e98848a2bf1c7c38d515d89f6153a8adc3cd21e9445e3249116a2b304e416251578f9a1fec2c886bb08a14556284832907dd454e30c859ca2a31b9c249514f8e4e15828a6c7230ad5452e416880d0c651e064028780a293085416251478e461c6a8a2c5770c79450e28883cd09dd4506289913aa27f1d94424513d8fde153289dc13909e144e62bd8024a26f1f4c41f9046a26b1f3c22947c58f461f12899c7250e3544c63f787f10f9a20e422986b3208d44be0ca855087db10ac32883eca25b15ec2bc8024a223141c888512b900a20c2894c4ad08a2449e18e8402a13709e484d510989fa4422840d08105c944960d2819f0185448e41c8fc8a24309b4115511f842a18fa88ec5770b3d41ee83d86eca2371efc3f15119842a0afa889c07300da444a88bc07300e2443288ac8391021444e21583eca22301bc03682c90322052a887c839208d44362b88632a2171c9c38d510988761372883c07308221d12882c07501ba030a881c51109e9440601d809a8e7b1cf43d450fda1fa34c41268d40a1ff15f431e50fd848208fc6a740338066026a87dc535088a13ba87cc4e91f9d15a62be867c8ac715a438c8562a1ef05f408a50f5888a143c29584eea1e7033401783e9010941ae07282f720d543c60bc81b0a1df061c29f50b98b0a42e2876c02101e20dac875c5cb0ba21b1a874c2ad21cf0c5418986c6a1cb21441a050e385f21c6a870c43b09b1437e34f871aa1bb061408a50db80163fba86cc5770b39435e12a8284a1ab102c3e150d3817a06aa868c2d701853fe60c38ff8a19f15f432150cd8a9610c2865c2ff0699432633580c2a18f21441a150c58a121c5a861c421202d3fe61308ff8a18315dc32150bf8afa177a85ec41d06c542661f48082a1170eac032508386120d020ccc54708be0664841810a8f871d143e1501784c219fa808c30906d5402e20f830906c93f8617f834e9fa7060c3b84fc38f3a1c5a7e0c64f0f79215613080c290a71c5c3ce82e490a30c3c18686c6909f098416e484d806a3fba425c7c11091211e3818626908b01b47f04843809e402a398c40d0e6120ee1249098906701b484548278bca405a40ec3912021016e020805a8c671c1c31946318e0e18c2317c7070c5d136638484d88b2b1b2c2ca45978d96165a098c06f026102160368084869f011c1a7408180da02021a6c04706990d46023835083af01140eb410f8086043a085c04302150436021810c878301cc1e0408380da020a40dc42b1f851156366845488b31b3422c44578d9a115a229c6cd08a5082e038820a878701cc1e146ef8d921bba26ec70909b9136e38484da90271c247e946f38d921bca228c6cd08a120261638fc08b331b2c2cc45918d9616422c9c6cb0b251ff641d88088f1b20ec3c647f590761ff23dec84b108d1e7e42587bc8f07212c3c1476190961d82003c833000d1d1642187448f3b1e7c3ce47898f3e1e223bcc79f0ef11d9e3cf87668eb71e7c3ad47f38fea1fca3f2c7f50fc91f4e3fa87d28f831fd43e047b38fea1eca3b2c7f50ec9203641388129017209c40547bf904e)) (q (ReplayFast.packedGroup 6 0x82c31f83dd1add215e14d885700920dbc1bd83771aae21961b684d290c70c141e0485786da215c430c29b09a5215e00b800906da0d041bb80bb016e21843ee853c856f01340248d251a2207a469e429b90ae1c0c15c8857056e21a414d84c5116e02dc05481b111de004c00480fd009e012400b870110c6359c1b78d5b1fca0d02431c04f009a01241bc8d0903da347214dc86510d2218c083829b023e215c24a804f0092132c1d9831d112a223c15a8890911f10e422a87cd0fde223a44ac2b51129223e281854e90c70a6c4348865023e218c42b8495009e012445588dd0766232418e85030a9e412422c486590c602dc15c80a910d206c442b8495009e01244478865113a0ecc44f831d24e21b6c21c920d08a9219605d80b700962192447c0b7057202a443481b10176012c44788658a7e379214dc29b0096012405b80bb0a7e334a14dc863016e0ae405488690362215c24a804f009a012470e8293020e22ac45088dd24e20ecc9338cfd19d633cc18e8e270b5a0a5c14d886524ee33ba70ec0b7057202a40d880bb0092387429f8cfa9c3b0ae4434888f856a223a431c0b7056e02ec29f886291df013c025839306f6388408f8e7c91bf195c90248cf887211a23a3c10302021d1a432c897119e23bc46f85030872041c81a4863809e01244318fa307263592431c37b06f2360242bc2b910ad21660f581ef24e60bdc75a48579f4a0ad405b80a9036221944318859009a012c7158f1f1d1607cc08f889d1f6a185442b486590b201247d28d7a90c7216415b8fa510c3013c0248d7b06f63e7242ec04f00960dec70e811f1cf5216e21c845090b30ae442c886303de0adc1c882b5009e0124430885d0246216c93f885690bb02dc05481b10172012c6f28ddf1c4e0a3481d885c90c3152c092886090c7216415b80b70152013c0258049056a06c44328ccd19820ddc2a5889d10c649fe30a83b690cb0adc05b80a9009206c443288610a963e9467d4865816e02a40d888590172013c024812119d221740f483b70c3a0a346764859856e02dc054804f009a012c02481b110ba0edc30e885910ca33140908cea90cb01340258123024a377242cc0a901720a3405b81b1009a216443088650a9609c4729527d84e20baa74cce9903ea3bba93dc04f009a01241bb83911a3949e602680491a423a6c0fa8ef0915b22b424b84ab115522b6456849911b922c60f488a983d634ea42ec8a910b90ade15b8e271162387a42ec86110b612ac42e4e1f817602dc027804b0a7e387c29e5277909e1782939c04b009249be6f88d0f023e393292fc04d009601246918fbb9bf6047c72c4faf809a012c0248d01024637a2465c8cb1f5e237425c88aa9f5f128c25388ac9197218442d849f10bd22a645484b3095e22b2454c8cb097222a2713c0bb016e1b7c29f42b791623ebc02582b71c4d218e44a81d511dd215e4318856856f013c15b84611f2d0ade02588b1009e122c02488dd1f76497c6bd82b71142217c933c0b7015201240ca81b119f50ade025804919a60adc42f88930242352c1778cfaa4bf22c47dd804b009e122c05d80b9009a497c15b885f112601640ea88ab11be40fc36e86150ad3177c2b485e0a4bf012c458804f09162374450925f10be02dc054804b032a06c46f2525f809622c4027848b1142237405b80a90362217c0ca81231d153eee025804f091601340248f1f1a4a37f4091885e9f4b02ec05b804f009614fc29e86df1c3f111424748b190d23eec4588e1e8eab075c3aa810e916302ec05b853d0a7e11dc7d287030e020ae43ee804f009a005c004834124ce49bc7438e791ce2395c93985ad115222c492f88a6a4df013c025811f24de2272933c04f009233dc6bb8d611aaa0dcc44e4e1f9f7621a402487031f4a35d415c8e1f023e499a70fc04f009638bc70f8de5070222727d2c0b701523e927ddc869017602dc05484c50a7e1c0c7dd8fa524f13eee15c82b5016e02ec29f8fbb01720b7444792771a97012c0248cd3052e352a93bcfbb009649dc0f98e2ea4f3012c0248cfb1bca49de05b80a9023e0ae40d892669f7702dc054804d009601246928dfd023e396c7d2c2b903613c9e7d28f251e1a16a47934fa59f763e8c2d58fa49f7716b42d88fba911f22540ca888e913b22b442d8195113949d614b8e6ca4e739c41c68e86a4e323740ca88a0a4df386c1c08e2890c70754431526d83e63c22935cceb03e233b2934c1f303f6394a933c04d0092396c67d81f31d214996289871a913f21744658195113d40d6235903508a1498e74d81f31a1949860f58d76a4bf013c02690718aea177a3f6c7d70fd9082e838862d0415497631c863b0bb1496e36281c6a4b30bfc1b8834ca0c700dc8315257883e0d9292ace6703de3972929c0bf015e06c2928c0af015a1a02927c3f5249b0c2c1ea524ba0b6077a924c16b01ce043a923c2ef057d4916223924386321b1a920c24303ad48fe01e8344a47b094411881c1043943ee28883c521f548ee0ca9081a1021bca91cc7cf0f2d48de20d863506320f5a91ad125244548ce40687e2a46301340f0801b018548be41b87fb0b211d7e3af814aa45b1b44376522b8dce1b1a914c03500c9489e19392258ae21642911c5170acd48860bc9186a43f0c9c8ab521d879a1002903c575240d486e3738488a433) (q (ReplayFast.packedGroup 6 0x33aa710cd271a7e07a4689473385921ccc3794e1fa31215426f2c44f0d8d35be17585510fe61e6a696c6c30561020e39d8082915b09b416382ea914f229c1c3838d1f31229e7bc83931efd217e28883fe885f07ac76b439783d63aba150c6e705610a6e14d8396837710bc45681bb0541157e6788cf706de33ca150c04f00920a846a88d61070a359a150c8611ab60dbc6bb41bb854206ec1b68ffc837722b421782a1009e01240dd885f114e157c67948a790be0124453855f19e1229e1b7885f0092157c67b41bb915a10bc15081bb06da013c024885f114e35446968d670e06062c28e85670e46223a696c04f009233fe1c28d60914f217c4534cb9809e013437185de914f06ec21788ad0092218465c8465114d32e60258049199623861b78cce90c30de443048a783761474471889f085e22b4150871b0b461c8c3808cb911c2229a65cc36d0092223c6ad48a786da229a470c1bb0a3a227c21788ad0542238438d80130012168c07e87230e4e1c0405c80a90092082c1458cb91a3e343265cc36d06de18a46ad48e1915a10bc027804d0092347468d836f1a410216113808491bb15d42ce48cb907a1bca2f0c8cb0bc1232621b86c6915b0164434445f84962112217c2a1037614741b68017002600241a0842f01fa1c6438084cf232a23a41508009002e0db41a181bb0a3a0d042178701099e227c2cf85e5063a125446a845f121d1cde39b86f2913f013c02586c50d82124a44bc51f11c5117e0df86f28543117c0dd804f10be232c1508cff112e227a150c51d10be232c150836d11ba22b422e88c891bb0134696837b10b9232e05b80a902b606b242fc0130012145c07e445f837601340248de51ade117c69d8d2303d2343a22fc45f19721474150836d08ba232c150885e88bf013c02488270a3a0a840258d611ac633346b3854508be237442fc5610dfe238425e885e9adf013c6b7889f1c3e0e440f78f489c3f013c44f81ef1e9538761be83891aa1379602780490e360be4669869f19721cbc4138d669973013c02482b7104e32e41bb8d769b07360c7bd83951efd360e1c5838d1f3d352e1ba838106fe3e3215bc37f056d34b628e82a10096012467c8d7319a2152423288dc99ff1474150804f009601246798d632356333422f88dc9973013c02488271af90ade1bd83811f6106ee1b681bb056e34b46a58cff06f60dd41bf871b19723e126b7c37f06f6013478b81ef1ea133fe0dd82b71a5a352c027889f19fe0e440f58ed099ff013c1b68f95070e33fc7bd4d4b8e4e1c8c6a58d6f009e334c7a483911e9535be391872706f60dfc6698f509a9701346a5837b06fe07bc78b4d4b83de227a696c2b703760db402780491a5a358c44f8d61070635446848cff0e4e1c8c6698ce49a5b01241b68d2d1ae60dbc6ab8cb91a1e1c6c02680491a461c9c3918cd303d234ea696c04906da01341bb83711a4235546868cff0e4e1c8c6698d1f83d234e267fc71b1973005c0048515068122866b383711ab50ade45081bb06da012400b800919fe32e46ba836f1ab20d0421787270e460adc669c0b901520a3265cccd3037523366b583e5197122f609c82c0914f229c45e8325119933fe4508049009e06ec6698d6499eb13f48ec4ce583d234d2450c1bb1142334e2ab88ef8aa61c6a455ce6f06f639c2450c04f009a228478681eb1da922861bd804d1e3207ac76f41bb837623ca44bc1eb112d227e027804d1e1649ec78448979da60e44768472f8e5e0e441c98f9e8e5f3e541ca8f98837f13f441b87cd08b106f60df81bd0e5d225639b86ec8377150c0dd486186e6355242bc5710c92164a0ddc85703751ece36286c1091d10be00980091fca03f214dc7b3107d06ee0dd829b009221842178d7291231a6438d488f8c52189c2ba85a290af215c430c36d10c121962b7859090af215c1bf81bb009a217676e81eb1e2d215e14d842f0376013c7ca476d86ea3e222f0d1330ed917762f086c10bb91db605b80a9036106ee0dd839106da0a6c434876d09a621723b6c0b7015206b40d8815b05f61c6a331c3cd0c7906ee14d81bb085f12dc25c8866884b13ac29e41bb809206ec027829b10ca358a105c097080506ee216890b03760de41bd804905360db41bb84d31af906ee1bd837706da0a6c05d80b7009206ec29f84d11af506ee2178427084a0ddc1bd88570e4a1a6434f836d085a06ec105866309aa02dc054804d0096012401f8d25198a34a468b84eb0482347c039830507821ee414c8165036233aa331c4450eda13ac331476d817202dc027804b0092360c24985b10dce1b8c16e8d4b112d198e22d84d5016e02a402481b10cc633fc67a8305235a1ed41e0466390d20654451420b86da10b4217842506ee0dec42b87190e4a1a640dd829b0092082c26980b7017614fc22d80b9009a012c0248cd11a46387c67186e710760b746a4420b9af645bc26441bb853602ec05b804d0096012401f80170a7a35ec6928cd31b06092c2d881bb19ca01bc0b582990f5e1e4c331862b07ba35bc8d6845b09a106ee05d80b70a7a0a6c2688049009a34946c185b1009e012c0dd8d4b0416124c37386e3112d082e027804d00961b0c36285e30562225a0ddc0b7009201346928d830b62092c05d80b9009e012c00b82bd05ba34b414986e703764904249876d0d8a) (ReplayFast.packedGroup 6 0x47f68fe8800a74b145c99f4c0988723022509c50b1425415628c9054a7470ca49754b9f89fa14245cf52df906e1f3496f53a183be178a9cfc57b0b454e7632a939b865246fa509c4fd0a06284a9ccc4fd0a122e9a9cbc7f50f2d4e5621d91bea7271b4461753918652455a9c7c1cb1fbd4e361638848a71713f42848503173949163739244a71328dc544810712794e1e36f86c6a683423c9a053858a2a15829c1c20522194d569aa8800a703142438382c724e54dfe3f58834a0e715bc3689072a27316942cf833d2271423e84786a8a127424c3544e1f832a387a9bec79d2109486e222921aa37f1b348df537b81be1a929bcc7d50eb604b29bbc25b057d4dd616782bea6e7041c9b8c7d50eb6049a9b7c6e306ba12229b6c5ff244d4dae30986a0a6d3196c35352738652192c36688490f1e49cc3e087f507de08947d15243862e490a9b3c71d0c2e1a82606c49b095a30329b0c64926c14d9613186a8a6c70b4c1604bb19762195c32a8a6897632a8432c8bb0a6c319343258a64a6bf10dc229422d9fb208b29aec5a30b3e18641a049f193e24d744f7850513fd4d76283850d171927c628485030a1627c29adca090a1a2e529acc19110a548b62f4922ca6af192c3248bb4a6ab1f4c22c53538da62c529a8c3190b0d4d3e16782e2a69b15d4305859ea697106c3535349889a04fc2785161865219547854c3da2c2116260acc3d092e30529a3c6e30bb14d16188841707ad4d0e1d78037076d4d0620d8680a67f0504162533d8c921ef299dc2db057d4ce615f817f02814cde38385710c924cd68028592a6671b742f15331832206344ca532f8dc6178a958d2b113a94cb605f82dca65720443fa9224a65306ec45b5327837622ca992c88f0b494c8e3ef913ca60f193c9835321895a1bca98fc42d0c0e1a4298cc01726314c762238024a11b4234823510d8c92443298dc805103d4c6605d83dca62f0c641ee51298a3220dc3e69128a6131c1c2b986d10ed24c2294ec4570d5b1f4c40046aba53a1aac35686332466137294ec8312296410494e5315838a167a942c6d1250a4862989c5ed2459481e19b9206a6230c742ce530f82fa03cc0a0530d893647c2985c5f90d254c2641b86eea60f17e4982c7bd260720dc3795301a48a0f7297fc31d08ad4bf63e98456a5f7183446e52f9901e208434852f78dbe131424452f598222dbc56d899d020e4112952c4af25494bce36f9244a5e3128425b8b4ca5df3fdc36352ed804a1cbe22486c6856f0adc39752eb88764424821d04308a14ba6224811122a14b9e8ab8836a5cb1c8c2b352e3a0824422970d13708b14b7e2568458a5bb09f411d52db817a06c2811d0230de54b6632e8bfaa5af187435452d598da10b45c252d3898e1582968c83f1f954b3e44a8450a59b18542ed52cb866e168a964c33908054b1e19e85a2a58b05d406152c384fe40d2960c33d0805452e383914aa57f193c38b52bd8c8e316a95dc4ab095a2e0a95cc27122cd4ade19388c0a56b093c14652b3906e1bb2958c18f129d4abe12d86a490db06ec43647638ec60522956c6cb24e54aae2fd9226a55306440a452a7895612b424b8b5ea54b12ac24b895ca54712844bb52738e0e19242b8914aa4d331ac3278c56a477096c33e4199897648ea0b4c16903313c2e2f48f0aa4ab49a492a50ed883e43b2398c0d30e613e8e32492729b0705d47d14085805a0212430c38110c1352e6a58d82a3b713f48ed52278c92489a90ec511243942660669098a353094c8d451138ca2444a950c245040d20ce0148832a537144c94d4425830210923e2c0df0f89082e28c820a9183192446052198c8e48628cfc5e7233d213e0c3884ea32b144c8ca50f781e643da6e3c6c91b8d3dfe2de8f7ea1f3060487c502d8c6e40b294fceb1253e027289dc3d907ae0c5c89d529f801e004410e80c107ad4a7635d84dca53704e42794eb1815a02bc10e802307ad34de210825b0185342e69b8d0b03de3ac269bc1e903d634da94cc42b0a994a5e41c86eea52b069c91152939fb208aa948c78304554a3e2f581cb0cae45ca946c25103c94a2e2f581cb0cae07fc8b992898ff61dd2943c64f0b214a1688a9046a5071a5c8c686f2a2db0bbc8b6528185ee3e7a93fc42124f7061c29e52778f9a114a939c329118149c693892730ca2193c5d85273a4e2315432a8bc0a4e3191c32586491765499e0728562a4831b9c3728366a41b0dec4535205970219745c251ef8dca15d42ec48278c0a17c45bf42b7856e209a40ec0e305191cbe15b8d77103a35f215bc2b70e5d4766303860516ed2fe65fc8329177900ce06d80329fdb00d47f651ad80b226d28d5c6c710a246262c08024a06b1c9435350278b82495a74cc1c1204d0e5e74c81ef072d109620c84249ffb03cc3bd4fa58b060f2c31e4fa382a647bc0a04f9f81ca06ac0d8828d0cf3145c8a346778cee030433c4f9d842a08d27bfc6c10d8a416c12881e08f8b08c43d1c03b01310cb61c183e9005e033420382ff0f8a49643d487ab0f461f1c19684af08611f161c183e9005e033424e84a3065a1f142184f49893a128c2548bea820b0bfc20383e9005e43cc422873f020a1eac1a64f1980ce0194057801106c53c3632a85909e171b442b7922f0ddd3b7e0f48cc29dab0dbc6ba4e6f89fa10ec2284e2783d2)))) (q (q (ReplayFast.packedGroup 6 0x4c6ca1e45efa75a04bc9df84b90c2e18342f286cd14ce51b453492d50bdd299e3668a6927ae2f74a3b8bc914de2f1457f82c714cd2f763668b8528f24b5225cc2b90972146496091e917ba0cd498a82bf058a05fc09a9139056a0054a0144b989722ebc25c8b9709722e9c9eb82b909724efc5a584ab0d9a51ac9f48a6f15fe2e6c4ba82c70a3e065490044b985720f7ca37812f28d612e45f683df28624efc9eb947516c62a2c58b832328e60b1ca21547587be50c421d8b6f064651cc97591bf077e2c7c1638a96a8e71264259898689730f7ca35946f025e4efca39947b16b2109c25c546b81f651bca02947528d54c8e15a94028973127c9918bd6893f127c25c8976a8f751cc1ef82b928de04bc9df93d728ee51ec325865914b151ee9eb82b907be4efca37812f28e651dc36692b928f32bdc1638a5ca8eb111ca3a5403a8260094a0180b905ba0afa95cd2b910624104a1d547788761b341ef83230956114497587d327d20efc4248b35058e2acaa39cbe328e62d9aa3ac6df280a1b1aa39c3df14c20ae49df83230956510ca36cb1b058e2a4aa21c6cd27ae30f2825c323084e12ac8258e6ea573510c5c248298fe620a2814c4410a3e40a27e3c4271c3d299e38387bd1042299c21592b894cf3f1c526946d14cd3f1e1368fc70d2610b432e8b44a8e30c8c8df546fa84a4f04007802328d70d042d0540b97f62c3c5408c0528d62d625eed2c10a32502c9fd859c97530a8c15f45ef97ba4f5c3de882118da2e1463185ef175151ae2f7946aa87b2e5c5f18bfb180a0efc90c52d58e0e29a442487e50f7a208496a946f28e251aca1e547195fe50ec58d546f979250ec61b52d5a5aa2a028b5c2c522d60b02a36c65d263d51ae1368fc70d2610b490252d58e0e1ef44108bfb161e301432e8c9984da1a4a622d2d5166a2acc636826d19312ea655992d5166a3f1c636481f867616823f5c7eb103d2daea188a971752311413585e50c36459c2148b6aa8d32ebca1d8c28a8cf0c7439b54658a2642daa31c2dd058151863838c6ea8bf10641eb53ad858a0b0412c93aca0431b4c44a9020a8bb1c1c3de545b86ba196c9a354598aea514aa2bc619271551463719450a8ab097c0ef477d86ba0eda103c1b9000e1df4103545386ba4d1a986c6d3261951461ae85dea89f0654175544d849e0bf2a23d44708a1512e21d83bf289312ac191842708a20faca23c7bf0fa1511613682eaa88712ac1919394a883510432c864b14f551065c8864d14bd204e21d8812a87f44245e583bf18dd50f65378a93287710ec7ea53ada75a0874a1cc00f00460d02a1bc6b3237d4e2ea12859ea6434e2c9eb93e9264150d62ba9180a6431ef4a19883726414f5e38393d6a8674e2c5b78c29285a12c49ca4a8d8c122dba530ca8d0c9619345305431a862192c3268a62a8632ea432c8a96a85f17d4a17542d975e0c8c5b753fb8af615e49fd541da85a5072967c4ad096212d44af5191a3221bba35ac6bd0d6a4b3aa17c60916a54b0628c8093258150b625784b316d950ae5f684b716b150a65f684bb1309509e13582288e6f1cdc22a5405826a04cc09c80770af615e4804940527f550962bd93c0a847465422285370d8e1b9c8b582c4a8431b445fd541f84d20b8aa0ec99b12ce12ac4c154178546505aa0dcc6f0c9a2ae2234cb1515ee11a45975411883214faa07c26d22cd4bc604691650846030a953d411254e4bc4a0752eb89fa4baa98ad315280550667d88e8d0a923ed2a0bce99057d505600a81c7042e030aa08d417282a5042a01d40327f5505e5e68beb094a2d3aa0ac49b09622d6aa09c07700364f02a08cb6d0932303aa07cbd5093e2d5aa06c6d50da22b92a05d31907f14c8e844851f264550262b9865d0c61501e36491f0a80b14f444f540381720872a00c24f01be0a229ffc07700f20b0a9fec4bb094212dc4ae53fb804a04d49e053f9a7f212a425e8b5aa7f3257c25289869ea70b847a953f78af6071a9fac1b102bd4fce06080af05114fc6384870718653f8e28f8fe2a7df09b417153ed849e0872816c2bf205a1b1a9f4d3e90c964fae3268a6ea7d32acc32c8bc4a7974f2c3268647156d4f9e28f93231f894f967cb904694d329a4325864d0c8e29aa084c0430211387e25c8e1ea79b4f34326864715692e865d0864b0c9a29b25d0cab10cb22f0a546ca8d0cb22e829f1c12f1fa94f862ef85db27bf107c1b153dd871e0faa9edc18705814f66358862ea7af1c2461a53d598b20ca45e253d38f9e208a9cac70927294f463de879505d54f3e1678fe6a79b31ac3298ab0a79731b43298ab297bb140c27d8bdc94d329a45e08659155d29a6328865314d13e1e7c386530c9e2a827cbc6d515cd3e1e62a8657155d35d67c38f9706ea35d29e4cab30cae3162954c8030b25309e28392a8975b309c27f84fb1759309e613850517494f1e37285810d8d4f1601c80df01314ef636286c327794f0e1638e1ea7830b14160825904394efe9df84fb0a0a2e9a9dfcbaf09fe30a29dec1db0bc541ee364907aa0f341e482353bb9fba1bb29dcc5750c1616729dbc21104714ed637186c6a7670b6415f53b197c613fc5cb53af8dc21b1a9d6d39f04392f6627f89ee93fb27f427d850113fd27f65ec850713f94eae324919b24494ea632b87bca74713f49d153a7a44a) (ReplayFast.packedGroup 6 0x168c2f2831d25be1bca96ac7350f314b46366850326094b06a3385a2a57313f421d9219a5fe168a8bac2cf22ea08a289ad4572759299e1368a66a0f718141389282a09706544b54a9995322fa2598cbfd155e2cc44d58fe38d9a135a5d0c271147123163ca90848d2b0b1c7f142cd859a2e8428c833720f62e841669207118a1a5462393cb153a2fb46258c43133a17b4368865d04d612d48254ba1918a0b3489a8619174144d64628c29277e231434a8bed189610ec4ce8605096a387a612ca9d188e50c49eb826d058e20c48209469025e4f3c16048c5918a0b3419b8c24a097443c4118692984b14641fc80fb28264c649fd85a2951b111c1aa831a918b1a5416688c5151a18646124a8d94d22acc5e28c6d1f9626ba462c695059a2a3430c8b6b271604bc47488c511aa0efc256943b25d61f8418e910f27721b444804a8d8d2a29a45468c3715262e9c7e58992951b29a49df8695059a4f5c5468b97150230144c28fcb89762f72546c43b095a2a34825843b179226cc7e587e1287604bc9b18aeb0daa1bc27e5c4ad22692a362568a690d9248645b184ad0d920efc215928527ce2a347e5860f13522cbc9e18aac9f9712b494286eb0d924ae47e5893d15122ab40ca835d0aa24d1c3f787f10cb6203c9ec910e9f973f2c9e1865b131e514c4d452b9965e2c54371835d0bbe505c15d5219887629a455b8b39058e47028e5c7d308a51a5634a8c6f059a186c612c90716d51a5634a8c2518713f2e13682c723953096166861b11d22daa5d5c3371f951a5634a8c4d059a186c5d0c8f316d5299e1638a6695331b345d58b2115320b1c1348a6790623f9c82082cf14ce50ea34ac2cd184a1a547f28721180e3f943908725279a481c55c89b518d231c413585f10cba1a4c41087cd23b51a5695c8c07257203eca098ba1059a2f2c4878ab9136a4fec25792190d2a31c430c8b6a8d2b1cd41df84fb085609ac9f38c230d2a179434b52198fa2476a34ac80d0e6a486434a945b18d14ae615c8c25859a309428c83371fca3f2c394907b8c320fe498c8b6a9f97186c2d24c2589f60b349eb93e9184a2cec55c8c07058e1b34418871720821e74a1f812f0582515c16793ef18e13096166861b01f62dac00a8013002e02dc9914b6395fe29bc26b8974951b03eca099425280a238c9fd452396722adc4d984d7858e065425cd37d0e2d12de20c83d8859b12dc61a8523096e12e426b93d7188e30045c282cd25762f141918e6f0fa64b42291c4b7097231ba25bc4d70a462a345b38a93185212dc3268609184a3f943928b63186d30965b38fcb106e1f345f18503096e2e9c1918458963f09ac3494a8d8a4612e461c45238972135c9eb8b1f184a0b345468b6f17da12c421d84fd1c3d0b367f2872527960b7c0a1907b0a460b3460251e9888e1b1a291c43b1fca1c9483d84fb23d10b362168609096e13ec36486f3250620dc41e883f04ce09ac13987bd0e6a1fcc4468889059a4c7c2a684150a461d328f4c609096e387a83dc4fb16b22e2421d84ad2097181470fd1c70de5309625c84d7163e30945d78b6f17da0efc19184b11cde4bac3e9812f107e4d8c7e48ada984b4fa49df84b909ae2c7c70f8c25096e412ca258a8117ba3012825c4b714de2f243048b63885a2d8a70fd3e916b229745a584ad17ba2e24612c7250e36055c9d64bdd88562e763028b6384d64a0a58fcc4d17162ae44878c07283613eca25843b09562f2c7f28b6b0e4a1794638842d04d61a5c93b88208d6b0eec1fc44d78d6a2fb435a8c470d6a12e426b93d718523f9439484fd189a2a745b78b23173a193425885e50c162f7235ac6b518021ad425c84d727ae2f8c7f2872909f6301c5408b59161e2e7432684b7058e1794305942120f51ad625c84d70d6a30d495d85031fca1ca421d8c6f170a2e743058c63238e17ca533c12f05811ad628184b909ae3f9439493d70d6a30e458d8b67152612b45ce864d058e1794305939320f51ad62818a6728361934256888b16d6179430586b494cf140c07d9413163e12b45b18b9d0bca182c5ee88a3165e4fec2f988370f9a299c7374bdd8d9a1ad416393048d6b10ec36680fb2826222c55693fb2612299c35a4b9d83762dae07d941327f6167a5b1c6cd28f21e3c9ca910f063a1b449dc8b80963f140c59d8b8b1572243c25582c727f64e54533c31d0b45298609782cf0581135e26b8bed09ae50c425c8c4d153a2c8c163943289af4efc25c93d7163e4efc9eb8a61186a10ec9f48bc5170a51dca2484d72095298653385e5277e12e49eb8b6314c22e9c61c8b1b16ce2a4c19184b7058e50dc83d4b638d9a299c2f293bf09724fa45b1944b15fe2f2c53782c726412d8e3668b8b28f24c82533d3bf09724f5c5338b1fa8822e5c6038a8116b22c3c21386c9058e387c4c24a678d9a4efc9eb8a6714c22e9c58d8b671526109c1638e1f1325299e07d946f025e4efca0993d727d2299c255947715fe29bc46282c727f64c449ca4a678d9a51e495c8b4a89730ae425c45ef82ae1c6a25cc4b90bde1bfc7f245ef8bde2fb42f784b90c2e29a49df85e527ae1b345338b6315162c5c5ce8c25058e10a4a074a67a7ae12e49df85ef0d9a299c9d6812f175e2674a168b6f077e12cc9754a678c2e2c7c54b82c716d517be25c86170c1a17bc5348c012816)) (q (ReplayFast.packedGroup 6 0x39ba409d0411025459e21d913491971ffc465514b8652116289ac4ad0a06387a883d32b279530960e58c250de529ee32b864914f53f1e3768c259fba479a4c3c4b50936261a5b1d1c70dd92c5e1938b4a95331ab47d14a8b90061de47df4a838d5a2302145c7ff23cd020e14582cd187e020c1458c4691e31c7438240839516020c5b1828b05722a7447893bf0c9230a45f68a8315322c5c4b68b41064e12cc9ca4b178e0e47ea54cc707281e2a62588c35d0bb92a2e5b1828b057223c454e8519068e192438386cb18522a2c5908be909fa2be64168787039609a48ba8b1695173114541c1cb266d23c654e82c71645020e15c8b630d960a2c0418c250e3213e44788a83262a1f9415a8af9162204bc8b59135017a02ac05f86dd0d021be414286a295072a2c5318a8314e930961458b63010623c4365834715f12c46a348bec95f34efc6258c2517d923c657c8b0281070a2c54e828b16c614641a38b231f8e0afc1028c45058e0f7c2b886490e0e1b2c0a1882d0f7a2c448a58787101a1e549e58c4b288a1984404929302ce23c40e780c9220e020a7e3c2cf1622311661484fd17d92c4632487070d962c5a541ca83126612749604af996222be424e894c962f0b1c1348fe695f32c5c9608af896c704e462282b916c53ac63fa919e96c704e414582c12782007c15a877b1d624f3c265922925e9299e28184fb17c51a5630a90b088d314641a3428b85720b34145916708d22ec4a02452396560b1c553446994ce0b348b38bb105164f5c9f7941b0d2a13ec3658b630a4626cc4d78985281e11a2291c52328322aca291c4fb0d960b1c291940f1f8e2e145ac91fb877e49ca34ac6cb25be47ec4d7893d0d2a263a8fdc4fb0d960654a0e851f094648042a782c70fde2acc3ef91faa83b13ec36584d715114b7e27d8b9b14de25d428f92dea8374fbc36582cd22ce2ec4145941aa5bf065425192dea8374f5c9df8a9309ae264aa07c6df098a40ea9f7d1670516503a533c2cd22ce2ec4145940f277e1b2c9eb93ef14ce29bc559893d2833502c5404a67858e1ef43ca9445032a25d44d78a671309503e57f8b1b166a255c587940b895e4b028b3d167059a14641a38f87051650169eb8bf50d9a4df28b3c28b0a320d1c1668f8722ce1b2c9eb8c370a4713ec291540384e217f434951df858e513a8b3c28b0a320b341a38f8723be500c9eb9167127a2a040ca84af280a053c14382710bfa398c3818e66a80b24f40ca82c1059e476c3ea879d04e20ba28b3c4fb0d960b1c13687bd10621e548209445031606544c29167102604bc162815f040a01f494951678d9615242fe9166a8071b2c9eb93ef9526264c0ca82c717c6140c3de879528894cde36585fd266d477e4ab828b16360b3428c83471f0e2cd42b88a4b161e476c3e887ff0396477a7c3cf870c8e19343248aa2a79715c4318537d96562694553937d185946ce9ec91e685173ac409c828b188b1b7c2228b31a3664f02145c13927960b041628259040a4f04007844b086e500c28982cd09960ad48b58065015602fc9ed81791fca0d1c145836309e61bfc1dd82b716f24fbc5ac8503254a114ca0c87d1101a443462285fd1661500e9e78eb0a7f7144c09c914109ea4f6ca084eb182720b1475893db056a45aa9f7c6491f0d4f9e383900524494f663c48802a5270b1c1369292a79f0ad4932851302720b048b580ab27b605e438086ff109a13cc0af83f507714f2e09c910322820f149e1d3db0a7d20ae4158696a75b041c02c812b0aa21fde3ad87f6a5134a241015393a41e1a5a9c6c1071c0d4e2e1939394a6fb13ec26b537184e2399a9b0c5730db21974991c1d50b694c8620d924307b94c6e919862ea5ff115c3569224a5e3041c09552eb877e0faa96fc2c724014b061df83291cde4bac3e8812f101a4e0c162469588821a5295dc32927292ec69b08bb0959b2b344bd8107179d44d69e082c5003e44d291cd0410ff14666873836aa26b008c22791b496d71b2c99b4b4d865239bc3568598960f0ca49d348c9891a123c20e853c88d325d4a258968859b23245f682cd0272509416093c1002a11a489a8fe516d60bc42d186ff066e508c953449f893e2d34251895a88d30b3409c82c1058a096410293c10046005416794131192509489a8fe516d60bc42d185e50dfe0cdc3949423269a1a641b382bb180e0b6c15386c7086e300437988410f3a20d43eb8837101e2a04583851d08d226140ca9198960f193428984f325e20eec0af8633031615cc8cc8b06919348e41668139284a0b0498d8fe505e2168c19b88c928462d6a464c2cd02724c6c7f293c1002a2dac37f94250bca0b0417892390576313415388c925812d6ea398b5b093a257a91cd2ff0a060b3409c942505824f04167801526363f9496f8b6b05e2168c37f831d066e2cec4d68ab1257606548cc923908b14c6e1669135827244d4160851326224c6c85b5319815e14fa758c51309e644ec94f8eb1017e4fd297fc2cd02724c6497f82df263644d4a32531f832a4dc297fd319059a4bfc09c82c126222cec98dd3ad0c364e2a98cc2cd02720b049e0801525fe140c36694251fca2dac17885a30dfe0c7419b941d08b21f4c59d8ab9262b1c1c326938ca5ff4bfc16653118a264c26178871aa5ff04e4a1293c1002a4b7e256850316d6) (q (ReplayFast.packedGroup 6 0x5467c381a5156205448219399227640ac5478bc1155e4aec6184a8f951e4b045e44a8f8d962e8c547914b262940ae9eb80830a8640ac0a181cf15264b04537513b96362cd49608afea0874f5c0a893b120850546968815109fa30dca0e84fd22762a4a0a8d1b3260e31b48d99307156e46cc98393d70d96020c98a82c70fa61f943c78c37272a443c18e86cf0da64b7c9c58c2109820542983d30720572acc9eb902aa60f17e49eb80830a86050c0e78a930876505498393a70d9e1b4c18e8a5d1512130437988370f9a1f7c0a892dea3672ce459a913b149509d621c8274839f0b1c0e7826d040a4dd48d953078bf22d8a968cc011502301489dc5710bf2072c465504395022c3c602902b858e3e8e365930695633e1c0d2813905820b1412c8ab12276518c1538b31086e3e8c8159042a417072c404504398da4f542fc8736a05704e416082c504b244eca3182a7166210dc04183fb20562adc53785f90a122c1a815c6cb205614249688b9aa0574b7c3e9883f262a4d4c8234fa39802020c1fd8bd715021b4c9054ab182720b0416282590dd6005416d82ba8a470ca49cd41a581063e8c0d28bb127de0feca1b9043156230cc21d902b0a45472e260914c8a470fec9f893cf0a45410e7d181a527de50dc041940507f714ac8ca41a59f4606941fd502ba05630cc21d84fd01061c9c0d38517252a15ac28e846f08ee13045988b83025e410a1fdc3fb180e40ac61c843b09fa020c39381a70a2e4a542b5851d08de11dc2608b31025e136c3f087cf1cde0c9c5c543fba8c249cc3659311180e472c5588b3318660b1c27e843b2381054621d84fd0a2e04bc26d91090a3a0eec2b1815107f5472e041942323952a0e5418e6ea397301c9888c390876472a0d2c2b9056a0694160814f287b020c38f84c32877145c2b541a581061c7c2618517034a50948b5814f0ad5069628b84c30aca06948b6540598724b045e54fa3a86e50149f7943b1f4631baa1dc50917953e8e55c8fa3179550de9f78c069f47072c7d1513b8106145c05f852f22764a6a95dc2c72575452e3e9914aa80b4fbca02542582664f6aa02d425280a020c3938c23180e30e494a851d136a47541598aeca3ab13f421c86db020e4752a12d42518dd50ce9ec822ea86319e404154258106308c60384392396508e3918fe4a843145c38d51cb95722cec16392730d9631c41368781187213f48e547818106145c09c82c1058a081412c80150a5e067c94d815f077601f488687810455507661a84fd1801506e0a7916aa83330bca09c6dd2825410e193904309b54e2e59c8ab717120b1c9c55415864e17ec9d354138e3e131c82c540b815e1502a02c13905820b5416b8014a7df020c9f2c51722bd472e8e59314802b504c0418139278240bc00a80c3078a14b494d53cfa79e13f427f8b94a79f2f842848ba4a7370c9c5a4452397fe2ccc5e182c727350b3621d844117a90a2e9198fd481070b341458c3f059a0a2c62c828b059a4f3c29182b305160b340418ae0a5bf4d7c598408381061b54166828b0a464b7c815937d97ea30b437889a4a5bf0b341458083182e2fd44d28fd1a5be3f42291c52301060a2c16693110e0e2a9c326937ca79312b425d897aa6fb1b249be53118272111498845238a46140c14582cd17e9148e041870705160b349e486c90a461ef441b8c171fa226929e7c50317e94f263268aa6a77f12845e7538fa2ee0b8a97ac6e30d8e46262bf91889f2f4f1c012428ba5ea0a2c7cb8bed266f12d44ce52f59f2e311c97a870909aa0a2c7cb8c45153a4cdc59182b315b64db636a920aa66f192436582c70f7a20dc30086f2a5eb3e5c99b92f5188d4cde7cb8c2902721114815931185822cc41539134a5eb0a2c7cb8a9d18224b4636992d0a5bf20dc3e691d6a5a3192497a520b8ae2192496848cb9196164a8b3d20b106944d609c9135232940aea09813927820b1474c902aa26b14dc8b54fc78c923f1a588c61316213e5e1669167262244d404192df1f2d459e32493c89f2f0acc8b38c351f2e4cae37889aea2cf0acc2b8860122ce2a4c56a86d5271d4b7e96f9134a62344d40418a7b18022a04159898515a212ec36a92f58c02072c7e352d18c024e3a89ac083059a4bd49888a6727ae1b2489a92d115662cd49e484d7135d4b4625693d70c9218049685135a62251b421d9134a6232c3c3648a7b27ae299c54084d713094bd604192f50a0612b4988813927820b1416082a7236a10dc89ac60122694c4609c82c5040a144c041916b27b6450427984370776114c3e887d3101a20fc88693e4a5eb04e416082cf161e2a0416389850c020662041c2cd01060a2c62f502b82720b140e2802305820b5c2899195088a14d427a941520560f5a949c35d075d0a2e041828b1899471e3c187948517020c55c91c725264b7c041828aa403111c2bf93b49f470ca49aa8fa2851749cc6378c39136a502c5e591fb18e248040e585fd05161f4296fc13926220b02949d1c701062ae404192730d964a4a956c44723054a4e28194611676135c4da52738cae19245585201a3b626d28fdc7251fc9471e0418c06839f0b1c95686570ae21b2c41888050c6210443c787f526da1ef441085f904da467c94993e70d2e073c066909906521dfe3bf8430a3671b2c7f3519f8bf246cc40451758d5a) (ReplayFast.packedGroup 6 0x9a45c58c4d1226520ca258c690bee212c201871b067a134ca1f82690d3e3ad46d49229237222a2425cc070a061b3455c8b3b058e2e2c9ca8bcb282a1964213884b0e360eeca159461237e1ef489e9374a85750ac8a286991ea91cbe371872ea27b147489e53fda8ae524a454c26911523bca9fac07700f20b12425c4270a0651241f586b91095479e92886a49e5b029c05893f492ab25545f68509175d06fe041948d037e182c33486a4837f15dc0df859e9d5301eca3c41bf81f6520c07c935d26521c6c2bb85e50d32134c379863f228a20dc420807904361f343ce802507a60f2c185942d037e479c9fe94729b7f14f421293da9b5336a47968dbf044a3ad26d4cda90442089c6db4da99b52088c75454998a061542a46d48d0105525e05380b30509525607281b0a927169407d8340a69f17745e89002826f04dc9a75491888a48aaa10c0c12841523e12782550c7d5236a41942b8aee50aaa45c03700c9522630586a8a72b06fca0a939482fb05f408b54838a2e020c2bb9483290f14642d193f102ae521615382c0a9074d7415d5067817a419a86bd25121ad4e5655c8bcb180e4e5461c5421815e0a129aec72528424d7284cc02f2131520617782c0a8ff01646ab547d86462e9a9aec72526ba1c6aa3cc30b00494d76a2594770a32144c9a6808301f60acc2bb935d09a6055c2d1885106160c2416086e9228a4244a3c547b801e008c9ae5479a4fe122aa3bc27f0475512ea25947582ba44caa0ad4151795479e5408a6f23ce2972a39c98512d2479c4ba546f862e0f52a0fc2c7283d502e055940aa8db09740f0546b84c21a02a2dc41d06c9512ea2585a30af6516c03a9329287b03eca1e53058d924c12a34c5770b45519e1e483f8a54b14641e583f8837f4a940df542d98522fb4a168e6ea8cb4ca4012546386e6358a604c2cd18122f82a2dd44b0af2168aa25d1650cf2512c0418577228a516c2cf5395858e4e52a2dc15d11214e5632c9394a8af15e42cf544b8076025c1a0885102aa0b0415382baa88b196411754438bea2e029fec19521094fe69fe93f8988b299c622544181ea1b1a8dfd461184631bc21c864d237d50fe2cf85790af650f607c8024a3e31b24a0691f088ff02fc1b2447388fe11cc3635375888a4dd277aca9d1526147c5444d3d9a7a3bd40fd8d249a7b07c40f98d3ca86f097c0f0542ba1be167aa11cee31eb207a478f49558a0614145cb489791e6225c474419f92aa067aa0ec6e70e5d17ce2f992cfa59e50aa150d27f0a7a14e40c282a0a82b2e2c1918c06a54b2bdc57f8323161d17ce5c58c07095631320dfcb3b165e2bdc5878b1b037e17ca24fd2a5093d50164c9851f131d4fc601e90e4a7df025c8fc53d5822645429d8c0f10d8d4e6e0bd853ea71714642004dd1904e2df42fa8b86906735f44198dd0a6eb144c277536d921e17d448051e7884e479a9a9c08b02bd4d3e22684f0a6231b4c3688c18a60f09541465039842a45648cf9038a3cf0c8c2558f84a33f0854868c097047140e62bb82150c7e190c20d83d50616168a580c2d521a12bc609982c295df022c13e823692ef264c2598b6692972bbc4bb84b30932252a577cb0115de129c4a44a71a7324ec20cfc19f161925564aa849b12aa12d44a54977928e127457847818012005c024804f068a0ec20e7d1412536112c1eb401582a200540418517092a1c9c81c40158106508c0a8801514e21e0200ac9771f0e05443c092df233e12d424a801527ae020c2a18143136612d44ab81cf09fa264a8cfcc05161e072c13682c70bf2479c8cf8803040a1e749a782be8f0325dc7c3878102a143760c5856a986710741db4c1b895226024aacb01095225223c0c2b51572125400a8083056a518436585170f022ffc6358b33135a30cc163849d087613f460d88490e2e1b9c86e419f962612744aa401582720b040cf82d900291e0624a8083056a51843658517167631c460389b5058e09b424e8781184630e4373843b09fa212438b90dd8fa61e74a22818b0ac6115c298831d26020fe24bbc083284625da527ca4f096212d44954a4f949e12f4497497792ee43740a892df950212d449e4e159c2a12c4968c4b512d138565ac84bd130925de041815121ba125470a8563284a45ac4bb8a71980212d44d7497794e212d44a289b30daa17e44bb4a71a6da2b424bbd3ab063a05540d944a5894a29c425884bd12ed29c62528b59096a2572252c49b094a2d62498ca71093612d44984a7194e212a4497419f81064f6c0cf8562a5770c9c9f3513b936a12cc5c54bd18dc6176a5aed2bb25a244ea5aacb55135e12cc24e8b5c96ab2f444bf84a716a94b0696092d112d212644c752d1896612745b052c196b22f5c2538984a5772f544c184a716ad44ee4b38499131943760a884950106437470a943d0ac6301c28e942522d631bc09783fb15721b2c61c84fd0876136c3f29315167543760418e150ac650948b581390a8210640aa8ff49c2b44ec0414a8794fe2a1c24e893a9c273854665837b1c25122624790dd09114a4e1db93431fdd46ce36a8aea90f706ec43d5043840a410a8a5c13909e944ee0cf941aa0870eec319502b815a02ac16e4c3186120d9a5e0c5710c5d05460a88ba381062ac628b910a82a350c40a84aaf8c2613049494a8f8dca176a0d2c7071801))))) (q (q (q (ReplayFast.packedGroup 6 0xddc7c64cdfa2f645e424387048617447419f834306163fd442f853c914f002c00e9537068510be66f955d1ace229c38e86a10cd2423caad842f1e1d557638e8d5f0d51337e38e86a91abe337a936c0e300d1357e071806699bf4ca438e86a10cd6423c35493f5234e19a415b926d1ac233cc1c28d51068e035c2a984df2ab6357c68e8405249a14f429c927f030a060422d8d45199a20ec66f526d8e3a1a848478669114e0e4caad926ca49b144488e833e89bf0fcc26f924caab74474aad81e7001e008c1a1555b8dc2078400790c6aab310ac2a855578872126c22948498d9206340a4c8490eca052298dc3bf0c964c6c26c55558e323cb2482c50f0e3523e6327864711f254dc48251938ca6464aaa9c07500f208daaa8c5e50702229a74ac1f303f607e474a554f8882136aaa6c5ad1ad1552e03d80790c851ebe3d78f90aa93111427b55478e0e192c28687bca95f52bc6f153bba776032aaa2c23104a60b140bf80c2aa8728242818a1eaa83141c2818a00aa7f54eca9ec211057d54ee012813f058154e61e2852d09dd54de03c807b218154d610a8f9d2a6708e406f809aaa630b2c28387bca617193c98553d98cae08bc9ec8596aa5f13042958560aa5b0f1c31e519d8c9e4672a95c13926c554a6047823a8f4f1e9c3d053e78ade473a5f3c64927cd25f65f384bb12f9265e25684b5132d549e25684b51331549620f83b6a91b52343504989896a2622a02d4051339548e37282b0aa432f44997835d0c514c8e36c9322aa3f537494686a2a32315cc32e85ed23215476045823aa953098ca54551b8396215aa8cc31709ce0f72a8bd3b1004954568ab92b2aa27084416255119a1a0dfc768550f80720282a86c2c705c5542e21486969e8b0e1c7a25509a83a0092a46c42129194e4e9c98598aa0f0f3494d53db83024f6a750c44528dd38867108ea103de07ac75b4ea19d4207d477b550580825412068c0d101aa036467b55058086011c666550382d6058c66055018a1e145c0a0503790b610e481b54ff88824772a7ec6d523c9212e2be884aa17f19a487f4f9182ce035c14c4f138d9a142c3de4f079e0e3c4c7c885b11f593c1e85f8f070b523c5285fc5ad0b563e4a632c67d217e19fa627cc4f18c946368c68696989f17d43008605189d31966328c5b0be23142632c5eb0bfa3192a7dc60318b553e6130867ca96352c4092811f1c0952c6a7c8cc69987330c09294b0a9f3048469d4cc39a1e04846614029805200b4689524d88324932a7bc4d5028153ce37586289bb353cc671811f1bb137560b38dd4869f0c14206834ea9eb00a402d54f3824a048465f54f1877613baa77c185023553b638f856aa9d708c40e354e98aea18342cf42578382095c0ef417d81da41a408a40f5a972079407a80bd022903ce079817ca9cf539c5918957031e2772a73d4e7144206344ce54e7832a064449354e584aa425c7f44f7f9efe168a866c3772199211e1d38846a9c7534427a84f10b42517e185945e8a9b1054205854ca9c30f3488154df81da0462a6ec25f03c9536e0c1811aa9b314b42b054d7896a142ca0348558cd621528aec51f22b94e2e38f938aa9ab142c22c435f8afe0d7c2ef51bd8d9646f435886af2669534e87b8492a9a31b1427884f50632517aa67c513068d4d963ea879d26ca0baaa66d37908b1532e20c83d494eb29d449984ad125d2a1e53f8a9b095e24ea53ac4bb096a29d2498c931150d53262be85daa6974d2c335863ca98f0f4c27754c58cb64b0aa61c449091d52a640694a8a98309fc39282fca5f34be431754bf8e3e131c3824bc398ae19545e154bd8432083404154bb82aa0502a5cd05b03c552de1b5919900460aac0f1525988264962a5ac40d060a0d3291dc639247536266c88caf03e63622a59c5770c7d1ec63e687b0a963047c6f854af8e06379aa56c57d223d4a662829298a00b401478650798a0612b483c518da31a1bba8b8d1710b6d52ae21c8b62a9534a541028234a94f1c9413f86a2a94b041c6ff549d8d3a08ea9e5c5d5286d309e1648c26a5a71454969538b8dbe527296bc09727152f063248bc0a297144c8a552958c924f2a509c727252927f650989fca44b1c7496b40cb8c924892042c0cb0109444e28291129153143c45441378a2604da082c04302091d1e0218746a7531b2c9d451bb8d9646eaa51c27d04ee030aa50c4ff0f1d527e01e901f01f952762618704a93709c47f35493807a0d02173c2c704da0b9aa46c255234d521e0d482fca9070644283854ea127424c3505479a8f231ac3288bc2a8f3191c3258bc6a5bb022c96e5473817a02fc33e4f2d80ee01d4796546580ee01ec27a54639a96355ca318d7ca8af0444a25c48f28b61232a24c2a70d8d50b660e8c470a3e30d2a0ac66f268d4ff62d2859f0af20d022e9c5d30d8d4d7621d8456a1bf1b942ef41bfa6ba512c0df823b0a32437c19e91f3282a4ca4a1f535d837e512c11d823923e64d7410893fd01f61a7c07c871b0576521c2bc9464a85715ec2cf52db815a4b6a86fd0df0b49505628c871b0d3e08ea9cac47b21cd4dd62bd947aa64f009409a82c0a3d31b9c8f451bf9dca35f40f58f20a2df053c89ec2c102f245aa0dfc6790be606fa5c6c4bb171922a6295916e837f19e40df484b8cd218fa0dfc1bf264e4d349ae8b3b1572) (ReplayFast.packedGroup 6 0x7ac6c249e398ee34a40fc8ea2914f3ba445389e31a2215249314d119d3e07cc68848a7914e07e40f68d259a4a15246904ee9a4c2394477485491dc14986930957d03d639742a48f24aafb33f42a48d80a4c3498478d525da17e212c248925caaf719a4a5655798e4a09fc35450c98cda4322abbc6db0c0252ae24d94aaaaeb0ca4786556d8d6e3f7a40fc5750c1e207a913c18d05ca1e742868716a0c306348404bd18d661abc951429ba44e30a414d8c2d0da230bc36a8ad50d62264c1598b1b0c021df45498bd114320634164956d0de620fc42087590f3a04b4175805904c609c45b38c370e464182a86c6f3024e1d6441f4bd18d662f8c25a873706520c741058ba68efb18040e5865704d2164c46588030f3a1de48428125040512f6260877c85371b4461786d515aa0a6c0e8899323ea1794305860f186e2d9c25e80590de620f43bb950d04010a6e3688c2f0aea1b4c60586cf0bc62f441a4835d0bca2d9caba831d132612f402c829b0de555d63688c2f0c1655ce375888ea44f489c614556f86ba41c2913d2272ade181461b556fa44e1b4461786012ae5489e3688c2f0da6302cab78c370cd230d44c98be3096a1bcc41b87fb269a30b40659227063a2abc5b35573a69a30b2ab8c0610ad555be32d8be30daa2b5435982b31636264c13884b50de620dc41e87cd0e6a1a4c3888452aadb12d45f1550d856609c458d52d58d5e4c12951c50b23810b9e13682e725aa1a4a7a4c26d2a1937061ae8dbb8982122a54dcab5153610ac53649979e924a8c25a84bb179925f64cb897c8447088c6e08dab044236ea951cf49181e3d242578bd4930f261c4cd8983092e26324c3d2a3130e25e2951c4ad254525b64b5896d095a25caab5c925070e358aab4c57d0aee187a907c64f0bce15bc348920f0b2108b6165865900fe143411654098c8e5022a71d11d29c5559e24d956588720ca42848450a8234f6ca085563858e4ea2ab0c2150c85557615382f105b9550e1e68642a977550c285850717d53cbe38c83f89d5703bca5d422384463cbc1128eb68447089c1118eaaaab7144420155378cee19fc20d8642aa330f1c87f51b787ea46da9e5c30906c54f1e2708140a77b1eac7f053078d364c1a92cc2b32519416e82d81e0a19700dc7f7508b8e461a82807c03721153f86203836f1fc11fa618493ca8edf03dc2eb47558fd214a231ac63507ba0f5c28884f08baf173c2eb86c6821f043c80794b48ba717342e94749a77a4f1a293c36f21950dae2be86390bb5075e22e92590a4e1fa43d6411d883e0daa002c1830239000e0b78043052e000c3a4900d0ede00140eb40038002000c3aa54c98092038c061547b815a02bc33f524982f23e7a3a9c4192a3115662ac8492826349243a981308b7316fc2dc54158c1e223a9e5c39d204d24964928d5706f63e12492c36f06ea35ca48fc91b123e12b44925275926a25be32c896ea4db195c32a8a6e925b1954496526b896a12ec5f244358a9210d292ac1fb03ea3b92926c47b08e21b1a8edc481090e416a8d8cfc915c1469e2fa8aac950f29d45434ea58dce1232122c51907f108f611e8ea5047e3a9a11ec23d048a3ab20e1c023038651ec1a2517b86b650522eac41f27961754011836aa11f04f41604e958dba388633494c89ad74a3412b884a9a030b140bf82be99bf49549358cfc98ef07b40f98d14937326e44fdc8a713c739140f98ce89373379c93a8e5c914f07e40f68cea88f314f48f680c288cf388423c8e9508ce388423c8e951a0520ee0f082b08ee71dcc4fd84b313c51dce253849d13c111e671081f703f207b468b446783e23402031c71d0e361a8403187050dbe19ac233850f27b61502233c71d00c61c1436f86a1085f19ac185d3db0a7d018ea9b8063099506de32a8a4c80c706dc86c849500c61474217830b16de2d645b3896908d227b482b904923b50c2e5ac830b16960ca45bc442f80c622ec29b871d0d521a84335908f2652030c819842f056a40ac1604463858e0b244dc442f89c20d1a0dbd537063a1254031851d036e0c2e4b48b6f16b22d9c6228e6f0f9a1fbc2a7819505722bda0dbd24d068d018e38e86a922f649b438e86a10cd2337c2178063030e0c2c0db838106f2351c847917b2ab634842d68297056a2b92031c71d0d4219a466f842f061606dc1bc838122f619ac847862b2ab634842d6806308b64e2c29e84d5223a46c419f83cd1ad5018e38e86a10cd61aa43348cdf085e5574031430b86161c74350866919be10bc231838106f2333a231c30b0e3a1a843348cdf085e55841bd8cd486171c7435486a10cd2337c21780630cd6061423c955c836f4ca438e86a10cd61aa43348cdf085e45ec453956106f606dc6a68ff9030e0c2a0dbc71d0d4219a466f842f2ac20dec8bd908f036e0a5caad8d26836f1c7435486a10cd2337c21793290cd6423c8bd88a7234e55841bd8cfd02ca035c63c8c77080e098caad8d27036e339c0c080c30617037c01e830a836f0924023806f10761d241a5846308ce1dbc0eb81b7037a1dcc10155618e3a1a84847866922f635dcaad955f9e3607ac770555d8a7e54de2a98346a2f71c74350866919be10bcaae886106fa3e241ba8d7686fb0dec1b78d5a80c70adc0718063006e45ec1be837306f23e128bdd17b1f120dc47d8517b86de)) (q (ReplayFast.packedGroup 6 0x4e463699390ac3f033406b8d9eac3b1bac4c35509984209c458a4997a3d254224c3c997130d586e3639619889a112c0124f93862e460a3b7c3570ede0092202c407081610147c9561788421502b0ace931cfa16c472e55038ad605ec2b051918e3e130c2b04e3387ee44026eac6d12321335eab0841b223d32fea818cd702ca32fa6e9c585042618fa0b6c1231cb1058e0b1816b02ca05bc71941639ba6058c0b68de09ba737546e9504da09a159a60dc49b183541f6364907ca3df183c8f754098a4e1cf639e90f29a6f01e469b53138a3e2d821f3c3e707c218ba88ad313222a5022a2dd45b1fe5584e02180451bfd545e02480352a2d5846286850913c1583e01b8344ac1b1114246535ba6b6142c28489f6ac17113407e5609980e12bc62656078a1e14b427953f986624002431c45b27f22db425189668f6b218c3da94b4ac0b1c8c28a86a907fe037c3d1513f8c321694a159214984f309c283913e9e530b1c32b826903963ca29aac50906524d54aba41498592052291cd2391fa91e8e1ff87a307f1580eb018bb50cb22a92b01c6570caa29b2939d273154a193462b56018426071aaffc3cd21fd57f6acf85e2abf7447419b862697cf1b2c5f355cd8c9e573234bc42b0d2d4dae334936aabf30cdc86c55f7895a33d2afac6d10bea1bbaaf9c60f23e957c65fe864b172557be51084ad141557b63008a24abd717d44f455e988360f52af3c20f0c81516ea2d87b2abcb0f8c2028844a6b3141c9ac55e398e209c459d4e899416141c5f64e699cd239843438e889cd31a3c3428e68aaff2e443238b92971b12d45c6557d8c922f12ab5c5a3073a167a4ccc99912a60644491489d83762272a9cc9d1032a27929c8c6d515a532663298c98a2f719549c8437d8c2645ea1bcc37906f953fe27f94fea9b3143ca6c40158b1200520a8c58902a1218e20688628a4f101c29354f58a860a6aa00c23128013a563088e94a8cf143ca9c40c7818e53d29e3c27f04690d7e371835ea477106c91d52d38e3e4b4a9d3c1592af94e960a7957ea3ab12748ea530d8d9a4c32355c7090d5504161b781049b7f10646df42a188420a82583c649160d2f7632c8bdca20f19249d345e1a15617825a6c65516992e763298b9c9f97194c7e5504d8a1e4e92800c51128cd2d762528b5c87db14141f64f7b8c92441a7bcc71d209935860c080ef02ae4f1a17ac2f50e352496275900082d304840b4466582e619921b8cd61124a0dfc1bb83711aa935867bd8f7907160e0c6b04f799ef20e446a84f7baad63deaaf0c6c124c54e163919384abbf09740f255cb8ade17a424d95caaa2b141419484ad2a29577625d902320ad4b9e97386f2aab31414aac4e25820e3892aedc5890c415766a1581e0abaf1c9414186190d51572eae5885aabab1b4c2568503208e20dc3e69556a0230ee480883b6a72f4a3c9cb9084aba743e42474d118ca234428e0c6cd238150ee393943aa2cf459c376518fa31e1bba9c8c50927214a8e36692a2aba315bc99155cf8596194c3c7549b8592526aae6c2c90f1d572e35685909fa3142c7e8556baad63e52a13c653284d572619f834300763fd27eccc6918e21974637422f859601fc2868fd9045d2d4636586cd16a1571e32c9530ab8b15dc0df9153866e454aae1c03d00724872a46cbd7096a263a5e6c6430c7a2d6e12d867e894f5234354449f893e2d6c5a78979094e2f32104c0710411570601e8342ab7f18a431395bd8aea4ed2244c48f01da1222addc25703ca097415f53618be24d82adcc21b038d56de30b859e83cf09740f355b584ae0afc162825d02fe0b72145c3bf051618baad9c195147156c654084af127920ae0c8882aab53208c3fe93228867101c21955a7aa861b14a704f05808601040954da9830a14fa632c4972ac912865c58b6f09422d8258bd0b90c8523de0f581f91e09222e22b8329162d219e2fd85f91715213e0c395a702be213c433488788721b4c5b1484fab4e442c4274867827241b2427c261030e569c0af8421109e04e415e854124fe1b9cad48049009a013cad782b510ce3194ad2846690cf02a498385b9265208cc237860f10ce2354434888b096a36a2433c04d0096012447b888710ce072c6618ce8ab53569c0af813924fe56a4ad7d147218556ae08f8121197556a6ad3815f0272213c21082bd026a56a42be86432b56100c01e8ea92b5b076c0e355aba8de460c1ea55a9ab4e057c09c927f084219e4a7c55a78a26145c93f55a58d3a1c6a95dc6492575170e2e194dcab470cdc2d24c3d8d9a30f2ad0cd5507c6354aacfd0e706c55676007801f01f9434e05690d2ab37007c011943922720d0aaccc0fb01f24622acbc03d218d5656a099228ab270f34812885f0076431aac8c4030a220f741fe558f8c324472ac6c6190b3d562e01c815eab131e3c35b8590a5ff0ca497f531d81e24c72ac3c5310ac51d2e3a5946b057d3e5e8c18f96ab0b19543258c58ab0744b42d1558181de05021f2cda107ca39d2abfc0ef02ea0502abec0dd286700e404d5263a1ce0d9a930c60116f1493e32182390836493a713c5852a8533a66748e2719da07ac7294e2783ea389a674ce4719d207bc7224f29a866164a774ce4d0b1a39ca751d12d0b413a7e10a82389a2310ac348431986320f6a63bc7231fad278e4f18f291dd6) (q (ReplayFast.packedGroup 6 0xc3418b8400869b00240788024860f00248ac9141042258620dcc2a304ad02060168225037202043a092a085e70bcc924427588ca5022137c0092879040e07292b48177076c54740b7a882045a00bd5a11969002600482b9002d02a635786b916c5013e35c9276809310e48e04009a652002448740138c964782004c275009202a44798013001221a444c8dc7106e1f3446a95f711d2144c07e404d9dc635ec0f58f1e80970b2c83e40498f02012413a8898809301240c580a911e601340258293121e224c46a404b809202a4026804b112d01364348049031602a4479890f0daa235483c851d232a1bc4474404b802e04e4a404049815209d413784cd08b61254479836d009e01340258869016e227c487889911aa3f2436a8503106e20f441f87cd10161fcc293834d0cb61534997890103aa02ec2db80491bba396c2a88103060e1eb4378875480930134024853b023e349229dc04d009637f42a48df88a4f179465c936c869b3f2441e880b106e140c3e6804f009602ec99189010dc64d7c24940bb8d76114a05bc0a9017602dc29e8017261222f2183c527069a0c1c228426f90d202a4479826f097612bc468426f8e8a09bc44c42758566005a054c017056602a444c41bb896a4d52054c8690376147405484950982243c36a8fc9106a1f5c471827511a902a60549635121d02a60dd8017015209bc3a281a70a751d16026804b009233a4a589639198509be00b804b00920bdc176925f10b2334414b8d488377005c0098009142603f2098c3751cf102e62f58864807f127442d4017ac7e00fc381890f2c7e00fc38181312c5e0b3c24a85e50376228c37988410f3a005c17488b7114609c4b1f81310c26242a00bc8a32c7e00fc38181312c5e0b3c2f284950de621043ce941f10d20654479801710f6184c260888510fe21f413886d308720b8c38a8b62802f004c00480fd002e58fc01f88a310d2063413780b9074e082c05d81310bca1254379883d0e6a1d142be83d70d8a065447984c1106e1f348a588d519ea22fa3a2c8a310d200fc0c6826f017204c4b1f860f0e060aec372804f009a178c32d890b11f61786138930a817302e4054828d026258fc01f8703002e0024314886d0aea54541a085a284df04c4b1f861304dd04c6b1f803f0e0621a445181310bc21d140c6819511e619e463b887110ee21d4439916110dd1d16b1f803f0e061d1448748b38a1e451a44ec51d20ad1d16b1f85e5007e125437988410f3a04c438182bb11460134025874504c60ba416782b10dce1e0433c84cc8f03004c00480fc8e8b02dc054804d00921d140d58ce88e8b04c405b80a9009a012433c81b119d11cee38c86a68bc304c4b1f85e5114600fc38181bb0c3222cc24a86f310821e7402680490bc209bc674826305d60b24b1d886c84df21a4451818d113a19e44364131920258fc01f88470e06188448588a304e258fc01f87030bca51a44879637120d00fe01f80b9016e01240988d0f2c7209bc69d4131826202e405b81ef2c8e09be9408780826300fc43480b9016e013492f8e9d1f3e58e4779403f90d202e405b96491f3e00fcb2381ef03ea3eba01fc0b92c9202dc7cf804d0096012401f8cc701cf3b7c662403f8172592405b8f9f015206ac0ac814f028621a4451804f009a012401f80e71a2e347466d8cb31f5e09bc132806f02d6429439d8745080e49e2073c0b92c9202dc7cf80a90356053c0a1804f0092039c0f48d3519ba11840988293052e45b469840e78172592405b8f9f015206ac0a78ddf1146013c0248d091a063364230826f04ca01bc0b580e727ca0aec149900d080e3432b24c78110d20134025804919a733a4a5881250242330c0f48cc48f03377c994963f19a618648a685150f01377e994963f10d2228c05b80a9009a012447981b1032a377c25d84af19d2334c30e88d09bbf228c43488f3032a02dc05481b1009233e492f81eb1c9933b66768ddf0246398ab23c869009a591c0918eb503d63bcab23c04d009637acb20c1eb1be958fe05c963f016e3e7cb20804d009259164fd96439ca233f40f58e5cac83228c434819511e6590400980090cf203f2b1fd641216a58fab20c0b901520134024828d08cd58fe43488a3016e02a4026804911e606c40ca8cde9933197464c434d880e0d322f6c5ed2c6d58f626a83d4ac7719e426943b58c420ed2b1cc04d009207d40f48d22ac6f1b44323865d231d528638494a0aa2b025c11d50058caa545246dc6550ade4012449c89320f122fe46d88bf0a12555ab1ac4b511a958ce39186a6ac63198c3629142ac5f01340259523057558b60fa8d22ac5715bc2f385909f33068c9a94c51ac322dfe10d82c491271b4c36a88928edb1db4628860316fd1db62fb85eb16ed0de61bc8d770eda3e62906c5e52af22dd21bcd20d06f2359ab14d51f03aa349a7dfc5eb1f7d1fae9b087eb0d25589e38286c10b410f9e32e83e70d2153ee2859556a58b50ac0f151d980ee4b125bad4fb0c0247643048b74a9f7589ca7d8b86ac4f17f48ec4fa9882e3a8480147a7881610542088fa8805f0fa4017836f05fe3f843d3832e8e7b1cf47f04d9780da01cc6cb410980de0422a37c4e7083251ba417c82f156d4e8e3d989969d070efc9d143e587ca3a0ab12c26904e22ad2b11c6cb0d9a2fcab10c05f07f9) (ReplayFast.packedGroup 6 0x140c4f24525854a536a274c5f90e2a0ca420786b10d6647f494344e78a120ca480286b10d6647f4786445d88563e12207d17b2565103618e820a829312d40a443c38cae192452c41478a3e33d482887cb028e204a1a7c7f50d76164a157c3bb07f9090e39a864f29521a4a0f3c6d520f905268bd9302814306340a440058e122d9c050850f16b21c1c5c280050aee0d3c386859f0bca185c5c585f3015102861a780050e0e2e145ac85770e1a167c2f28617171602a48a385f2800b1c1c5c2834f0e122d9c00283cd217e2e042888b79204a0c740508347171617cc2f440a18e122d9c3838b85069e0014812831d079a42fc5c0851116b22de4386870b22b62d84ae5885880c70024a70813f22860f3415e8b170c823fe4044885e800b2de419f800516b22d2c1948707170a206c38488bd16cd00165ac8b79067e1c245b38005088a2d84031850f16de125c265887280c71c245b38707170a0d3c0f384450d8a018c27390bf0c7a19acad790ee80c72d645a5832900c602844f641e78d8a13b415e8642814332ac3848b67088a2d845a58707170a1c3435c870b09e645241dd8fa914ba328c03f845d288e0fba031c707170a1c245b388bb0f5900165ac8b7916960d3c3838b850e122d9c38686b90d6e0014050850f0486018c2f2957510021f4c44540a1869e451c1a38242800b103419f8b5916f22d2c1948707170a1c245b384e90a1e2dbc00284e50486028400781e7053318ec16241e7a75e079c36e86c683cf2b145c081e703aa323a050c9ed16961c1c5c2914914ba028403f8c7c84872d645bc8b4b06521c1c5c28b8b0be621cc2f484c9170215f49da4005801232ac3838b85069e1c245b388b9117622d485f84f7194a04fc09e82bd081e2c5c3208c930022215492b80c519460c141e187b70f721eaca5a845b08ca14946418299000a0abc1218c8e89d31c1c5c2834f0e122d9c27882bd228e0d1c4258b8b0be617a45c0440d869e1c245b394cf0cf217cc269887287e3086c15f434f80121c1c5c2870916ce22ec2068577069e0f34321821b28d20cf419a9619004a04fca70434f869e2dbc5c4840d16b20fc45b78b4b085617cc434440d869e1bdc3848b670a4e10343a084e905811d063848b670e0e2e141a7852717122de420687410f8a1b04ac947c5879a190c33182190d8e108436e867e8e832d645c585f3105110363838b850e122d9c1e6851111764d248a186c50c86086c3a090250076217a1a7c00917121c1c5c2870916ce143c3f8852f0a5a14ac436857722162bdc20683cd0c86198cab08bcd1a6e29742d38ff5204a09b404687c5066a325c1b1834f192910363848b670a1e103442cd15f171510363838b8510da1c245b388590e122d9c3f8852b16c22d6424d8b4b0e0e2e14436850f22162bdc29686f7117a44644f68a5d00fe10345c4826d0e0e2e142bb870b0e1e43045e68205286a08ac56291230f0921b63848b670fe214ac5b0850f16b22e245bc915f1716126c414481ba23227b452e807f2a1e31f23f8c00917121c1c5c2870916ce22ec3f8857710360f348a186430d8651a410d833d2c35206e5c487f110da1c1c5c2870916ce21645c58707170a15dc5ac870d0b3e1794054849b2b7e2d823f8c70916ce1c1c5c28b790fe20f348a1844b2b9240923f8cb5910da2d2c35786b71716219c8cd95748def206c0c388710e0e2e143848b6710f615dc37b8511079a21dc43786628dfb108485446f796b221c45b78b89169610ac37b86fd19591bde4388b6f17122d2c2158707170a21ec2bb8b59103614743f8870916ce1c3435c849525321fbc3e68451063a436497d86f7218621d4273863c90f7206c4388707170a1c245b385270a220f3443b82bd09ea1b0cac94877879a550c320857d2185206e438870916ce1c1c5c2878116de2e243f88b590a4e0fc61f886fd895e25a21f8c707170a15dc5ac8b4b08561c245b3870d0d721c2c65686fd0a2627b443b831d08a21f443df881b07e20eec03f956114b921de3839469170921d65c093af29722b140ea8c908dfb1c1c5c285770b3e1bf438d4781a2861b143c0452796f22d645b78b8916960cfc293487396f22d645a5833f065232a2438c7f110db1c245b3885b8a1e457a3f8cb590fe24b445c547f190b62e244368b59030e14745b78b8b0e0e2e143848b670d5e443c41487f116f24a642bb8b4b0a220f34331954310df108415e90a890db2d643848b670e0e2e1442d8b6f17162e244148b790aee1e045a5842b10d3134c656485b96b21c245b3885b0a562d842878b8b17121abc88788290f0a2de4885871b15ee156c43489ed1fa225a2434c707170a1c245b3870b0e1e04e481c815f058a297403e82052241216e3848b670a1e2e2442d8b590e122d9c3838b85171620a45bc857729661e0415e885909e1216e3848b670a1e2d643848b670e0e2e145c58b8910522de42bb878110b213bc36383d10b3e16fc80b48598896524ca3448298e1a219c05447ad801204e48a080fb18a1149e21585268f0314441e69543057a13ca206c4eb05810d3e3838709060a0d3c20691ae8e8b189c2cf452396ae148c5bb474180125864a6380248bd31c2c35b922d0bd248ba356c6c70b6f002485c430781f60c1a2a6d5750d5a559229dc8291a21149e1948ca6869b084428c8097069a)))) (q (q (ReplayFast.packedGroup 6 0x1b949fa82850baa0edc1d788512a2d0a162f2913903b6077437293f50bb21a941ab86351096447c0dc8285058244fc3b746358d8e0a8c16082bf01ee3a64227813d10e911b67fd890b0dd60df44c390b92182133431a846d0bca1b9471093f505b644147e888751ff6242c2f286e51c421bac1be90b92182133431a91051fa24fd4852913f0d8e437c1ab8ff71906084411a4fd181063f4289fc5e500ba443e01e83b888db179488786e50d8e411c41a87d708d918d62f286e51c424fd4362857f0b960edc1d7934300be583c4838fef01c61aa438c83ff264204fc31a50b99ff60df448586eb099a430437285e50bb61b143528e2127ea3ebc16d82d92172532443a83b91662560409f803d120d44e62e785cd076e44d69a1912da03a1a92120c24d04823cf2236c46d220942967d7907985b20b6c061437da1820df47fd45d38c022a9a1bec6e50bca174c1be90a52009174e1ae92e927ea4ab489681db004a44d42e685d329224fd42f282a3213e0b047e780ab109a41e289ac35d0dca17949a390a585524292896c35d25d24fd42f285dd21be19c4362890727aa030c891c05d20f300f41d9490b92163fec89190792181449602f8466a0f319bc83c93db0a82143cad285e52169448600891a092173fec860907922461c8c9fa866f0ce2242c89040f381e60b0284dd09b2525448e7fd85e5211544868828fd18c023f42887c6d3220b180460b5079a7ea17941ae84c1076e0ebc9a190792c1e428c414509f81f622d237bd09f0dee2dca864c51110be13bc0448c7ca183182493050b985b621d40414bd185922f42852c6c50b9e124a3b1c2c9031a1d8a84fc6f70c962d0a84dc72324ce1aa283cc72327ea17949c284a71d45414638c86a2a0671b1424290dea02f14cc29b82a08953523424d84a91309403628b887122993f464d28bf51fa22892802c66f06b617727fdc6011679323e0888c8e9ff314ac90d4fcd86620fe2117c659045d3efe254849b12f511b637284370d8a437c158834901fe11b27d7c2c101e60ac26b7c1db21bd1a3607f95228d171a2c3468d6e9f2f31f44794d358e0e31625a7d0df06b619f259ec60518b927a6aa0850b143522761648f1290cf243c9da4829888e24023c5c0ef01f91af66be91bf24aa41fc7ad45278a4e2d3c4f045e98bd2584459e461f93d20b2c52b44e9913e0afa14fc4b516c5079e41489ed16f22e243278ac50daa219c0f38005053e41f427c850722162dba14fc82913da0b2c52e88671a6a20dc3fd8ac50daa2de40f38b59053e0b3c15f8215170a15c4aba8b4b245225a431482570de2119c5b3851121c50a7e41489ed1712219c69a883f0fe620d43c588370f9a2b145bc81e70c3e25a45ac87150daa12d4a7d8cf509d2114c5b08b67169610dc35e86e30a221b1c14f910b01fe2dbc269889d1fe5187e4338ac50c3e2e04ace922903c6119c0ea82ed1e0120a65bc8b890c9e2b1436a886703ce0014414907d16b2140c2848b6f16963c7e3938fe49053219c38a8b89158a25a469a883716f2193c36a8b59096a455c274831d16963c7c5b38829204a087c00a4f1f8de225a20f3cf1f158a00145bc8b8913da219c57b864f0592079c2858b589e5303ec8a481350f893c7e5bc886716b234d441b93f51e3e2d9c09c88bd1e1a44d48b58b5d030e1eb40a84f1f89fa10ec96892769e1b04e445e8307030e45aa76fc50f22152d3e2938507169d3aa616593a89d471c8c28a856a9cd7025c28c815e9cb71ca47f24e0f84ae4d3a6fec62908cd377e32d952090531c543898b79158a2e245ac8a5d09d21b545a586ed106e1fec8ab8829063a40945c24d37834e50ea433cb7910ce2e2269ac6ef0daa2b12692c6730cea030a681ce0f1a92047c73547418e8243fa66ed23329fd336e0c082c099b34c3c1584cb98d96473a65bc65709ad2a2e545928e996b072c8394b718a0e41f25a0c5f516e11d7e3af84dc93cb0b3c0cc49df831a22b2282c5050a1a141c5a0450593ca14144ef4cad815e02fc0d548cd8246047c73181f51c990f964fd83e4802f005c46683e107d232da59fcb3f020e2afa655d4b11cc511fe23f8770995308d411c8ca781be0a3205bc0b70561329636295fc9947037c04f4c9780fe3ca264ac1cb251e09a440187791f7d324e0c693968013002469b476f80121dba648c00923b1323e00493a299070024b0d4c7d801258624cbc009132d3146004913e894f00242534b1780122c5a580c0091d452a3e004958293a30024acd490f80124c72485c0092469241e00491889203002497a48fb80125662479c0091f2d23a600490c891c70024aa248d5801254fa468c0092a7522fe004912c88f3002423c48bb80124bb245bc009294522d60049326915f0024a1f48a380123aa244fc009160122660049138912f00248d5489380124852445c00924412216004909e90ff00248c3487d801222ba43dc009235121d6004909a90e70024882487180124492437c0091ff121b6004903290d300247fd40c38012030a012c009004921660048fcc90ab06448ae4829881a032a40dc2c9031a0baa409c32912b11fc616492268f8b16dc88f445d970e2d24291845d16d9118e23189d1059628e23dcc32913bd00fe40087d3007d1d0680185e2836f195c0db46f78caa19245a345e98a1614244ef45278a16) (q (ReplayFast.packedGroup 6 0x1c1c9038f07280d013e14282a12366497c5dc898b18362fdc28584b529ae013c8234c1ba4be2ee4150861f050a179490391e124d6306a8f0c2a11e0e0a148d991e09317497c5dc82a10c3e0a142f289ab130246ac383850b261a262c935cac128b2097cace81de97730a8430f85e523ea568c5dc404f809e20da930c6011765304e3008c12a4bf0a843008c5ca3e318044d04bf18c022fc28f0d1e1280d30ee3008c3a98ab0a843008c54944f181451351dd8422071a8d5c5f5134d469e222852b26dd306e60d8bd3096a262a8d0c51108060fe404a808f078a46828b0c44522c1468644f88d49e0f497c7834a278bea289a84fc285213d466e142860115bd45861ae86e329a6552284fc5f515c53c1e5c9850d140d0b7615f8d0105b9354616082bf026652f40614cff84ae0afa606c13d27b613ca09dc2bf0582083409d80c2854333fc1504bdba7b645aa5cfc3bf1e0d0e6e246839b092528065cf8b8f09fe2f6a4f9c9f314010d7e606835e854350c415049d788764772150c61f13ae1794150909f08da1c8c8459093083e10848d5909b092a354280bcbf5096a26927e8cbfb096a26a2500d017140127064e0926113a92fbe38381a5095a311a4ebcbef0542187c2f290052356458428395a31fa1270e8cd89c3058e275a8cdc2c90596290a860c13f27813f468d58d519aa20b2c8d34d51a7d20a148f885f523f92656935899497df0a847e84a7ba68a122a150c2a10cf229ea5f2cadb095a2b4253dc083054111b62368a0b0a1227e2236c50b0a1a2e5a150d34d054257b4285846c93e7142c28489f28a5f068429742a1a69a0a82332c2c9058e272a20ac4150cc90a86150828514b31bac15d48278c9a31622e9c4b513fd0a86af682a10596174a2eac0bd043a2dca150ca590daa1c941508bb114f61f742ea86010de230b2150c82714b2187c2f282a1216a1b5414185e5280e1254949835d0c022622150c82714b21b5430f82850bca501c24a82a10dc60d74244959d10b12dee371835d0f66177a5b9c2d7057d29661428a5896d31c1c5734a7b94f629dc3268bee968f1c1c5174ac18dc655ba4f4d54113d22f9252cc60115c1209e3008d348c3f430430f882694af0cf4457461fa1821bac5a385f50c122dec52b90c114b257ac8d08cff0c3e143436a8b7312c612d4a174a57a18233fc2f2909f050a430467f86090bea149c0028ac114ae187c5b48b530daa12b4a034cff850a1bac2f2957905752dee86085f516f52dce3649047233620da5a3c1bf1681296614285f5158129365a38a4d0c9629625a3c64d0cb22d1a1e1c3c314aa19345b94861aaa2218467f8d50a4c30b2c52050c1a18218243028b88a4bf142c28489f4a4931ae422852378a16140c510434186820c2415b50c1a69a430291ac9070bb548ce33783610bb948be19a859ca1bf46e486f522da76203f25fbc5f517ed489e45b9486a44355fc32895f0977317d45dc8c610c962eea90dc4492271485663e84ee9ff343d49a28ff89773191c3288bb8a3fb1c1c63151e18e0e31b25f4d52717d212ec4c051d9a0ba15aa8d7c51d29e145362408564a27f130487a94d907ad3efe2248111091d3a9630285f5188212b45fb4289817a02ac1444285850a3a947df50df83c2094411a4fbf8c0a17d46334b7d81ca0a22413c6090dd6209c2fa8b7c850b46241424ea5850a4fd42f2913f0e46437c8458c5118ee3efc75293110b3e447407792372126581c8d74ea58e461304224914d02223a942989092a35f17d46178bfb0de226a28d5c5f5145514be2978566a35303bc16051a18bea2d1252bcb7b0c9a295a8cdc7070f7a551c9f551958b4a00f49fe51898bca47d28a6c577283944fe14285e5223a44fa8a0c21d049e4aba89fcfbf050a437c159913f0bca4fd42d29375229a0cec45781af01de0b049e0946d228208ec83a9187a9ce27ea8b0c5f5188545369fa85e50b4a4dd44495141a202037c8f3513f8bca568a89cc6e728ad437e7df90dea247522c2d2511fa7ea179444cc5a5066a2262887c51f188544162bc945aa1df45a41fe50df8c12510a7dfd34d050926267df8989179d270616382c9138142e62849406a13f1c8c84593412c0926564ca84ad12f5405e2868b8e850b0a14802c6010bea314a7e8c5f512f92d06300860916810a1615982849b530a0c3544cdb8d8a13ba485ca25154e01fc5db463581564c622ebc6690d41175630089a486af0d5c22785d68b9b56145db446d8c022fd2150c2a10c020d7e9df8be4854318046064285a1821b947fd86eb0bca242c14282a10cde0d6c80287490bb215fc89c84cd0a6a0a8c05f93f50582427cac042a192161bac1af84cd0542076c14290c10dca3fec9fa85e5227218d42ea85392686320a1afd0c106ba0a1448586e50bca0d7c2ec949124fe336c29e435f85420a8c2f28ffb0542173435282850afa4fd49ed82bf10ea3a62150c28512160a8487786e51b520ac2150c5e51ff61b9471090c127ea0d741af85dd21be19c415090170b02030c2368907027e4f047e890a590ea08ea7e8c05f011e1dbe91f83b288db1794891437da686241a142c90b21821b947fd86eb0bca0df426682850cde0d6c80291390bb10a1648586eb06fa13347fd90c1050a11b231ad0c10dca4fd42f285d906ae4ec4a8b910f00490a162f2913903b6) (ReplayFast.packedGroup 6 0x16ae1cc9477278e478c13f94c122660ae415e8039099e2d7496180fd21da03c42dc925128d621bc719841b0ac613dc1b888611dc63d640fa8d7a83373d147a840cfa7be174487340c78b56553202dc75d1a4500ae067819b0ed61ce4063805b005636c23aecf03070e3c5a064c0c90eb927a64f48d2106ee34724f4c37f07223c224cdc1d51689138e27186c6873348a41cc899b16aa0ae4159959d13d22f5435e4acd859628ba4f4c04f18d5266e15c84ce873348a41cc804f0dd6133c5ae8bd51336567415989e915b2303a4f4c8dd03c646fa4cdc9e917aa0e6437584cf0566079c697833f0a2a266a4f4c3990dd62d7402784cf17aa0acc0f393911b961bb441b87cd063a4eec4f494df08b22b347164d2f87321bac5ae804f099e2f546be8f8d056634bc0f34dcb9afa3e34697c3871f61307e393856a97d7087415f4bd5873253cc375862717aa56745f58c0fa78200f43c54bebaae60e625eac5750b462b6656c930921c608ec01d8ae98f160b0256cc03d01fa03bc80f82c107ee0bb411d41ad815a02f40d64acfa7ea320a564c5c106e128c66848d0d06de341a430cb6726262dba316cd2b1afe18b46b6419b819e066a1bcc86106f1283e1c383751c3527364e68387072637324e6cdcf071a372a4d8cd711a5e18b46c248a19a9622824cdd14f056e10749e5498d870e557a3fbc25708cd10b69028b8887334b0421682b9099e0e645af89eb16ae259c90487d50eb60acc4cd8ac3020e04a4ace8df103d607d46fd907f1c090e6621682b9099e1fdc15989b5180e266c6118399020e26324cdc11b29de06842b1498da45241121ccd0af0c0e27341cc8ac88fef0ae44d88a31183e300c90487d50eb60acc574810726350e6602c8398885b127c15982b9264e283c216898d133626d43fb8a34941f127c5af89eb16ae2db44b38ac3031e4dcc904499b9336287c56c931d241110b6a5d8a0913062fac0c7898317d62f54567842d275926364c68c0f0fee283a993c49f170e31244d88a31183e300c02c818f26f2482295dcc4d031e28d256cc99b020e2b62213c427178d4a8e36592ba8cf7095433d47ed8fda40a21ccc50b08520e62635cb830c0e31aa1a7c64f0d9a0b2c0e595cf069e4a8a3fbc42d031e0164a4c87f702594c763ea875b263701640945319ab5234423d8c5e70ade4d521ccc32307321ec422c4ff989823fe25efcbdf0a02281a986d37f0ddd3a8e505850117c5129e39193851d46184c253530390e2562a581c9dd0a162c3a4a6c94d097612d458152ff8da652aa97ccad10a16273a97ac1d519194bb63779189906e20e43fd9188a39b01e403a91cca5c31fec3e685910d76115a8f8c4ad293142ce21c9128978315c48f893aa8acb143c45490f50a5604fc9a285652166122a123d1f310ea54740614207a22e2f048868247040d4b46102911487df0efc1f74a1d8e0e287295ac2c51a025602959c8930b450a861508c04a5630b241638914a55f1864ad1491d9236126c48e494d929212b44a652a1896a2c3a93cc335200130963268c24947f063c51f526b831a27623a3c74703ea04a2930c619037d41861649060a4bf082c45193eea49f00e43c5522f8a1602a47894c99950232645fd5203a3e62c728f8c31d13a9441616482c713752c7607d88ae943b1934a9849d993b2065450e492192424cc49588b1c8277006409d452f8a1e14ba794c5752209079e37581e696834fd479447ada4061eb2183d203060d139e25684e68edb2d043b644138d5e104a124c01b049137563238dd4960f035c58351e18c1e5162560c60f158102ee2c080baa393193cb1551b3861a3fda8d5c579245d365e0378d96a34f1b24b1151298a0644a2895c7072255466e927863ea3131b2cac4484985922122866c65525fd42e69dc941491c701d4471509f8c8e4be2082c0cd02090a2e325828a93a30944aec44138e1655b2124c00f13a1070e00781c283af104c0eb40038492000a821c4ff263523469ff88d0960f101c8664a8f8a122c1a50dd1f3151d23569ff88d493ab434482192d692432754490819514352c1653b82c71609245e48b82cb1251274e51e82cb13a5199633289dd0596292a783ca2505922caa630c3310365315604a803d080530ee08f94049837214491f496b864e0c944b545598ab24d1487a4c13a39211144804bf797ea142c5124bb9988e140c60049df97ea140c61f46058d721c1c0d2829f135d0a8650589df1501013e150804f1772304c2f285a5063a181484f8bf723561b5425a8bf0982746245dc4bf18e2a4b820cfc2c7033d2f4644282be93eb27d41658a6a977705541194bb985423fea53dd35f0d8d262e3648bd129ad248e26091a6809f1814027461fa1ee29ea027c04f05424fd4375892317e2313c8cd8c5523e21b5438384b50c3e30ec2818dc71772501c7c38097225210dc21c8c130dc623ec363461f809e0a843758c4f0c3e4fd42f2898b182613041ae929322fe23ec9a34bb998aa1c1c150919b0daa49c485c926093170a848f884b52336013c7e488350fae1b5437582850872041c235851d14260aea491c5e523ea0a845fb89230e0e0a8484f91ab0daa12d430f85e51772501c28495a31315289e011831310b1262e2fa8bba92470a842fa8c60809f497c5dc82a10c3e0a148d9804f1246281c5168a27096a))) (q (ReplayFast.packedGroup 6 0x2286ace907e8913034415c862904fe44cc34d8625019e1b8c17b82b30912134c28788970bc61b142be8ac6912f16ec92644898dc6117436284450bc6146c240856288bb1b8c80c8488872b43bc245438fa4fe11243bd848a87130adc841838588ba0e141ca8389071e35523fbd4631a96387445047e98fd235141ba83871ed51fa67b28d4306f63d8a3a2ce2919a918b64cd8abe8b8f15f443345a18dc615f492685de8ab316e481a447f928a07544d441ad867e06b20dad16924ae4512068c0d1215e06d423f82b32b3a527c46e914088ff06d415c80d108fe15640678727293e168c36286c10af21c6c81a85530aba409c17e9091092511fe06782b3036a11fc15c85598c4e527c85c447fa69a0e34a4f85a2836b0344ace82b9036a18a439382b31c660ae431482b30fee491a22ec38508ba0e2c1c18d7688bb356c1c88f88836b034463b80d1036a1c9c35441b5ab3a034415c80cf0c4a1b8c39393f5056606d417790bb21da37c42228558836b1c9c17e82d505ae37c422e92c30cde06d222ec7271f1a4f0410e852b01de4132104ca4f14fe12cc49d41b5a216143c16a82d71f1a21f411d92c3010e243c2dc40d1a7ea0ae406781b501a2134cace83990e4a08221ccd325066a0cf401280ed1e521cbc3a242098fba0ae426993f50566033c9a6838d0b460cd4104833d004a1a9c076848b24fe41b40bd82fc871b1b1436085791e5211fc24442098d521fa435340d181a20ae4392862905e20acc104434180420d0a0dac1b501a108860f28466836b0ae4159872509a606d2104ccff08cd06d62f9949f111e16940d6c38508b9034615c84d301a1058e73a8d5b023e385a068c2b9056617ccace81ad10b9033e91482b9099e0ae41cc838d01a2058c9fa8a5716ba0e3406882490566033c6e74163873234dc1cc838d067e03449018b5d019e058c4af80fb0681058e1cc838d203e0acc08c8b5d01a2033c19f911d287203ec1a08965009e1af2068c5e5071a0c741cc80cf05664fd4314862716ba168428c833d1fca438c17d951501f2537c0688b8910ba171c44b8ac5086e058c4b3873712b5058e9378cab03ea09ac5288cd081a30e641c680cf0c522d742d085192612438c9fa833504de06d415994df1fca0bec3138ed5236608848b2815502c62d5412b85c90b861d74a82862d01a20822316cd3b1ea20dec7a542218a3247e4276815e8413363c20281f51a5618b487e82210411363e0fa8d72999b363cad58d9e968b0fc404145a18732033c1c68b5d0c4e168417c80fb1b9643922d0c399019e18a41c6871b0a26407c55894390c4e166c07d91b302ba055c45185b90c7a020c8c2823a871b0e345a2839927ea16845afc57b0af209ba4b2cb5f15864c4c712495f92b225944b3895f17ba24aa5a2c0cf111d0e361c68b450e4e4a9c1c280cf0566333222ec1e708b92d165a28fe507312d161cc8d3716ba033c1c6838508ba0acc0f3438d819e18a21c2cb45071a0e141c38d7c871b35cc1c68fb0a6272e1c5a4842b16d9033e15c80cea40b146419f40cfa266033c1cc8519037e0cfa067c725019e1c6a8a7cd370105033e1cc851709960e6406784a1857206fa067c3990572453c28b849f0a26128439286a1019e0dc28a7c2b90c4a0acc1cc8517093e05740ab94770106453c8c2c2ed0581453e425825710b945060f18466835b22c40d681de958f3e348da8b3116e656024d8ceb5131a3a7400b89b1158d128629c84d110c2128477181f91af5383e33490bf1c1e212a876c2fd208b4e941604f8da7821754ac04f598b922172004c1c70012178a7a2d2551af93b5600f800f27ea225c8718dca9d9b0d8c1bc498d931a23de47b8ece845f072c1174e299c520e1c70b4eb59d863c040f58d4c9d3b335414b8d269c6722c42334e13a7da0afa528c10714a1351e14b89449a8b35141b78d468e8319a43a04d91a00646948a24a0f84ae170ca5948e19c26283c4704ccd83ce2e2a470c8e11999128625088610a723ed2694c78b05890c6e361831a8b7f16c46bf45a983ce259a272ce291c2e0fa46c840c7818e34742d48d28873348a42df84e505722d74267959d0732447415987250bae1db435e44e58b7e0acc27282b9099e2d7481a85c310b9139617b959d056616fc39288b10572133c5ae885d073216fcace82b916ba133c159872511621c6c17682c101de358407e8563007a51a431290bf200613941b88e1b90c201326f8c669206916fe1cc82b32b3a0ae42678b5d0b7e44746e7cb750d7916fe15c83990c52189cab49469007a1daca4f80fd0b7e03bc31e82c107e64c226e5c5c710b9033e06791a49b6354dc31f4d659aae35cc6b1802f197503ce29280f29ab3356476a8d649b0754dc2d54d2f8b563fa4a9b8583201116ae31f864100f616da1ccd2292b3a0e642d58d2f248e55e48a04d2f8b56567415983990e4a22c4abc8ad908cd31ae7468d7d023e38b25f5d3df0d412d167c68f850726355a2d5d59d073216ac5a2924715b20ae474c8bd5899e2d565ae885c968b16acace82b307321c9415c84cf16ba22c442e8ad984f60bb45f548b1a0fe461417e485d90ba22c468781ef1d692176779962d1d391dae01e922c8ebb343c76e837b1da51ce601e91210685174642e81eb070e3b322d5c3990e4a51dc2d580dd05de1c6c16080ef1b05) (q (ReplayFast.packedGroup 6 0x53e49bb484586624a923d7c6f117f5179e09c851308960f4c27a45d981824cb22e1c447270d0c6e2bf831b0bb1090e2f3824288eb11d42e18c5a8f4f37247b983e91ed10d4633b85b70c6e02cc1a847458472057438d4731980a4b64600467f8cfe0ddc1c88d688cff35e41bf8f9a8c8b30143298a808c5b0b244e445a98b52195432b8a5e836f06dc5a1865914a9170e3278655178d1686a9982348acf159c2d08bf28b5329dc32c8b8e8b430c8c1938bb48acf0c941938b948ab33ef4989452fa20a274a272cf751e7a07c477f44a18cae25ba244c6cb0d9a25ea23dc2cb058e276a23ac6510c9e2ed222ec5410ac510d62c6802e880f1b2c99a43f7a562245a1f9d0f71fa60b021eed19907610e8654382cb2bdd0e3e8438c2c871b107c20b864486d7552c4cb43518b0616ac804867e867b58244da431194060b2c53c422d977a08b451442fb8652300a17cc13304ed09ee13d86530ca2193c532427b84f62a8c32c8bb284f7195432b8a6a84ef0b5c160424183ce24e2117c6530cae316a0f3c6530cae26820d6c51f1735066e24683a10925000e914800283133d5478d81e91dc10586873848e81a3402c15b40cfa19e171a064c3751da1011e37189070bc5005e00b804707160e447a140479a720e0c6994017833634ea001c003002e3c7c9fa80c9002e033c15982b9000614648998fe505f64c942f984d305f20bc422d80f91132189c068815507ea3d6431385a7008e217412b85c302c207d476c8edd1da608f47268ec102ce1cc20b0cf3d1cc63d347a88f5d1e96059c1208730808f34ec6a48cf919c6358c6b68d73047e01bc0238407060a1ebc1a840d18a3247e40af842521ee3d6424540c9802e000c06482f91fc9032615c8017000614648998b750c52134c2f98f5b0c522dd47a240178006005c17682f900b717bc16040178006016c00b80cf0a2e069c07d90e5183e11dc509401780b6005c00193f505720acc06784d30be650e480f80fb117e219c0f1885c80b7000c00b84a127ea0ae406780f901f62c0450d94690c4e24040418d3708de284a00bc003002e0ae455884d2802f000c15c82b31a6e17cc00b81ad0e4a1aa200bc003057218a4392801705fa0b040a9871a802f0ae431486251be2000c69b80170b824b0c0414017857218a439286251be2033c0018d3724ca020c961838f0ab1000e15c82b3019e016c0018017215e134c1c640178e72005a04fc42d00af19dc4f1401780b61694001805b01a20bb417c82b90566005c13f8fd716ea134c2f982bf04221af200bc01700060ae485784d2805726841938980802f034417682b3002e43dc160401781a24f1402d8003002e0bb417c82f70566033c1fe82bf0582095c07783f322d20c4421284170dc60dacb0683dc802f0bb417c82b3019e0b0487b848b1ac21c6a001d49f00b6169419f80d1002e09f4a19805b05660ae406882f705da005c13f827d241a00ac1bc8003067a033c13b847108f6492c1bc916908fa584c3a2847b043e439c92b8eb513c605bc126898d1a2633f46bb8cbd1ab635c401880d72bc9000e15980d1002e0cf402d82b905ee0bb413f827d241a00aca1980cf06f211f423a82ed05ee4fd41b088b70312058415c920d056609dc238847b2496584c3a2821f05f20b7c26985430a5e124475a85a706f2116c07790eb1202009c4f1824d0f4e000c4e6805900ae01b442280c907c9000e6938cfd1aee035c001402b8b52079c15f82c116922b0ca19825721ee13944dc8eb5023e3a7200bc0cf01a20bb402d833d04c60ae4159801716ea00ac1bc847b08e211f404f8ca304f645a4ace93f31fd20d9418a8bcd045d09ee02d82b30572034413180cf05f20bb419e801700560de423d8471013e328c26982f708ea159c28784912b3a11f45ba85a121d608be9f689b0813f0944925402b800a079c5bb89eb1692296c365822e802f033c068805b067a0acc13d801706f211ec238924b0056027c84590e724ad027e19e82b909a500ae06893f5019e48cc710886d2b3a175200bc0d10506027c17c82ed00b60cf417b82b905660b7c15f82c104ae43dc07784d30a86567456c85d70e361db484595010c72058400b802b03d618b476d8ee107c23b3a015ce5d0056397408f8dfe802f349c00b862c867b0cf402d82b3071a033a1ccc2b7085a278a1c6c59f23ea0e3219ec33f00b6034417682f905ee0ae415980cf070a0b0407783f3067a2dd42d481e726262db44f5818f1d0d0cf606780d105ee0be417682b305720b0407783f3057e095c19e876d07310fce2b585630a6654021ccc5f3237d0cf613f82b305da0afc12b80cf0dc63884ace8ad881030b2c03f944480b7016c2f280d105da0be417b93f505720acc067959d1162117485787dd21c6134c2f98399269a09fc34d8435071a0c7419e83f707e61dac07e91a30c821b3c07680ef0102257c4fe8059235a1b2437688370f9a11644bf891b125e28744bc445d8572527c44780d100b6527ca34959d04fe2b62040cce31a9235cc65d8d2b1a1e33e4b0f8145010110d69a6838d0b45016e06882b90c521a6c3418625019e1b8c17b93f50566116c450848907be31dc26985f32b3a565c22e86c5121e178c01c8361090212144368161086a016c4afc9690ba349bc0f58fba80b7174402d44359ae633e46bd961f0869) (ReplayFast.packedGroup 6 0x125434682b3175229d45d18893038e08145cccb99096a3f444d78dd513652e667e88c011baa3012346c31101f24fd45af8a590006224c346914e94d356340df4455863a0c4407c93f516be1bac7688dcf14d20acc5d486f3106e1f3453a8bb308b233d422a8509086e10e49159449117a2e625d9ced10de620f439a8c01161e32646024ba3a4522fc253ad11d2b72352a534c31127ea2d7c07c8a590006224c5d1868da23a283cadc45f596b223644c28ed900b209bc09482cf03b61a322afc4c11a6d0c462af857506221b9476983110566157c9a682870dd615d437294352b3a38749148dcb2922133c5ae941710b9157e18882b30dd65674607946911564f043c580390abe39cc2fa8ee50dd612a47fc8bef14ea174c1658a688beb0c44ace8c0f28d24f043c582b30abe39cc37588ab00723cc4768955b08da199496a86650c0a17d22afc311181e51a44558ba905661bac9148bf1116617cc3758311181e51a445582b324522ea45f888b309a656749e0878b0072556c2d285a30abe3ca442e82a51c25157e37584cf2622217434f8905176629342af4c0fab3a3b6c6074ba9a3722ea2534c46d14d23f4436885f49e6329a4772c511036642da4c5c4b513153b6e01e8e1d0f1652125f8c28713eb189c233481f835e137ea738ce887cf0a1c2334311a7ea296437584df2b3a51a49e0878b007222acaad93f514b2000c37584df1ce65674a3493c10f16207c455912107e63b6c2b68ed1281a1bbc41f87f3107a1cd441b880f0f9a20e4a3493e908da1bac36486050bea0c44aab8ee51e6227d47a183a10a3a0f9c5f84f438d821b140cd85a493eb27d455b8a332b8e312a1f3d3e91e8627e451583e7145d3d0e165893d20ae2a72798c727227d3b965448a112b9e308276dc6eb27ea296426f85a286230c44751cad1180a363c60044df87e656740018c0f06760cdc4498577223a563c3c58ea30e5e0e9c1ce82c109164c2426f90c322893b66540941f161d3b565688149128936ee36a81e30ec23f446d18a0b096a249a6d1c56f1b4624f40dd8a809b4707542b781cb00fe36ec9458da30692014490883b08ec3103c3768fdd1d1105363b087cd029a33d409788a918593b4e40f922c8acb13042b24ed18bca447402745f5a0fa501c2fa8fd09d6b19a4309908a9d631bb441b87cd081e27e45cd920912e93a969478a6e9d132fec7448bf49d4751a470e911d293e183c37444918cd2212c85f82570922177274ecc5f03962ae2744d28f150139ce30c85a49cc707cc7794e338162029c05980b524623fbc2334aab8bd62aaa714c6d322cd0b9e32982e69c4b16ec3d94e1d8aee1daca344dcf9b9e167a4c8c619216925ce4c883bf12e5385e74e8d4c99cb0e5c6728d1c98b723541988c5a9be30b249ac4dadac4a2cdcb128dac98af2ed461583bf18ad37961e380c284530b1c11491c7283d0ff611883fc9bc30b240244dcfa596189a6e5d3c112ce3f3a65ac97d196a2a1a6e2c4ad17b92f0e9ab8bc29b771b640ea85eb22e24a3a48fc43b16c5174e48f84bb0ba536b61358a48942f09e4353450d8a1a285c27f89f68a1b14342808ba4904b1b244124d9f8396101a6c7d4fd26fe4d826c1c439092e2a3a6bcc5eb151d20ae138882a982b30545f94d7186da000a6b6c6c50c7935a6afd946891b70ca446d4d4b9126189a6a2c1d52949350e0f18a0f285534ce7908ee5237e07a483a8f5a9a2739446f9811f1a2534ae03f8dac9a1f09ac8c74ce38a2244ca29dc53b2ab13336138908c9993085495a4cbb8e0e3f9c8bb912a98b7400446a4c33a4d2192495e478f9d621e3a60fcc3320212f7e26083b88a47159c2914bdb86a2360a17dc2fb178d1aae1df86aa979f2e3c5aa48abab3a22aa5e6d11d177b480c0414bb3a242527c1b38370971f45240aa8e9e96ab54d401c8e9e9687396473181ef19f12c164288de4960300e407e4ad9a9224d4487a4ac78b0e4bba561c0390805293e9368a4e94c7298caa54abf804a0f4c58b4a79a542255a120c195048129de67a8b0494e71ac420346b58d6a4a12535c4211799299691b8e8893073a8c2858982942b2f7c28584fd142926ee4dd850b0a0229ca531c6c528c926fe21d8bce937b1b5420749bb937613f44de4241831a26fa0f3c1e70481291e52386530cae2c9a523ca470c9e290252bc6690afa514a52ac6550cae298a528d2512c65293e5db8659154d28ee3848c3894532c341638a7e8c5b195432b8a3a88f711ec3168a4891574f044b395808e771cec1fc462d88f618b22afc00508c61414a0341318abe22ac1c3813092cf02f410e8d00926b24d44b34a1d97062d241df8b6494070ca494e957493cf04e45ed87ac93c30d546dd49db92ea2614273899c93a71bbc41b89d320f9060e87b916b03060b024e9d3a90c9e2ada4e6d0471d4a1bba4e3d3db1ac245aa4dcc509273926c604b8c60933712540a8498d931a04940908cc8931b33bc0918de0930713f450c497ba2d2402c31e496f82c626d24b2cc23136a041c576495f999a49bc1138caa926b268c1938982845f08bc55a864f1549245e7398e85070e33e23dcc9e10f72279a409c95b102625821a8c58506a1079e0f3864f126922de3278657138d22c626985f31ee90d462db835100f216aa450d0e720124662112cf311d7608946e2486d8182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174e00186eb13e23aa42e989ff13de28145ee8a070e4a4daa45dc6eb096a25b2248ca9d14de139c540414da4ca1242025cab1022e293c3b0846d00062fc4a87814d1216072c025897513f22e5c25a82cb2379012e209846d1daa1b5445d83290096282a45dcecf1b4e467430988ba921724f451b8a6f150212d44de414d88da2b845538bf5144a242c80b86d505961bb441b87cd029a53ec60b4bef86520c945ac4761822e401408b8a4f17de1bac3b08cb513291d865f78955022e293ca068761187e2a9c5db80a997ba317439286ed106e2fd45538c3f0d924df4054953124ca28925f7cbef092a34dc5f780032b3a078c7e88117202e125465284b514162e5c6d18ad0994b045c4a28dbb12e92fbe08b87270006503437688370ff63a245f7876115c226942af8a13182e326628e8107087238a23b0c6ed106e1fec3b08ea5177d2fbe08b940d0dda20dc3fd8e890f9a11b467a955708a61aec0dd8bef1d62305a0ddc993185a06ec5d34b4f8d922d3c3de4c0f80ee01ec2794bf1822e448491f492d8b5212d4250d275094224b25f7c50f2a5d2ece2589020974702bc8bf8ca490db21b45374b9991464852464c6e7022211244644b4f8e122a4a53ac7071839066e3e6819a872f0e5c6728d089437076c1584a0f8b460eac2cf49cd8b460e9c2cf40d3849a010406981672bc922ee03f8a3290db19643288ab68e670cec19988b48d6b0e9c2b0468d83aa2fea2fac0e30475168610a919a8a0b54d401d8e9e89ef141498244558dc622ea20ec6af252d0c461d384c8833749243de41178dd60c448f98117240603e45af8a690b46066c00182b32be6224c1d38d37083a11542fa84e1895a4cda22ac311022e480c8f98b5f03360acc07c85a30006224c20e86eb2be6503453483a71a6e273441b87cd066e0c742fa895508b11076507960083370c4408b86eb14b203ec8f98b5f0b4629a407c92030336183c37288f321ca0d34868419b8b46189c5d491dd1125045e08b934d06221bac27b8a591752066c9578c772452134c96784e08337045c9a6831123e613dc52c8ba90dd62d540cd849508aa3144ac6861901da1b0415882db0b4202bc656929306b210742b189868b431d2c43a86a488ab12549a68ba9293e2d742f985a30dce3ca4459824f854a093a0cdc311022e13dc52c84551ce648a49a68ba90dd61684459819a8b433b4408b934d062213dc37988370f9a11b422a85a30d8239cc5aa8a5917521b249eb824f0b420b3c5878c01172e282c4c2864b0fe1168622c8cf528fa2d9a22ac311007a16848f9811709ee2964a4f878b05820b6c07e80ed0d1a1b1430c831d269a2ea47688455035e539c7468e511cba418c0f58cfc88ab18644c887232116098c140888510d2107c8a893110dda20dc42087cd0f3a115227bc00328ee575c9579432833706bca7384d3033513860d794e70337393472c81eb19f1045e43685a3022e0acc1f9857528d217d40cd8495173212a425684b51fe608144ce852b2569066e188886d28d2168c2ba8117056617d42bc83f30dd650342d2888f0d821b1476886ed106e1f3467a86b51dbe13843ee923725fe0bc40cd44e18dd60c4408b886d28d2168c2ba82b30bea503476886ed106e1f3467a86b51dbe20fc3f9857907e6169444786c10d8a11b4aab819b05da08ec11a9433040a0af405783d709ee14742708733222a28cc5d98c4a8e6726a451595dd188513865d18a2e83370b0415f88d5040a00e411d90e309c2066c60c8c1d222a3082127ccd90581045e43685a30aea51a45a781171fa229e425a89b314ea26ba08bc31110da51a42d18575169e045c37582bb0d8a3b4437988370f9a33d412787290fba1ad695a8c2f186a4b4461b424fa3e614540d98039011e286c8d4907928ce30bc61a86b5186d045e43694690b4615d4236856d0d922d3c08b8fd114f212d44ba8927136626bc164865104e2197465d4117862221b476886eb28d2168c2ba846d169e4bfc2bd82bb21be169444786c10d8a44c408b94e7049e0ac407f950d12ea26ccaac899c849f539c16782a50e66066c28e854f14422c8c830899c822f0c4443694690b4615d45a78ed10dd61bcc41b87cd19ea11b497f857b0576437c2d2888f0d822fbc3c580ef007208ec11c824f051a0af405582b12b023fe408b4bef858a0b0410282cf0e663fe46178c35222a30da399cb15142254243994bb3a0ae26ca5d1c9af2bba311a5a7cb0f18022fec6028a7584e217b2436c3111da20c744368003056657cc19d83370b4208145aa846d1732503437688370f9a11642fa486d8dd60c741888ed1007a296489080fd0f161a3407882c5229215d42cd8205237221b419b922914ea125489c8b5c94eb1bcc41b87cd14ea116439b850b246e260c21c88a9142129d633b873113c521b62ba856d08da2e6437988370f9a203c22c8731244218c4600468d807a1e2ca42876a88ab11b422c8a0b161e206c4c2431186224fd45af84550b4517d67518bfa88ab1bac18893f516be29a422a8a750bea125434686e510a209bc70a860f10d917d622a95f30be921b605d81db10da2d3a2fac6eb0622115418e8ed100060aec37294350de6214421b883f10821cdc3ac879d0be929d69fa8b5f223a183c00182bb0dca214413781db2b711156375831127ea2d7c53480f908aa) (ReplayFast.packedGroup 6 0x47b422290fb214e450c0c083ff011e11e447495e68203085416e40078c0205fc00386b30daa4be456890af17ca387a003c3a127561bbc41b87fb10ae00c418e880f222e05fc19080030c921c1c41f87590f9a27fc1b683df13a61c544f892b5123e08148869295060210442c58605000e57dc469898503921cac25d818f0202049a003c8e717c6264c1e081c9053e1edc21f80068c0b2fb461486f11339162e5108a0b2bee2862209c3bb27050e86377883d101620dc4ff8321000605fc1d08c4715ce30045dc84ad082631b43279157063a27c49958c3488274b0cabc865b0c2620a463143a1864205fc1d0878119910e86190817f258619ac8f1821510ee4462190c9ff0b16104c0bf86ef106e203c9d586490ae23f7c01888490e0e18ac37589d30e2a230c1d082cb06422d8c4448a9d115610dc21f893d0a22081c8d795dc8b171ac435786d5146e2b6c4e7858b0cae141c6cf44138826242c0bf86eb13fe1bbc41b87cd0826181438a88c30e260e84973831d0b1620d43eb8589204a4ad412b8a05059628844248a33124e28647ef90731a1e40a42b68a2b0cb65484508460591861c4c00186eb0e4a338c4f7936b140a0b2c42490731455104e4ff817f0dde20dc3fd8a070e16274c35b870d0826164418e8605204a072c5a749d3a0fa48dc5058b7117d91c2e385871113a5281e37788370f9a1fec4ff80030dd605fc2c4872519c627f44f7936b1d1228140ddc657037528165438cf51525247e568894515aa12d448f49ffa15e05fa4f9c095047527c69fa800327f246824f7cce31155276e04a83392439018e1e6956122321b1403149bd842a446466b8877a2fa227a3c0c215223221dc3c0498b842a52b433a82dc92d72cbc1648a2a92a32c8c1648a2092172b3455948e394160b2458748c394160b2c540458b939e0b2c51b452f8c2655e20bfc11702fe2edc236c17f022e27cc297804b08da34d40278f07117514be23681172b0911b6236852f02fe045c4f9889500962d542c548bba02e4c122c5c285138210745128aa704d2206c4d2452f8cb205fc08b8b55154d11b60258117165605fe0bf804b08da2bfc16489f888db05fc29782c9112a0a14025846d16aa28bc2c58a0a8a5f05fc44a8285009611b45aa852f161e162e194827f0d664eaa297cb0902922542236c3f7029214ba22bc32908ad107636487950f2e10743de417f8b16012c0bf957d13f22bfc5cb8bc512ea1c1c4c5417f8b162254142817f16aa11b445d417f822e2d5452741419d3e54d48a491191f3a09cc006817f0282540466b852d07a2336a424c1cb13951fc603f92128b17162c44a8285009611b432a86c9110e0ca45058b0f034a26143f88a611091162e44a828500962d5423686550152221c2c5832914162c3c64b8a80917706ec537489580962962443c6c925da1ac435791ce90cb0c9c5d9481392d6204a414c5eb2ba11d862c295b8894f47fc253475f8042486a3a3c60d217119862c095ac8923184c52b435786ba0d5a20ac2c9184d103e0539226877b4fd4786434d814e432214fc50b053d0cae280875e8607093420a42f380f20d320b5c25305e504260b5810884ff1424866427381be238a0e6c0cb10ca318a005c00b1c6506ee0e580a8834f15cc2209042829b335c2db81352291012e0258117029a1794802804f1ff619a4a53414d834e05340dd89550566012c08b93f501f62e3c3b080f924e20814108802504e6276c0e68acb17922e5c5e295771b1e2e6c4148bbe839b103c46b8bed180a2b4460084bb0daa0732139cae118ba2fd44ca8c590daa221c6c7937d182e314c2898c12834f06ec0d3804a8377053413f89f100060acc025821f022e0ef44ed827316aa081493884911596230c5d78bc9172e22ec4fc8bc50daa371caee829f1d621bc497385711baa3f1c41b851d060610fc0dd832b177e203c10383bb22c1124676a81490daa235c5f68c05180212ec0e6d3ab039a3f1a207c655081e0ca45f48be525c220dca7e43bd829a0acc08b8ae1176e289462e8c3f17ea10aca7e883f0fe647c40c789a484ff012c0a6947716aa44cc01c94332586146cabc92512c1616e20a6c04b022e09fc558814c84ff17942488ffa829b012c44a814d0e4e000c159811708da2d54938890b172e235c4c28c0518022b44a7e85710daa20dc7ef93ab101e09cc102910d039a0efc254856517c509ce15f82ed04fd073618f81c9039a53f441f8759106e203c8869295077a0f84330928304e61d1a485c90b0d621acc36a8a031595242e37788370f9a4b84aab8329173625d42b286f1174d05365aa814c912b012c39380030566045c57086d5112a31748f288370f9a2d5457086d5144a2fd49be94fb0aca305a44ac11705662b8436a88b310df30b45fa9017112a33d23b0c2bf058a0bb45dd427f8466493c162414da8ee09fc001814d0922184c2e9ca512865124613f90b4834f51d4a3b414d8a2e42840d394c125ca4b7443792c28153104c539907c80970acc02586010ec2012c2f2804f022e2cf439285d68097000c0258761022e293c4aa80a90922276c0e5841312162e5c5f68ad11f96371c25d8c25180a20dc60085d30e4a184c0a6490b896a103c5d78acb1b8e232c41b86bb24ed103e273840f0daa2b6a054c955022e293c61f8ae1154e2edc4ca86d50151)) (q (ReplayFast.packedGroup 6 0x27c38e81b70e3648a40a086790a26057424f84cb0a722184697804c828348a410e959d0282149c26584e28a4f448404f81b711663fdc00182bb19ca0504ace81e3245208742338281286608e427186fb21161b1c31b858689c72de49608b810bd61af20a0c1b72b3a078c91480030576027c38e871b043a1be43818141093e138c3ee85391c35138eace81e3224248a4001851b0a4e0b3c88c82c10b0e138a293c49f10ba09e408086f70a4d0506ace912119ca22cc7fb86c70282161a293caf7000a2de45b789ed0d9637c20dbc1b7013e087400182bb0a4e11a419f452799c606de00182bb036e1c0c04f85270cf2132a2accb7917de2d2a293c4cb2b3a078c001922908ce12e6833916b116656020dbc1b72452027c00182bb0e3a12e424f95bb10ba419c8c5805a8973027c0db851700060aec38e8cae836f000c91485272b3a078c0db849f035e461c8df41b7843a027c63b81b700060aec9148a5d0a4e17a4ace81e316a2118c002871d08ce12e4833856b0a1e257a293c00305762974a6f821d013e1c7437c92632b3a078c46d81af093e149c1a385110a7221847458ee303962482293c527093e06bc2f2922908c6543c0db86f50d3616fc4b08813039615622dfd26f039616fa46dd59d03c648a463b950f036e17a45a885e50006118c00284b90dea419ca108563120a150237acb51000a1bd44b0895b12c6236c4ac44b98316434c81e885d0972252a4afd58122d51bd66748c9712bd027e04f821d19b6481400182bb0dea565a66dc09f043a336a3fbd495017a1fda687c1f11a75336e68792290c46000c15d8cb50df6336a687d2291a1e000c15d93e5093e132c5c783bd0cee10b429c88611f6d352eadd89e29a5f095c94682329a1f000c14386232b76119a67dcec503ee3d02672c71f1fad0d060068340813f027c671c21d0e711bd637a871a99b30afc12982dc813f027c10e8cd899b7498c1bc4cd980060aec37d87010c4648a4ace926303c60de4265862300060f9c7eb8cd89977434c23387f781ca0a322fac05f0bea019a04fc21d0c46000c9148cbb224256741b381e30fee09cc04f4cd996aa188c04f4cbb80060a1c91486232b3a45021ccce4f19f607e4748421d80060aec1cc86170e3a087433c84cb22c5087600182bb07321c7410e8c3100060aec1cc86170e3a458a1ccc399043a000c15d8cd9240632ea66cc03d0df21bfc7f290e48733087400182bb07321c046184cbb850e522c12491409863527c7eb84ca8733000c1cc821d057632ec88e43998cee0874618948b00060aecace81e3073232ee01e8cba99871bfc38d4cbb8df2166c9164cb5870a0dc437c9262843b08745af85a2995f53b4a81941a843b000c15d821d0e06169210ec00305760874652c6ff0b49087610e94692452000c15d96270df2185c931867706e210b49cf849f03c635fc77381eb1e45087600182bb0e3e589c30b9469043a1c6c7eb8905138e4ad42b1820d274e3fac11d421d80060aec001959d1156143ca7690d3043a0b7264bc1250242330ca588227195d16fe2e88d231ac616fc6b24c4999ca3aba613d53915e7063c0c68af2984b00348634a959482414c54a4bf98c26177a5f8c269209d1a267348e871d261a247334be9832252625f2c2110cc12f7620c853c977721cc11d4bb9a37251b415f4bb39aea35641bd83871ef92e3628f9042970f419ca108540838727447bf81c303c12dc6284947096c715cc8214b53866e51a25a7c5771b612cf651d94610aee524258bc65323862c7a2ced5e118621672584c7091859101e9ad9007080e15bc5fc4acd887209fa559d48f1a5d29ce33b8fd91ec129ae9158473090a0ec252bc43b04fd293e5ba86291d6d281e1dd8b16940b23a435049ff8bd631a2213c5f309a6148c19f8426839b313c0e649d38d96142446d491f88524e4a264c33f0992247a400c56f0d9616449f388010d724bf24b6cbcb0652301a48fc523254e109e2138f848b2f3b1c765837b146115663658005105a1ffc61e85970ade2d4a213c5591892109c5c34503953a140c540490b9a4a18fa461c447004922267c990be90ef025419c81b2901703e492f47b7817a02fc340472b8afa383a385c6eb011a0aea049c51901264b22302c1350589162e535863c89c30f2c012443f8b161b141f8408d8c02023400391fb0095023602580070e160232208c4e1285102360038f1f10ee023421f86eb000e261c24a80030afa0d74371872f0d8e111417c81150822122a21fc6eb150e1cac41b87fb251e25f2046c8770e5620dc3fd93f5000e202c32b82f91112023421f87b6811b14642be860507e202346228403063a4b9a21fc00705f2195c39588370ff6503446f81cb1a1e0c74465865b20aa15b421f48898a321624744857d0c0a237c0469126901721dc395883d10164fd40038ab7153a28dc540864f0a064b9c18e82f911122ab42be90550c09222628c88290cb603ec7d29309064121de04180068f6f2adc9478c66848b0f1c122472b8de61bbc36a8be48e17146437ed0e32a2919ae1ac83b08c0b349421f458b879a452a21fc63f0c7a52f46f244118a7a41b4a9643f18a320f3433195070272303437e43c195de227a1d0c6eb171a25b2190c3f111690c0632b8d9e800f001c52c4273842a3e7474f82bf0bb209ca0e4c3cd0a22) (q (ReplayFast.packedGroup 6 0xbfc017832f0b4e16b43d28eed0e7e0aa48dc822521e510d683a8f3e85f70aa46d7411980ca017c0c582bb000641d417e871902fa04647568f3b1b7a17a483183ad0806169479b8f3f009616341f48bb48233019415d8003031641d417e805f047605f439287270e32046483183ad0746100c02587e3044a095c17d843503d2369217dc2271d863afc75e8ebb1d2e1a3c2d682fb005d1f8e54d8f7303ee3afa08cc0650576062c83a82fd00be08ec0be8727023236340f48227150e33fc77f45e99e7a048470044a39d5a07b479f445d83e23b0a21ace971b5e089c7764225a3d6206411e4065856a1f8c032845d0bd2179483193f50dba48a401a9075074608942ef91a9120d08962f2959511ba169c02f818b04ae08cc11e84a3044a2a542c681f71e6d08968f582251e6a3ccc21a8db48fc717a483a90690fc6204c450cec1023204841548dec902707dc79e81211c020ad43b847e38bd241d415a8813023117a622e85e90c2a48a22f4c45d0b4e017c6e48ec320ea3cfc11381e91e021cf42f48f6f074648a239ecf750fc604841548e108bd3017c6e490631ee61cf47b4445d88ba1c0c38082b5109a41d42f4481383da07dc77645e9815a0794354947b0bd233ec409881f9d5a07b47764813a0de07dc74b45e99e023b0c0f48f3e88bb0ad422e44e59d7e3af46d28ebb065a3b0222ec17d109a41d405681e508ba1be4272445d88ba48a440985e9109a05f438283a5101a0872409d075109a02b40f2817d0dfe13963f184e5024237dc0f88e00901b123c24584452025128e39082fc88bb128c22e84c724511176251871f031620349c5884d20d24764057850f08b9203691486f9074a3fb401a922d056a1ecc10e44a38572539a11ecebf1d4e3af46d28ded1d7608f48f581048233128c76040658232131403380650156003408a47e39eea04940908d4d02fa38423dfc9d9031e49ac59047b99cbe07c472a478f850e0f7444282388ef74fd44794773a642406a37bc77b0581101e14280a8845b1624b01840715561b2c2f5822c8cd712543358986871f0e3c60b46a58242048c67e46858a2e15822e8c64f0f1d170632486cb17ce20b418e880d13a9149eaf98002851715c43238fd505161f843f187f50f7e4a1c34292ea8487197412144cb85962c5a25cc6072a15128e09081251bda05f4682449f8b824692219c36f0865046608c811b001a02ac7f743e58d4a127c49443dd817a0f9210ec6ff05720f7410e449f84e209a449c446188c209c41358a3c88c329f41348b0a87bb00d4834916b0bde1e2a139c4a3093a2fb210ed4df0e061bfc37c804d0c3a186c30a82b92b6a149c13980f901f6132c7f28c1b07ba0b7425c85e510ba0874041849f0ec2228437b421d931e2e3c10885d11142087423044b9899645bc25c4273ab6a4484ace8273103d12e6ada839884e70a1c0db919909721f741398ac68a4f0ae438185268def21744c786a508c11bd6271871a8d7b083415f46a584d609a44a94689895e1ec2230cc4908c237acb208cc68ba317444d545e98a2e47622e8c98112e22b344d045bf931a340a1eec0c107b9132e0db8fe5233212e660d83b0893f56c449943e581560a321ccccd310b909d62e88cf8841f083c11c422984523b0c79f81f51a9908a613a8d3103f23ab210ec27112ad07661348228813f53bc2b0404d80060aec026821d03b21c0c00186dd245256d404f427583ee07ec682409f800609d447d809f08cd09d63638a2727c1076610e80030576013436e81d90e0a1c6438f8f2d11f61b1c51395b527c107660ec80032b6a48a4960885c83b308740268003013e23ec15d903f04ea095c83f81d905b909d636e86c7000606dcacf828726664c1c5c78ba2843b537c00182bb009a0874381870107321ce4914912104ea0f9425c91212b3a48a41bc83630182127a25cc003036e3b321f2d1210e7248a45f58378873330c446e427584ea132c1f28ce50bd2132c890959d092a48a436e8003120a1c6c7fb855d0d8e15f437b85bf0732119c0ef825f0d122e221f2c2750e72132c890959d092a48a436e800320fe4f8465d8ce50afa17a437b85bf000641fc4828319256a0e64a0089fb07ca2cfc6f342758dba132c63b85e90e724484ace84952452000c2eb86f70b7e09d423394550d4909d663b800320fe12e49f0821f0e3642ac14086c52116154ca1990eb073209d22dfc005128e25744ad8de112310e662df89ec84eb0e644fd8de71cea3a1c73e82751b4116fe0c68af6893f077c233421d843a013400182bb0dba1c148fa871f0e3240fc914959d2b2e0e1424f81af2452537c4b486bd18d649bc2df81f7195516fe2018039280234a210ec00305760134306903f24521b7489095970b7e127c10e849f000606bc02682bb0c1a1b74acb959d0dfe48a4a6f89690d7a000c38d87dd138e21847458d7b023e38aa35ec49f035e25a493786bd0ba207d483f8caa8d7b355c67c8af30f7118de0c687728b7f000c15d85279986138e28789c70ac64e9489e421d86e217241b1885d036f030484b409fa3e6525a026d3f5009a000c15d809f043a06dc2349229067e138c2658003196a0aea271c09f0cf206de00182bb009a087439c912106ce48a40db80030576013410e8739245232d20dbc70306f1050602f8067050208ea026c0030576) (ReplayFast.packedGroup 6 0x1dfc18e84588eff12d428886eb0c8e193c389902514461dfc8858b25031a33323bfc7dd0d0627c4394467b8da24c342da457b95d62b9432e8ae6846f024411b433b8cba09c43f5416d82da33aa147c5150a2e05fa0f0c67b01da4474ad18e73269a0cec199828f022e0f9cac6857b122631340f081e31032119c06080af017e0aec940872510d2229a0f0c67b1ce60cecac695a3022e0f9c48988bf17964474637934d18d215ec36086c502221dfc060835903c2124ca2f84210a6a209a3bfc67b1ce64d34ac6833b2b46045c1f3891317964474637864b180e03b4199828f0a06518418e90930e4a2cec5af8a35006e0b2461e428f851e1c8c8459525212519ee33d86e323c215d4560825f0efe111488e867b0dc615d456091e104be1dfc3d98e9901da51cc25e82c501063f3a3bfd181249519ee33d911d07ce1dfa33dd11d01da19ec33b88128cf744743d980ed050e4fcc33d925913c5204e409883b1b0a07d4775483b83f607dc68a48139ec235040fc8eb88f670f9c076942b0b3e15d486f83e3822e44740becfd900ad03b602f85a52196038c11d8333223a568c05783d707520e7c076811707ce45fc8f083e31b5a0acc0be87b30b3d0f8e7ec8c6914e6370c7ab8f4f07c620ea076ce732b1a0e7c19d83a90f66204c07688be90270064409411d8da20472439c019003e323a2d6cf1d0b5a3e6a41dc5f1178d209e5cf8c389033424c39282ba8f731a3456843e7898a1b7c1f387b901da530a3dcc7b9102716942cf833b2196029c45f47b987ce13141db478f9a46343c6be43e787ce13143c78485056a42c436f86c701da15ec8e2889319491e3e7f9859e8e431ee473643e789020d741ac90b10e321c84a07938b0b4a204cad1839f06760f9c40c90130a7a44043c780bd03c2119a40cc78b29c50f9e1ce90b10e425554457839d21621c84aaa940f073e0c241a283e704dd121e464927b017a20ea1f3c481090e476c8da90d107cd204e2bd956a8eff045c7ec474f807a03f20a2c1450e9d01de03b81551d5641e487d943287d30fa43bf90988fc750aca2a47c796be56da3dfc9790322246a281c9550a06087c532843f18891eae3fa928e83b304e445e82c5059e08140ec47a7856602323d2c26b03962a2a0fec1fd251d1d761e4826e8a07140c4aa473f842a4562281c5030e7e29943a1c0f901f6497c27290d08e7f299419a89de887f10fc041473d879a4fba206c40d0b211c5e9cf942b0c3650e2374c7bf133117a624c88ce866b0cd403d93ee866b03e48688b5f0b4603ec19a85a1842200922afd48f04691546329919322ee3f6a272c21104360052251c6cd0e2d1176049925e84ab04fc55f41158abe000a068c101223209845a040618e4615840688061056a000c271406181a201842728b8a81a303442b181150d36095493383b7083e32440b582c0823b1b645764115822a1c8c2b086a90c3a143c28b82bb023a4c3c15282c0823b158c08e8175045b05e4160411d8e46158435486130ac6145c08a8cad0c3a434c34082bb13220344272850f09f24e140c588731476469c11d959d224211ecb019437247e0f541d8811d1fe61b9c32182b1040a0b3c62f822d0396214c524422d88f608b208ac723270a158c0d093f5035223a44c886a90c3a0acc30980d1022a0ec420f874a822b306c851923f0dd204544f040d1a0ba158a030d3850ac60db4068806106da0cfc22e84a281a30db439185610a2e4e142b1934d00c2154406885a48aa30db4a4f850586da168c1b88579204d139639185610a2e4e140bf44a386da128c19f8384894b1edc52881aa89470db419f8ac90c4911761c2845d06e1127e5f08ba506462d9222ec49f204e1b7c0108447091a05dc874811484bb097415182ed05b911069c584c7183e4b4a21ac441171910ce0c785070aa10eb61d6843319ee0ddc67c443386f60dfc74243ad9cf233cc1c88e7a8757135429c41a38346030a19ec827154d0cb642f8ff520250bfe0018a5885f7061c43f428b8ca62c7a133c8bf212a22d211ec57720720854a3485a12a861412113c6250eda2e2c2528ba9099e34ca112c2b50099046637290e480cb2fc403241058eba54441c883771a1103563618a1a810b13fc1454065964e09ac520403788220cf2017c003057500b601b83ab00be48a41d683a509ca48a401781e9006e0e941d6836d075600bc08c806500be0894113808501aa0fa401640d59dfa3dc415481211c1902167b38ef902420aa4704402d805a03540428743020a1f245838f66844f0bec6c642259df63db415481211c1504163a187c90e7e1e943d582ff1fc210cc19785a70d06576a01bc3ab005e035408c805f006e3da46e492291ee61e9c1968ec3044a3c04113808507460aa43a18f6f1c221f240828267086500de01781f103ee0eac06a82630232017c9148ebf0d1e369475d80371d2e0fa41d182a91d7a08f421991b90f8e169c9de43aba0c600bc1d581f703e200da1d5d48b0756418c0178ec303d20892196c1e908b9089639e8f00806f228474b402f823200bc112803729160eac7f780e30bd23cfc154881e844b41d4017811900be36f479b85e91e7a0aa477692291e760cb479c83a5094500be914802f20ea3ab2017c02f20ea3cea017c3a3075a0db4831811900be10d483a8dbd1e6e3ce4016858d07d2)))) (q (q (ReplayFast.packedGroup 6 0x45c42689d11676591451a818d136902c630c899121160704058934d21ad02c608b816b18ee01a430c89910e46488c1e484c70982422c15987e30506328c42694df016236244da80b313f6047c65881ed196502ce6d58db303d632f2058ca35157201fc5e540698e4623bc05880690382182c3db87230d4e02c412d806924c205ac09e81872982182c0e087b7030a060405e80b30c3245e423b8c77096e147408b8c69034e308c0e18c09020a0d2c73f8f9b1e223e8471d8e230c6e101406b81d303aa0422034c0b30162182c30c917904b611dc28e8c770382502cb0b811718d2308c8a38553181204141a58f9b1f420cdc1c180691f0104166348b8316922d8c5b240b1816602c4391810503821c8c05f91f52125096e30b80b3016207043918105269a1edc9b341a796662c6458981a715f904f60e0813d01661c8c5c3825b0c16097c3db86a684bf585c353425b816604f45c390b4827b13ac05981c12c2e4d343db4105a81621a2059c7230e36154c0e080b101664d3408285310e46424c30c813d0b463ca4848825a827b04140e080b101661c8c63b813d0a6614c49a6909324c24dd49f68619203e4cfa12dc1c118ee4dd470941058e4607049a685312126186452880670e461a9c0e0934d0a621a0412f813d2126186418881050aa62242082c61910ba14148058397020a27a41bf83771a3d02ce298853303821c8c43a80b329122942059c5310a6621d439180c3046a096c35340b1a3e60704058849900061c8ca4b934d01661a9a24cc1c10c32422c07684bd016502c605a80b10a8111de32d8477022e14fc9b387230d42182c63484a50a3a31dc33c8b8b0a1a19041968c2318d22e2c1a58c070bd2126481b87d9093e19fe3e68cf48c8314c433c87230d42182c2528c771abe0aec47786e727e244841b283708a7f196c275c003094b186484544778e464da21e4c72300c21a820b5c16b0c2e1c8c8b1938b098e089219bc67f1f410cb636b8c2282d70cb40b588b320890cb64c88003065902ce05980b50d010cb639186a7269a26440e081bf094907063918fd703810c4608b8b8a85af00f4a34425d85ae0bf212ad4212695070633c85770b465634a4f413d8c2e4e2a01dc03b0a222b0c12e87dd0a221c8c8f6843f00763cbc1e680990792567401240dd91e60aea044c217276500ee01e803b04ba1f74391843f0a2203741e690bf011246e43d1885f20ca037c23340dd80760cb204cc01f218100ee32087dd027a217c12e8723087e14443d190650d321a7c2f280990692140c18e87250e3a00ec12a834d09de1b0c3628445057e0c440e085e301ba454c19b847b0ef631a219bcfaf14b10376953885c8077190412e87dd0e4610fc288813d0f4602bc42f803b01ba4194606869f0bca140c18e87250e3a13ac29f90a9057e2344222813f043607048da8c1308ee1b9c52c847b18d21dec19b85f30b422d0a3bdd461234e49cc9f38c5e8c8309743ee8723087e144409e87a3015e217c01d80dd181a0264392871d09aa0f7c815864109d614fc22d94910b360d0c1b683a70f6a539c01b8e808c831f74392825d0e4610fc288813d0f4640ac34c809906920d3427984ef057a1d245d4925a827b1f74391825d0e4a00f409e8640813300f404c87dd04ba1c8c320c43f0a2247b49a4959d1731026604c87dd04ba1c8c392864109d71f74391851104ba1c9409e8c0d087e1e8c05790a9027e18d422280ad0d321c74011927906120cc4187862509d61dec9d046418a2204f4606843f0f4602bc854813f23da009421f959c827b0f341e283c9124a19049e140998fba1c8c12e843f0a221c94409906507fe04f43208098902700f412e87dd0e3a1c94391813d013211142888641220604fc6098813004646ac8cb833117721db476b8f0f03d6359a409c25d0fba1c94391813d0132111428891ed0c82440c09f8025065a086c044432d8a221f74391825d0e4a04f404c84450c82440c09f8c1321f610fc3a5832d0f451d3e44c8342865b4dec1964641888a14dc1e683c9124a2cc4373916a813310fc31a803d0132217c1e683c5079224949e142558a221f7439191ed079a0224b188c0d04360d34474413d8fba14449a4872304ba10fc3a740898a220f3453195a71c4e190c3208255027a1b1447484ef01120cb2275c6e30dbe189212ec7dd04ba144439191ed10be025427580970f15168659d8c4d032228d2275d1032a2631f212ec3c504ba01ec2758875030e423a275c4eb079201ec11d8235012a1682275c25d07920f14275807b003e003446893db058a21fc43a952884bb1444607825d060e204a12ec5112692303c27984ef0d8a112c42f809511aa009415e881904ba53aa40cc51109e613bc225885f012a2062409c3c50792204c09e887513e6206646a82bd0469204e28883c926920b1427882110d861b1401280950ed6100a3f5cd2529591ece6f981f51c0d065e0cb949901b20baa3bfc4b519e90b0e10682d505851cf602793aa88b3193c3298aa70ca2193c5db864f17ea11643f586830efe20dc3e68cf50c8e193c62c873d18591166327868308b21ecc3f5877f106e1f3467a8c2c8fd7193c80b47b38c9e2fd222cc64f0f6611645fa47b38c9e269222cc6830e2212d43bf88370f9a114c35984588eff3fec3794459896a411c41b87cd0e22) (ReplayFast.packedGroup 6 0x1a4014460faa7a020a023c60f03c10026371835d001e0ddc00480470c2645fa351c56f0bd60c0234cc3592986230c24746978d2e17ac2f889a08d2f267c2fe89a68d0318741dc466d913e0b02330c1e5018252da320c61b22c518de12b928d046918a666a81251bcd0f9eaba86bb07cd181e87b95d3091517a62228fce85fb49ec17e45db888a3ea4a65848a851315f47d486390bc50976144825c8baf017c11d45c39f2a3ecc2d88f168b5b15344ba455f941a142c5e9454193fa4f5c0278ef5285a193498282cb1442284428f8a188a7f38646ae811f1ced143628a923e82270ad4a5f811283133acc77881ed031114165c4826b174113ae892823a89d317f49b844b785923f0c40d416d82da37721c5c91719ee0e2c7384241848212da25ec4bd09d2394c0fb8e5c89d307b40f48e66897b391c72281f11ca112de48a8929032224ca120c241147e26da005d497001512c63df8948894b15dc2af8b4e802f0db411284c3002d127e36e905889331b2c7e0447789f24372236c2850ddd117e138831a8677191c2f8833a83fb17ac13481cb03f90c9632785fb064a247a058c0b12405115e2698fb4836b15dc6c885c30369110625892e6885303ec45f442789fe275a207d3f509d11016006887287d3504c22043e78a12115a1cbc03b0f010e268079620850713fc14141638e4e058a1bfc4fd21c10dde2c08d6e865b1b44196435189fa4d721a7c6732a310d2e285834e801316040044337896a48ba0cdc6cd033509861308a1682c3111c0b043238be24c6218dc6510d2d0a0e32592ea84cf142450142098afa0d420d3c36d041105f69fa8d5082c702ac2074145895e55d4194917482330ad4a098113a7160132080c531232103763248bc081ab1c74080866d142d004e2b9801281a7192c8e840c78e0e4cf2059c71d0c22175a04cc36d0bee01648918d2680af15dc534402ba1f21b1a014c029000648a4015805701f203ec45e8513018e0aec1518c1317a9015e0148099007208ec015802f00ae48a40149417016611145ea40b380ae00bca0b80c7245200a4069409980ae00acb0580b301324fd400180dd018d02ce015960b005e031c8c1802f0056582c914802911aa0a8c05980d3a86a37f202bc0291f3a015c08b8057005600a43149229005e119c15582a31752076c45e857d159e570c0bf4057a45200a40018dad00ae24ec52d8ab500b2181c69f80d30c51015e0018dad0052015c069c577005600bc88e94690c4e00f43728acf0436198202bd2290c522dd469f8a4f03962ddc02c89a28057031c01786e5005618a402b943501e215d408b85e50052000c9fa80d310a22c149f8826f2a2a396c0ed86611b5a1d843b98205279a044c06a8119059e125444b8ff50e9201f432d817d028a2a4453f8163156905f608b8b19166e2c340b1ccf527a61a4a0a2d41f058e4a443ca4113854a044c1608eab1fe9046606a82bd1fea40bc82f958720f1034e447802a80af15d43b587468057031c014922908ce00ac01782a3057e3a648fa8b75043e0b049d286e52352076c15493f501a6565c02b814301f623ec0aa886716ba133c0828c6b1065015e9d2817f00ad0416267838481a75454580823a805700bc06386e5005215f488e8f9d0d8e2dd406984370dca48a4001846705520a8c16093a52b2e00ac23083e500ca12d439b8d1303960c9c51c8271171100ae75b8d3f1c0e399c7a3811f03ce04141c58387250600aa082c961039624aa069d11d16ea00bc06386e500523e7491480031b5a34fc23382a905461ecc16093a52b2e399c7a3811f1269031e01792290052189c5d48466816727d4014c003050e4fd41ee81b7005e097c06f80290471015e19f852312dd00a60178003050e4fd41088029058203bc02b8629111e189c01e811904ce03f202bc003050e00a416080ef00ae06dc9fa83dd005e097c05682150cfa084406f80e5043e357c05980c7067e0414137802507ae05fc01385231f123da473a8dcd1ab63e3c0698f82820b4fd4001828700520b0407780b3036e00bc1ee825f01be084410a80c7067e02b433e8d5f0022448445e83d9020a05141558bb921ce0c6a0a2c9e3085a1b9491a410580220e241bc9395099d031e063801124be4482063d5c12b2102ce44c919480af17945ba911f232900a600181b727ea0f74017825f015a0a1c10a867d0422037c07280c51abe0a9c15182a5057a0a0c0148b75050a47d48ca91ab18d23f646e88365018e0e4c2d6402980060a1c10f81b71abe590c0be80290bb617742bf88fb06c61ce4ac8817f07ae109c29190f51f06058c0824029ac26357c02b842d016601b401481a7136601646bb8d27197e339c205824b0289069e1918059034d0c8eb098d771a4e32fc205842908bd05f608b91f502f90a0e9fa8629111e166c313803d0d8e265c5d1425fa0f22f4212dc6192bf1074e38e86110cd23a546b586a2819b03341f441c38fda45720e0c3df08d9069e4d7865d1351061630d83e68303523c653413d84ae08d2034c8b3022e01a2058c61724c101a6058861718ee2f2c09e8c770162185c9e7806924c2301c51a832300062cec4da913b235a05ae0c694cc827b02c430b80691715042650e84b3180d04164b989ac816301a463b919480d301a4391816b0c320f242639223132202c4abc828123ea)) (q (ReplayFast.packedGroup 6 0x41c251c2b515a90c966b88b1b064e30d4164860317cd005e58d821f050e30dc00b8c290ca609a44c98195064a27f40d78c85190e135a192c2c704d2005c614944f0f361fcc3ca81950ca62f8c28186cd095e1ef4aac8c9d174e1c047f2401784d2087c15a8ad5002e30bc2f887a5067607546168c351a864f946728a192a1e34ac5d3401793261c7c329941302322d9c2f287030c1a016461681cb064a080c5d387750a2a1fecab88599063a005a24dcb1b0c2202cc08c899327ae30d4614850317c619347f1408d811a0ae461c408d8526023408b8c2c88bf117c0f781fb1e41117e7318f5a8783537c26282ba86ff07544a242f38b3e4acc31341a7832a2fb2084c28d00d2148c084815117e6315c5528c2b1cde1f2c820837f0a3a284c59482c705e504264da93cf051a01a429191a7092a042469b83c108be12cc51481a688bf2d5c5a48af517064e0452d41a78966069c5ca8bff161a4c545f387c127b90f065f984b316f10bce51d815117e62ed46158b7908762dc2146cbc300d251e2129c2150afa1fac1e08af084571e5445641cf8d9a43120a5c2c70d45023e16586a280e7446410a8235171e3a7c1768253051a023c5aa407189fa1542037c5fd06524b84410845e80db0bbc0d7406b90c214e47da8fab009e2872031c04500820802000c00100c620dc0358285093501ae031883705e60004afa890300d6226c36a8fc90dde1804304890d11fa22e424880692c3901ae0008063106e53f444d406391ae073c03688c700e601bc3ef910911d60bcc035806280db01c447e8783029601b4909888c839f00040e7879f0456235a179c2f30002013c4849117102220e424dc6f311ae12d4435432b8c8e517218cc72526d61caa179c07111f908ae039806d0caa45520a5c8a50296000404681cf822e23f20a5c2b31149052637293b11f260092038c117000305244528001039e2232000c001059201bc036807104d20bcc18c822b0e22052c3b2879b21090bce179800086331e1c3cc90848003000443c41cf839e00040a4806f00e601b44758879114a0b2446b843b06560bce0c6886a839f244417988f5039e0ad444d42f390b624420e7c149114a0a4c000887905922444283911103221d9c3b2879b24fa243406a803b1212231c46b87070c96128a0b4c6cb257d01ee09c915901f603e41088c7d070e452c92293fa800324440a493e5056a000409981832b6a05a4452916f1d5601b403888f510d606546cd8d991b0e0af46ce8297113500060c181690002020c035806f00e601b4160913d058a45ac2ec927b2056086c07c80fb04de41a40e7886b05e638d46c9807b01390bce03786fb1bb1073e035806f00e61ab492184471bae338471a8c3b1c7d05a60008083056a279a051c6dd259900060e7849b063247e40518bdd0001028e037806d00e202ac05f81331b2a39ac44582c08003126c0e7831923f21464037806d00e200046ca8e6b042a3154179916b275e494c98b400186323f9424d814301460004036807109c20af490b8db9292a3ff43808d9b1b1605a46db44e1aa7a04d418c83ed841600f492f4319839e126c18c8d9702ae0d1c2704319839e126c286859706320f6c18b92f3275e176416081cf02ae0d1c47a83ed118d165e20d8b408a1b3a7c1ec41cf8936144c09c873f02be494c03581391b2e01bc038806d1b2a08443ae81cf0a26057c9cd85130272534436f84450d8d126e24d815d068d126e04b849b09c32434037807311ea23ac46391130f764b8c46b449b82aa23d44868097093610ac463449b80de01cc0388e3d1c6e08c491d92651c72390c34386ff1c810fb6037807300da243447588e507da446c84442098116024404b873f026604d410a8f9d0fd60e441048ab288834e2c11243c199ae08541e0414985722442054c0a9056a31a2054c4410152121c420879d02922ab44d4941f059e22f461787af02922ab422089a90d621df424d40a98152126e08b8c5281530acc0a489c3050a28ac55681cb0cae02a42858bfa829305240bf814914560acc4b5811718a6110436489a9031a121c41b88410f3a0b94167911924fa47f46318c670c9231dc01d89fd0f79121e1428fd10de5052608b81490e86314a0a4c285022e314c4d48bbf02922fea220c2b3165d0ea62ff844087171b4cab3849b226d0e0e2ff886483771e9c1c181bb058e2c5458795d5164506ee0dd870a87071c2c159870b043e06ec33286eb0e1606ec163894d07061ca414286570396232c2b6949116362c3c5a68fe515fd0e0e38581bb07060a1437988370ff60b1c10f866501064a3c2488b2e87071bac2f9870b050a1bcc0dd82c715ee20dc2818657243e2c3a0ddc2850a0606ea088c111122e0e0c1c5439f9882075456b4111822233c21cdc805252a31ba1c8c0230b0a084c1c84387aa260092004c1db001103262cb8a31070e032203dc07b09c10e4631f95e90c85044648b83910715006615986a502221b9c1d494c3073a006407788a908920e6c1cf801f1e5600840f0850d058251b4ad7908b2062119c664828680331a9408886e70752530c1ce8019001a007c34c84491e560e6c07781e1214640c4a70848687531a9407783a70752130415981af05820a8c361d4e72c891a9601086c32b8118a663586a50c511b0e22486c3286a1d7a361c2b509a6) (q (ReplayFast.packedGroup 6 0x3bc0128be5047201dc1b34067856a0c2492093f50422008407886c7005209bc39c86a5269a166c2ce4021a7ea00f4012401d810e008c010801d062600444798315132e0da4057806721ce1b84082808700420c54008801d062623cc87386e10b461892043c087056a02dc057836506c611c444b90eb09a60ad408840b7810e02dc9fa82b520f206ac267802906c2189403484d2835702dc9fa9079083e021c15a84d30223422c0144087816e0b6c18c80b7054a490414d808710861232043c29b09021b1418c9027056a00a42d180870ac640540d580e50d4d021e36285a3016e0b649148449088a0c64151800327ea0ad4312836120f2021c3b0826f035e539c0884087810e091c041408781fa22ac04390a485370c6400182b520060d8c1b390bd1e3202bc2e28029277206ac0d881111fee4a6c01d817f0b4106ae0018563202a1a140d540b7a4820a6c1b183671e3202fc15883850b9216ec05b42b1856a133c14dd241064a11f423882b105360d94060905a864b0ad4001831924520c941b086250c4e06fc0348cad0222045c2d0432584ca0d9218cd22907090a6e23e924d0b9e548a132c5c50b921214a9141ff878e21ec3534197888e0d5497b41438c260c62052c1d504e23bba046ca9918c901662f8828a807f183c45a4017814a30e415a801715aa023458d80a5187253a401f4017802e2a4c31b8ad5011a2c6c0c18059007f00fc6164059802e2a4c56a8c2f03aa264c0528c3900b22d9c30d818509d6302c83a8107198a37fc0fc8de8802f264c56a808d1636029461c805916ce005c38e849b281e18746178c0b03aa041c0fe8c2d175601a45d38a7118522f8ca8f86590d9a135c0c18c7e81bb076c109925a814b045c61680a50f4e2c6a052c117185a1bac05240998e460a3c38d405980b20264616836d00062c6c052c0a517c5026602c81171871016602c94e90131016602c8099985a0db40018b1b007f00fc5f1405986da000c04c8143186e264c02c8c2f01ba0db458d82b515aa075419d8c351a861c0c9148d228133128c4c98c2f03aa0a4c96280988287264c02c8c2f0bee0db438e86172246128c149962881bb0db44bb8be2807f03745b38327014a00fc206814303962a4c0cb8c290956264c02c81952999065e5b383270b1231dc19f822516ce130c2fa899312ee51fa06ec03f03962a4c0cb80dd063a0ca45d3820b04c9065e0a180a5056a2b540cb940f181610e401f840d0b1a11443ea875b0bd607e461794131852264c0ca92f081bb10340a180a5281e302c0cb871d007e0374617856f0a9a2e9c7f28264832f050c052940f181612744c940dda81e302c21c871d207e1254883936b186902962068143187202945d3865506520e2c1d48f0b01b900fe2068143007e30e40528ba70caa0ca41c583a920e603766058b67185e124461a804f0e7a139c14d403f8286162401f8b67064e180c0ff819714321c743818fe5067e3b3a01fc1430e3a00fc1948ba71fca037201fc143281e302c2068325207e30bc2b785eb132600fc2ca432582860ad4a078c0b0872103416f8495098e114461489930fa21f540ca87ff0f3a42144608a9301aa30d20ffc143064e180c0cb81ff0fa21ffc95b8595186a15bc0598c2e83ff125419394d4832f180c81f82b5185e2b542b781d50b2a200c3bc909d03fd037650c82c9081a050c06e80b3083a30bc6148191032e4e5c549426582862864164840d0d960e0c61c82b504ca2b549eb8c35064a15c43248c2f0f7a17ac40392a326462d9c32d8f78870702940bf42658286072c549819785be0ad406a40dd986a0c945b585eb185d02961ef840d02861a0c473870b050a037450c80a518ee30a2052c001059212b40c886f3210220fc42087f30f3a520c0cb8be905d610240b982650f8602941c1875481bb10740dd8a931852025c3858285095a1bcc89486b3106e203c06e8c352166302c21b88ed24561614218c58304dd107663b8142881b050c2818c7714e1050e00088e7186e193c2068c390bf209c40a187150a06299c28494f523ca46348c788371082102c4c987fb0f3a064c93e9077049a3e443e4879308620c9c9558f0b0ccd050e61b8271081a30e42fc864f09662e9c0a18a190592107425c44b3986e09c42068c390bf2193c27383290536221c78593ab231e0b1c6178c350cb652b45494143828630dc138840d187217e43278993096a1bcc973907b106e20f4420831d064e1e0c39a879d04161784549840b23be0334909440d896630dc32782df0bfa138438786b719ca30a42868a191326065400b927d15261e543fd840c8a1b4f5c16f8143002e332454944e1986e09c4327850d09c22862286c4b30a1a140c38f8fe48a1b30dc2fe850d186a15c425985970b820c045494597896630d42b88c370bfa09c432782c7152603ec07c8ce5081a264c6148803032a1e7417482cf0c1e497a286c4b30a1a28649f285030b2e0b1c8cf8a928b2f4f946148c3704e212643ca944f1325143661b82710c9e13861648f130f2a12e640d899289672e9c9cc8c370c9e12cc5b385fb04e212e44108977243d12ce16f84b3002e2a4a259cc370bfa2e9c19493990c9e0ad456a807325c201bc61a880718524d84a0c4325943240fc24a8be313060c945b3940f098e302c61489932412063c3ea875b024e) (ReplayFast.packedGroup 6 0x2a614286f30952007405d82850de6125423686d10d9e02a40348aaf094e184c1ae934310a20d12062cc3f03762a7205dc28508221bca04ccc7718362aba000c0010f85021e000872c80ab00043a64045905e09ac1388a4a8043102c066400b803a000c010804509520ad400585e5001a00a402a808718ee01a45bc815102fd021e2548969000a13440418463184e06bc043803b149a13da043c5410a723a2a02ac2b5005200740018045095200344b4811716f20154268808700761d0c4308539184e06bc7454087856a007402a84d1008a045c00693f5095205fc03d833f10c214e42ac8f8a80ab011415a80990051011615a8054803b0ad40068b8b001a002c02282b50052182c5bc808724024fd437380210006007470a80bb01f62f9422a80f9120d02ee014800316f219242b8801d028225a42f286f3119620dc41f880f0eb205fcacb8c770076134c61381af256a33e4093820503d623343198e59247a0aba00ec01d12d1021e00680211709011600682b50192002a010c0870176000404386e7056a002c014868327ea003400192010afa55ec425860b217e19a4397922b2922086c01280210072039426985f31b7e03c41ef834f01ae178c242826520f2100c06287190a3207fc0828e851cb2378c7478e8b008a05c412590d481af021c15a8003001600a42be957b0c1642fc91580e509a6524490082a90b92035a078c6e70bb60aa414440e5a02a31dc12a8ea081af122c2ed8c771b7d021e15a8029010e1b942be884b111242fc06b86c703720b0407b84ed089d021e079800d16c20ad4005802912d2000c5d48625010e364405481bf10c613440d78c271cb239ec6f185b108ca3a3c2178e8a81af15f43a040c98622189205dc6e7056a002c3138625037e387203bc1af202a1a9a035c00315ed01560068b8a8083193c3658271096d007652e8b850ae21df457b400b80160ad4914801d01e2015433c81bf09a617cc3b68d33008246e47dc82350d3a1d1202ac00b01e2007491482b5001a000c03580552b3a437a035c00500d231dc5bc876d02fe2bd463489eb16922d5c16489d280ab25a40d78c272c89007615a8029003a19e400e88b323ea1b9491482b5001a448463b95c102fe49741ed8a1d0a46354c7c181f91d91007600691f516f248a415a8969000600740d78c272c8a448415495c109a617cc064401d801647cc3729229056a003407d80f911f6134c2f988f3003a008c0ed80bb06ee4f842338d332b4a1204142815b114e2db200ec00b23ea1b9415a85f309a6565c8f988fb01f203ec006826f1f2e265c0a4888925ae01aa005c2b500ee0074391800b001a4d3402a8b7881933ba43144055801a0152005c077003a1c8c15a800d0006002c0e8831116f2035c57a8a5b03fa31a202ac0d71715002e001800b2452119c83394952c8a044458e84d30be61db4699401d856a003400e86c10dce1b942cf8226803b000c006922900aa119c8339421003a01dc15a896904be0394b2280c9023e4d345bc83c302622bd452d8195031a072c5b689eb03b231dc0844131a69a1c6c14794310209047e064922900aa119c0019421212601da064c00d00aa48a4233800320ce0074a10825f01ca591403b82b512d24474710871b16f202a427c80c9051e06ecad98a528193001457a814b14b5015615a800d17160aa4914800d12d2000c142811716f20324128903d00aa344a064c0c900ed035e0dd8a5c8193505c8fb8ba880ef0ad40068003050e14145c58285022e3adc5bc805583962972020c00d00060ad44b484d30be6010469985a7055246e431481af02b208e2020c001001a25a400184d30be635f469992550082015415482a31eb618a445880e50fee06c4341817b0606115a006d229035604ec15a8077001a0de4120868300d231dc39186250dca22cc33c871b099e56740bf912123a6154c2ae92e9136a159c0128bb30072032411d869b01ae1b142de824f22a1035e00081310dca169c23985e32a0a238429f82a3023e1fa46aa80d70605032609d800d00ee0ad491482410cf231dc0bf80691d3a0322123c1cb18bd09064478378827704ec0d5c077001a48a41b8413b856a134a088c5a1022e0412043c62500d2189a03bc077001a021c3728111056a0aa4838860b0051044604386e52b2d021e03b8087055a565a043c087291601dc08882b505520f8a088c2b50c4d021e0068003010e044430b813a810f00f4a458077001a0ad404382ad218d021e03484d3056d01de0068003056a021c03b86250c4e04ee08b8069037e168400181af2916134c1d640778dca0ad403b9596820b168405bc24103762482043c087001a09249fa82b5099e1b9c269803d121e124c2ab8fd727e1021ea45800d056d0076a4b8466801b003400e4067a96233b2006c067001a1614043821b0719003603383090042003405b897b283a4f2c1a79082816f15dc1a040678612019c05b802101de4f0205bc06706124904007810501e204ec05b836729220ad41a181bf115504ee00f800f27ea160445f8111856a1892082d3f50612007c007874f287103c615a8028816f003c30590c6810f003c184836506860ad403bd34d0051019e184924100ce02bc1b2836317ca008407895bd1849019e1848067017e0b6c99d813b04220082033c067058a0afc18493f5007a))))) (q (q (q (ReplayFast.packedGroup 6 0x41e2111c67908e9075e9d98ca8837b1b2cae640518006014428c809701f206f417a823a837b42bc88c860f08b901468578051000627c419c81bc81430b2405041d1866a1d0c62f400d86da003204ac397167628d400b8a3b0a02025428a914718e201044da40959676168451a80170a0228ec164814d18e208540524051802e26d401b8c07257633d43ea875b025a01441598095256a560412b82c129020bb467441bd800614449848c5a812b06f405f800300220ce404a8e9f2b2106f63c5827682cb140427e8bd8821f0dc41d8800481db504c60c40e980160bfa053c6cb196d021e0d7892100ca3992021c219081d009e1658aa6801312a424a86eb014e0024240884d01c2158c01b40098952029c00480ed092a009c24582a5055240cc24a801d106e1fec14286eb006e405c7e88543213619dc1118f771e4e3e9c0b981d7019647246364027a1b612a4053844527ae1b1421b8009092a120c3a9802706ee4a4c02e8996804f125401392512525009e7e886d1003a20dc36484a901da405c2b7876908b6125441a828505260db489a82231c623e9c7d6867b008603a4a5a830503a206f408787a902ca021cb0a80271fe1088e7e88731096a26bc32e89b2814f002425480ed044e0d541ae922b00be0a142c380a7038a4074111823325bd089e86d8009095203b424a840524560df42b680a7075e0c741878587038a407402f8285044608cc7f7801d106e1fec14282b324a244b47c3859100ca2a7c55185ed1541029e00780110b0d002625484950dd60e942028009022e089c0538620844f436c01a8906814f1bac3098037109a038c5284009895212541d2922b080a1b9c1138389109a029c05680af00ba03844cb82410156122c40686eb022e05fc0048243a01a1882120c4a9092a0a9424185630c1e05fa113c4a9245611143739301015e2132112c511002d07fe02282e283b7000c0ed41fda83e2a9a0edc14915c10336a0980cc83b3022c74f404d801601320e4cb5f01f206d4af992b304224fdc5d48636837f41e415f82c1043204cc06141b5800a000c00682ba83670c9c00240a1831a214c53080a082d3161400f821b16fe550c99c414985262962052c2c51a0208d411c828102aa3aac01d943281230d7c60a4077817e02bc502406ba47e0ee2002c149000a0894001800b09861c7c37a400580062bdc03b814905be01ac0528b79000a40fc05994cf092a48a45c2801708d22d6421d8b4b0ab20cfc5478a8303f207b40488d1a800b140c0528b7900d62dbc03b81490dba2e24327800501f62d64863806f04162d2a002c0a516f22e2413886cb000a297416381cb0a061542052c07729d20522035cb6f00ee05244f6806b29d22de2035c19100d6141c0028589029a02945c4414da4fa1e740b440a58322052438e8611207e12549b28b5929aa33d42ac87dd002d01de5c080a500ee06cc5c2814900062bdc00583bd158a25a45ac801727ca0cec21d8b6f171212bc01e871d1fca2de46bc8b4a80ef27b403b806b859201aa03bc9ed03662e14052814d029200140058ac5036a2de436586490f7a1e5440381bf17121c74414865b00062bdc2fa89691036063438d809104c6414403b8ce8837f06cc5c28649029a0014365882d048602920dac00b158a06cc5c28149007a2e24001833b15ed06ce0058003014a052406a8072814b06cc0df8577029200f45c4806b14ba09b432982c705be05342d38005050e17c40058ac51a8606d411281d51916029436f8183162e464c3638df50b5e10dc14a41bf829206cc01e8b8900d6297413682c705be05342d380050cee10b42f88b17050e32820d9c14d16f201ac002814b14b9053627c814922be140a048c2b52b69022e04580912232053483c41b1895205420a4c3111716002c0a44001847e036400041aba2b6072209ec2d3027905263858b7882831c24024413b8e1214043de4131a046153a08fc1af18f500f615c803c8223227c847403da9d2044401e861726ce447486b41118c2e1c74354403d8e3a041406b81110aee15d49fa82b50f8e169401e878b058217648494111820a167a084c00b0575041630c800b0c2e03c615d80d780061864abc405581b2102402a40cd8c1a1102064c45f0f1d02a64368659015102ee00e88370d921ef43848016803b0a14379801d095102a63298bc8803b03c400e92ad08da0a143798117015202ec06486b30d62035c43b80cc81af0a1437980c923e611b4367849506ba3efc5f28024819b12d480b826712e902a608b8285015230141ae80bb01ae032423686b117ea0334538898310ee025c4d881b3063a4a1c3fd8821050a2fd446c82b3161e02a460286f3092a1bac2028907004a17840ed8dde819b0a1415980a9180a2fd44c288d9161e0d7406486f3092a11b435784050082282c07d890717ca219a064c2850de611b436886eb01920acc23686b1050a1bcc06680f101ae005c53884fd161e2a0470a8985240e1df480b40d7850a1bcc4918e14819b0a1437980cd096a0422066c0f1019a041405480d71809042607880cd020a02a44d980d78ca6035a082c2b3050a1bcc06682c714f103c623686d1090d0396168879100a9035e15980a908da1abc35882850de60074022835d104a196c8f78301202d033614292df0de503262f9897d150e011c0dd93c90189) (ReplayFast.packedGroup 6 0x81410382c508864f8a0aac0c70262007441b87fb050a215c6004131800203669fa81d8818f00440bf40b781d20004008817f23e61e9c03d8011016e005c063801d106e1f341d08cf5172d031e2c48001002205fc14287a7016e005c06c80c704c6031407c801d10821e7441b87cd0ff60f9c58782e9059e04c40aa96450d3e016a0aac14f058104c61558c1b1752184c1ab83b2818f031411d93a702aa031c67440d9803a20dc3e687fb050a004406c83e7161e2fb40ca898481b3007441b87cd074233d4587904b17d9031e15182c0818b41d42eb40b78cf205fa044c923002d004600080890022008c4059120811302243858285003a20dc3fd80cb063a203c00080b7014a081494a910d0cb60eec1fe873a816f1bac3858285003a20dc3fd82b30002192438386c9101e032c18e80b70a061ef42b889d50f9a1ca43ee8017018a57dc4a840c58e160a1400e88370ff60acc4078649000215c4065831d13aa238a05bc2b30a2a31dc1fc841303ad02263858089016e03a4000801d106e1f3441c87432b3a0acc06c8c77018a005c9eb8a2f0a02031a06cc0890e160acc00e88370f9a20e406c803b002e104467a8c0081b3140c37587290fba4f5c51780c798da06f459a40c590ee009409f88a9145e26bc6009209183902de8f9800081130224000902504163322044c0e90112000463b870b0dd60c7405b81ab002e031401b801d106e1f3473788d8818b0cc419c80c50a32025c38d826f293a374a062c01901f902de0448c772c3a00ec00b831d0e16007441b87cd1cde02dc1598b0e816f0224000870b063a007441b87cd002e39bc05b83bb27de31dc5f6883f0fe62f5c42a8a0a816f31dc5f68017003a20dc3ef8fc517ad0226039800080ab14541e58fcc802b276c641400d8426389a004c4ad0cfd001e277801680031e9c0038503000e1c2c00e88410f3a20fc3f982850b1206ec00480150caa193c02a80b7011222dc52381e71106513c25d9057225e06642048173001a0002044c009000e1c2c0dd8015016e022400b8655007629ba044c01d10821e7441f87f30eb20a141498a4b011224f205bc589000e031202ac0070b12031400381bb127a005402a8017000e1c2c00e88410f3a20fc3f98759050a0a4c0dd80091496022625d912f0332513c0ca80d9047e04c478281730a42039202ac0070e160a140048589087e22f452a862d13ca128200ac015000e1c2c00e8837050a06ec00486c923121ef418e8709002e015445e893d153a279452540558e12005c812817e802b001c385801d10821e7441f87f3106e0a141498589037600243648015018e020c05b89c5126e29144408a9705ca0bac25d95dd225e08fc0b990ad00a90056281800780121624364800703620fec00b8089009e296400a801d176220dc41c87fb048652845c8951b14bd022600381b10e164fd4373816503fe214407d808904dd07fe9fa9055048a06fa0b2c00703620fec28b914702ca1c2c00b84fd09fe09220b2c00703620fec00b8709001205942fc864f09323e8c83e88370daa00744a284b515a1059638581b1000e145c8a3858907f6005c3848009003a059441b9563156d06c600385170362451c00493f50e16007441b8021002e1c240ff849927522ada0ffc009000e4fd428b81b1228e1c2c2c48021002e0594074801d10821e7427e84ff049221140498321059e07fa124ca5f04922e4a0b2ca4704862c3a010c1390bce2dfc13740078042005c3848007003a20dc3e680090b121b2412581650f7a16a44968cf4849f09ec05d424b8042005c3848007003a20dc3e680090b121b24125850118ee04ec24c93a903ce1dfc53e424b804231dc00b8007001222dc05d82431376092450a40218042001c00e88370ff60a142c494910ada05fc01d915b1f0e164c4248009000e0a1400e88370b123e1c12587fb0a16093c497951b12fd093e0048007050a007441b85891f0e092c2858b0f000e0074420879d0541092e36487bd0d5e1ae43838b47034a0a7c4d7402182fe31dc0108007003a21043ce8009127a272c1258b0f08c2206a125c01d106e1f3414283372412193c542402198ee001c2a180090cae00840e584068043001c00e88370f9a1fec1428021142a157c46f951b063a40945168bfd241226aa010c70d0012195c003801d106e09247898021096a2472124c01d10821e7441b8783161e3d2416782bf040a482a010c70d001203a41b680070cae007441e8735106e1e0c3fd82851e2601145818b9d2616237c01092128487135427e80ba833f04bc09a82bd140e4422004c0090cc9054626083b080134fd452c80fb01f20224012800921220a9c0a8899702c2160c4cd415194b2002415380f901f64fd400e88370f9a1c54375819f02a216dc53d8242801303e49fa80fb14b20224012801d106e1f3407486eb058222f40ab814f002e00240cf8cf504872c3c1638a80833f067c49840098b121bac373899724020d54428858302a2020c004849523960ed2044d3f501d216240118089057e0c842728e9902a2002491f84a9038a29ac696922a8113022401193f501d2162437582a30ec20544041801500121254254923f17be043c1ac835d048509060bc887b177508ce1178c772c05089e904849d26e501ee289813922b222f41de8307041a01ec296887126a6)) (q (ReplayFast.packedGroup 6 0x455c4009826e005a000c117000203a4006800927ea018c025400194b2003400493f503b2003400480010a2e451c9fa82b301d200c410d826f0b0621148f48020800300349fa800901b200c410d80010bce09ba000c00d01f60004004800d003a20dc3ef80d900aa00c410d82b306d6005416782c1025e014a02ac009001a0364018821b27ea10c2027c0fb004900c615982bf059e005600e88410f3a00040fe8b2a801b05fc0068c7701d20f7c00a828506da000408b8bf5144a26940188c3e801b000408b8015001a03a41ef801d106e0a141b68bf518ba289462989a508b21b443788031066e005c61f8edf1e0d010e0608042804f009c55482711485009e134826b1659005608b800d281a03a41b6800115c228948028149134a005461f8bf5038200c200ac0011dbe21ba008c8bd002d0036006804b009d003608b8001001a076c00480110afa1bac02790af00aa009c16282c104ae0bc44ca936b236220f439a808728a254842f28014810f045c000800d0dd6002402790af00aa009c162899505824c2428882ed05de0d3c17882fd04ae13341c79422804f15f4aa5834f004e030c00081db0dd642bc0978073061602448d888370fbe014c1f883cd02d20d32039c57d2a961b8c36384452b02018e28c93090075015608b8001001a076c3758009009e42bc013834f0afa552c00880ab04ee2dcc088812f1922086c12b8143132a09748d88719106e1f7c02985c72a420ce401c86390801014e00b8503071e136caa789be809f003452c403b8126211419040278afa552c05680bd0432242a008c00d001215f486794ad0cea004410a89bd05b9004600482150afa55ec004804b002100361598117009e003401d802700124fd4010c01d106e1f34000817f0042262400b8a0114ee093a027c03b004e045c004804f1d6a03a2027c6e50afa1b1c21b801d0002140c1af8063217e15f437286c728de1eb40bf403b804e00242be86e50d8e10dc00e88370fbe045c00080e9009e19a485f8eb52bfe0eec281803a809f03a4004800d004e15f437286c7003a20f439a8285022e00040278055002a57fc7fb404f822e0004006801d107a1cd414280090afa013c00a8662809f140c004800d004e15f437286c7086e007441b87df022e000437580170a720e3c26d812f26c60a1c72d80868077014c00b40158cb62a9c1458c5c801b0024027803b004e03a4867857d0dca1b1c02a800d089e03dc8a4400d801a005201dc027022e000401d898900e500ee0048117000200ec5004073801215f4372801d106e1f3408b800114f62fd2027c009004e15f437286c7086e007408b8001009e140c1af8063007715f437286c7089a433c06e803b1f2d018e41f87f3106e1f7c0008017071e13641dd90bf187e2edc94c8c5c80a70e3c26c404f8012009c08b90cf0afa1b943638437003a20fc3f988370fbe000437580e901ba0acc00a850306be005c1c784d9077642fc72d8c3f1656520c51240278012009c074849100e5009e004857d2922005c08b80011612009c0278009050a045c0008c3f17ea2a9c27e80e9215e3ad4595901718ba0b1c22c9304809f005c00e88370f9a045c00095f717e9009e00481170002009c02780e90922014c5fa8bb7154e371462e4053822e02da027c0090afa52440274027801215f4a488027009f433c1c88997007703ec0bf40278566002437281170afa524400080e91d6a280413d80bb18360d7401384c123d227049fa803b07aa21c40df81510ac6017c02e90ff109e0c8201dc35d0afa47a4339874904dd009e2be867503ba4cba004c11700760024000804f004e2892027c04f0002014c0318d35000222ea031c00900022fda029c03b00020cf201dc009009e00045128bf5007612a460b86d30dda20dc3e69209134900ee00480e90076014c00e88370f9a00045fa901719ea005c491959d15b1014e0008bf5001200ec02781db14b22b8439386d5202e1bb441b87cd19ea005c3ee8564807700045128c3f0a0e316402786c917ea12b43798837107e1f3440787f300762edc2e695471e0e26940c794d50866556422983e118ba1aeca62862e8077013c0008c3f17ea03a41b68a2507be2694018c4ad0de620fc3f98759106e1f3428380012bba063c67a94d5241210cc096950d08a610240298171087a0cbc29487e70f41002601d80010062018c62e80c700022ac461f80e5002e2fd40008ae1001253f2072c8950a261bf2063c2b30075018e000804f134a020c159811515c212a460b8a1319322fd201dc0010062013c52c8293003a20f442087770e6a1e7401d806500c631645538b2b03fa31744d2828b058e4214126865f0326059c072403b8076000447f807a8077005c52c801d106e1f340008bf5202e33d2018c679000202dc0188a592266144c00b8ae117ea1b5425690470013002441b4031810602dc01d804b27ea04c400e88370f9a00040188cf517e900ee00091fb0076296400b801d106e00245fa40b7800230fa018c0011329004611a8181047100063858001002202dc00e883700621e9c0bf80c70f9a47344ba84b519ea04c603d8016818f007441b87cd0ff60a141f3403180222e5c063800127ea00c400b952b00f500c60638131003a20dc40787df0ff60a14000821f02aa234c600857101960efc0698031063e) (q (ReplayFast.packedGroup 6 0x21c045820b034200c42b8808b0416076c2fe814500c506868a480b9812e00cc0998139017208542be823319ae190c577963d062e460c06840b9827204bc04b80b70116082c05c8030810b02dc03181bb010902e603180371d0500ce0d080b9027206fc045820b07be06a405d8151006605940dd920e8353006416040b9817200c403c80338116082c01980b70caa06fc2b78087026202ec0a88c4f035220843fd81bb250d06a610a86050d220c6c32d8263046e1f12019c2150a323f9401992170e520bd488c40b98172068604b80b68173022c10583bf034200640df806308760f7c0dd8649058204bc91c80b8834318ac10581bf0ade02ec0a88165189e427a0b1c249049611e20a8c0bb0856021a09ec139048209d2060c0ef29ed025e04b80fb01f24edc92f40339fca1c7400c91190c1e03e41f64021812e03e407d93b7004a318401440138552004c8578ab1221608f410e803104f20abc0b2802104fa058c11d813d006602dc1df8d0b1e29008600991f301820a8c68082a923e6004c88580c1054608f40b281bf006215cc10e8021040a18c440887cf27b6158c24a8cf500c503060d481a1113e1af40614013802606fc15880310ae642bc28e8531049a05440b28222802706fc15880310ae60ab405780c1055242bc39381650cee0adc36286c10af2442c82d821d04ee108c1a48359065a0b342d285e50b66201c4078013016d0b361ce90cb13c50ade2cf85a32ad61ad4199842304ee0872158c2ad015e0aa48578ab10aee0ac42d189cd2202158c17b823a856310642c542ad8c4e0ab2157c67716b61292156c2a9223a059433b82b3018a352a154d0af05510aae0fe800c855302dc1058c4f0e4e0aa410e871a855306fc2b78063054f10ec133425d8e4e068412e4007843a091c0e484c1000e187c00b42a5801a194c05d42a381861c9c16a944d057d0a8607990f70e5e1bda14fc1bf0bd6082a14dc5e5189e52fc370829b15c617f456e429b8be217ac56f423f810e147c04840778e4a08fc03b866c810b10ec042412d86da04b2002c36f00090a561ba8004851f0dec002428d87260012144c38100090a16301800485070dcc002428189aa146a13dc4d50a7909e626a83d884ef13541ed401789e2005a13ac4f3002d099627a801684c30f1400b425f879a005a12ac3d1002d09461e98016849f0f3c00b424d8a5a005a125c535002d092629b8016848f14ac00b413f827e005a09cc139002d091622580168487113400b42418a26005a10ec50f002d07262228016816b0ad410e4077816a01da045d3f5039101d603a808a847f1c946d442358c9e500a119d0cf0fd506e618695c0808702b40214163815e058a0ccc5fd069505e636585d0828f193c9c941438be21e920a0c4fb028e0502078c43320925352058c4ff0d5501ee02a850b00c501e600c911880c3000c0e04019814a08540bc809b059e006403082bd1cd600c438382bb00164abc11a401980f606e48489075042201e40bc80610136050c1058105016203c42d2800b112600640ed81c1130e133413a414382f2085404d80310e0e0b3c365864904660854018857100f641d40bc809b0502084403c81b5057609bc83c82a706a621441d9866b0bca02dc9aa806280f706d410a8031057a01e4102817900c2026c0cc80b11cd601ec1058017028615c404380b701a6204440a87cf0f821f9403181bb0876109c2288545050506660bc809b042a00c438382cf047e090410581990d9608ca120c1052be608ec8f39432847f4abc04d80310e0e08d610591a70c9208ce04380c71be201520bcc7231fae05e485a82330c2608d410a823b0cf2174a11ac179046908ce0bc8233216a19e439188b31fae01a40c0823f2c660b147e785b90c4908fe0bc90b50bca1c8c034820b040a085401893691ef508ce0bc80690e463f5c05f8235040a0854018820b0d521a9c2f2865b0e963dec309818082f305e416d809b057505e633c87231fae2d54391826105024fd406181db04c600c40bc872300d2082c7eb81bb0cf201a4105809b0196200c3ce80c7103601520bcc06904161c8c2f286a10cde06f2030c09b00c205e413c8f9e845f1a9c20f810e80c3018404d92db2aa6018404d925304810186391871b0aaa157403086a68137000c9e3809b042a00c204dc051258614bc3159251226651dc01c815d0135088e82180b6843f01040ed42199036076a000c0010465082e0008c5e840f00041114051800201420e8c00103a10256000809483ff000495d41fd8002091a0eec0010519076e00089b483b300041cd41c1800216820dfc00118d106f600089fe837700044b641b1800213220d5c001167906660008bc28327000423d41818002148a0bfc001045d05ce000896482e300046d641698002578a0b3c0012c0505960008fd882ab000447c415180020b320a4c00128c1050e0008bac826f000461941318002244a096c001097d045e0008b36822b00045ca4111800229b207bc00113ed03a60008a1e81cb00044e440dd800229fa06cc0011569035e0008a48818f000459d40bb800231c205bc001179502460008c22810f000462640638002301a02ac0011469014e0008a08809700046014031800231ba010d0af00022f0c06b9478803b000418e832918be57cc9cf8b5f05e500560008aec801b) (ReplayFast.packedGroup 6 0x1b8c36381c90e1200040bf91a7041601ec0058b75000656d40c981712a4220b432d87350d26009606c8af9022d00060128001092206d2000c0250002563c0da40018002014c10581bf001a01b489982250e12016a036c20b037e031c0e0939680a706fc14f820b0ade01ec042807700a6022c9aa806c8117076c02984af150e0b2c07440858d72018c13380b680ef059c105856f234e20b43ff8077011d00060df806918ee00048a3820b234e0874384807b010a20b43ff808b011f1a8c06e408b8ade17ac03b40858ade17ac029843b04ce01b608882cb01ed014e02982cb01b90096012806918ee07740368085011e06fa036c031041615c40a4807b000606040c98285197100960da808b01324fd401286e30c260d745fc923316221b142c08671205a2cc44b380c300da1e2c0e0805d2c890266a0b95b48127259ca7b4025811606fc04780250062024c326800c8127064c0a4806100c6015400680c71e262312047c14900b6082a045c14900060094105808b00b606fa045c003004a4804309835d13de56749e0878b006a1dba042c6e3013101f6ace93c10baa030203bd5750b26072c088407584720fd4321407382ea53da038cb6b0061016e03d800d011e015202bcd0129ee0b12025c17b04f5010ea10822e8077135c0ed40258c32078200fc48108de043a004c01f007600245a980030049002601780bb0086002405b4043803e00ec2f2911c8013007c01d804310421f342bb806325720022021c07504d60094558831b010d00960178024807700bc01080831562009601282ba805f008402b801e804b009416082cf26c6002403184fd0d9a1c240178074804b007c01d802500160ccc2d1403b826a4fd4214801e804b007c01292cb0015009609a800927ea00ec07d80248077002403184fd0d9a008400f80750062020c55892b90fa64c54063403384da1e743c4807c803f03ec00f402f8176464c063401f805e00cc010807101064fd4004801f019e00ea00fc01f00461614012402f805e0084038808327ea0aec07c8ba90b6e1d841b5803b899a261c0388075041600241d5823f03963b8a019c02100e2020c9fa803b037e00cc1378845036900ee038802f1fca1ca401093f50106212c85f821b079609ba019c07100c6002401093f5010601d4105800f00462dfc190819f0f561f82017c02f00e200841598083008613344c3803b16fe0b040ef82ed00960904019404b875608fca11403b80e200bc4c382b305f2046c2668139075608fc0b98e2a805f01c40108083005e14648fd804b27ea04d402d8003008600ec04982bd17b5016e0388021005e14640258133010601cc001402f80e201d4042807100420acc01782f927ea020c8998725092256ec07d87610116016c3b8815b02ba055c07c826f114601dc2db83550c7a0e9c427848a8117020c9fa8725226603ec3b0805b02ae03e413782ed058a16dc54686390d4d02161058087016e02ec0e585fd085609ac0dd814680e319e405d80751562031c13682c700121c2410586cb03fa01c4031407da71e2022012c025043616ac321841b2c7900ce09c803316fe4fd413740758042003202bc0572861002609c800880974c241604009a7ea090438d80091562012c03a8b7f006601f412182c1058a009412c930280fb090403e803316fe008400b82650ab6097c0af958b013a22d4a24902a80fb1b1414c826480eb008403a86c50d822cc203ac0090096090438d8075027a156c0af82c1058a0bec06f80db00423a64120871b0ab6155c12385250732076a03ac0090096090438d802100ea005ca12855b02be0b1494f902f10fe0b0203ac009009609040108245058a4f041eb821709ca40bc438820b02be46dc2d1404b956219e41208021017e093400b813d0d8a0954130841708360b04162916b27824a7c16782050e92057c0b281310316167c00680bb018e1794173400984821c6c01080830096002412a813d04ca10846b6404ba97a0b12004c2410042020c0198b7f0096562c45a8025058a0024121818704ca18ecaae93b080970904025813d02f642a2025c0210106012c120803316fe01d407d88b5004a40ac1628009048618ec915830a80eb08b4061404b833a068a019c24504a20992010c0330cf2012c010807500610086045820b009604e409780330cf24fd40108085017501d69fa82091d3d012e160803327ea19e4010808b041606ec0198ab100ea062c0458207059e02e433c820b058a452410280310ae2034c4088817102a1fd43e7879d0f82032c1a88115161e012c27f83bf07d61a3c1744075826e00cc558851702be058c8b5807d0066022c10380b9041601d41628031040a15c40698811102a1f3c3e08351022a13fc1f740d381a602da0b1c08b0376082a09bc2db00662ac415d4131826e082c0b281d90ff206ec0e640b980664fd428b82c101f603e41628387041a09141328017049e061c438935310f900ce045820b026200cc04b80b701720064abd860f006215c40b182c1026a03ec15f8907040a219c069823f19ba02420b1c0b9027206a205cc1a1048242dc0d082410172025c05b8033010e04c4045820b05864d8c7cc82530062058c0488223058a19b403181b104220d6c6c185e510b1088e12082c31f32058c1329411002d058e0e48163002d068604b80b70176)))) (q (q (ReplayFast.packedGroup 6 0x1be40b080250052188ca2d802f04de3f9438b402f8ed6168a014c001004a013437c81610dfe000c00595b51c4a1cbc006802901fa00e4018802f07ba08ea017c0010dfe1c6c000802f0006002c89e804d1c4a1bfc00695b50df205840128029050e48a427184de805f00040268e250e5e1bfc00681c90006002cada86f902c20094014959d005e0a1c01893db0916409c38484370c1a48a409780730e3613e487f83bb09ba41041cc848907ee079c41840318bd245aa017c093278100a600093f504de071c3b082170422020c28b81010cfa21c48a69332804b000437c804d007a0584308944b0372072422486ff27ea000c005802500520294108871b04de138c140402980021be4026803d02c21844a2581b90dfe48a438d80030016271c245804306c900960008fe5068e03f44e380390729008600084c50c2a2dea00ec0010dba15d43b592fa8033000415c8044802b0ad40004013835e1b0a006c0010df21b1a004c6f900030064012801300060074006806304d600042f885fd037e082c90380b703b60acc023809102e6475c24e87d10faa1e1c3ad812903f20204019400180c6004c00680250012076c0008091051620843e692090065000600980008013006400180152be6009434181650032004c0048028802b00bc00a8013001a00941058021028606fa010c0130556082c006801d0012015416580710afa0084009800d00120154165800101220aac0318025040a509c3c281db0f9e4822010c65b0c7d0076004807a8027006415980250032004c293820b0bfa018c00c8527041600ec001801d004210ec21c80890121008605b827f179e00c200ec03b016e0064293820b037600943418151010e018c0ed803701e2008402a4013807600640128683037e004c2f8801d041615bc03180b7006e4d5200ec0250d06006400981bf27ea00ec31b8051003a0052028c019000606fc01286830cb6059405b80370aee0544ab589cd0b85007600c800303b6140c01285f100761a0c03180b7010e00dc68883230a76208435d81ff0f9a114407c801c8077014400c402f85660062012c063017600bc01280870032000c01d8eb5006231dc034820b0032026c885821d0376082c1a887d10ffe0aac460403b83b601a410581bf0ade02440de849d0a9a31dc05b402f817600bc019c00900a900be00c81db0566026c0c78001002a089c04840258032026c0004019803202ec031800900aa031c366802f001201ec00c806d0592016401281710076526c83b86b90f2a00cc3e68577243100ee16782c1025e002403d809100a6076a019c00d04160aac2fe855100661adc954402f80c60064004807b0d9a00c402d832b0f2a015406381690431006600c807518ee00340178149018e140c0368063010e1b3401d402f8a06031c03a807700da003403186cd04d200bc85f884b04be08143848fdb269a07f2017c00d018e01d403b81bf00c2082c9cb802f0381018603186cd001a140c03695c504b6018402a85f30f2a066c09d801e80c3571412d8061210901de017819280eb00bc0c9806d016e031c006806300aa01fca87807500d207048428795023e3c4a03ac0b700fe031c134806300da082c0fe81bb0fe24f643c486b7039d01b603680750cb2003203ac075016d01b603a806d016e02ec32a864b041600c4082911c80eb01d403c809b00ee082c324803103a2025200fc31d003d01e603b820b0cae0032012c059004901de03a8077255e042203bc075255e000a03ac0bb00db194405b868302aa193c1058647006201dc036807480ef1a0c15240758aee4b1c6b492cb10ce0132036c577273e084c03a405da21e306202bc22507fd006602c801900ee08748a3401980da04bc02e803100b2006402b820b057e081403c807d016e1924058407d8042016a03cc05918ee01de02b820b0d9601b4097802100ba00c43248149010e015420a80c680db06a402c405d80f2016602c805d042a075a02ec0591f3a016410a8cd880b7015416480c680af4fd402b823d00b30524018802100f6076c05d864700c6015406386cd0141015e00c82bb0582002c0778c5080a71d8c90440018012000200bc1c9048e04e400b401f844a097c1fc40018002007c0df8025056602ec02b816500a5015e000801f004a00a405d4053823a01ec0318055001a005436680590be2075441184cb0ffa1adc2da4029856606fc00680150286082c01482d705da2ba2014c2d70aee076c15995bb00060fcc3c59469223a283ca4088470731009600080bb0002007c0b8828700c61b3401482a5004900a60df85f1193e18840d595b525ea0052012c17100f6064c3de879500aa0864063401f803e15d4ade872f0392015c01282d70436033a012c001003e15d439795bd0392015c74c8ac10051007e000807b0416469c0bf801f006205240298193105a00943ff800d0bfa546a029c01f27ea017402d80530019017603e81c880b71b8c4808b3100fa04fa029c001003e082c001835d0dc60acc0a4800f2782181c260805c803f00040bf91a704161b8c9fa857d0e5e1b1c0e4870900a6015c102821b0b8e016c15982a104ae548400f800d00bb018c05d8055006e066200fc6e30afa1b1c900825d215e3704692923f00ba007a02dc07b032605c4012805b01ca087c06b405b80f6064c0e58fda80a7) (q (ReplayFast.packedGroup 6 0x5400f80a50a06062c5f686cd00aa016454e82691896194c08cd3d100c71c240084059858e2a7202ac0c701b6035c03d405381be2fb2025c653031a22741154047832a321a01dc241007501160a481628047032c247848b0096072200fc11100c1003e00782bf042e21c200dc01f1415003e011801b001e018a021c00300b6015400a83f300863484686805903d2023c00480bf016a34e40a4816102c60032021c047002a016c02a905d109a41d48348035008a002c0578111003a010c029827b0242267404e85471ea500c60ca84af016100be018802e801700c400540138062004a013c031004d000608c8000819b033400040b38166000201ec03d0001028e051800082ff00c41e0417b832e00020bcc03125b505ce340800082e3127c0004113822600020b4cbab0001059e0e9800081ab000401880d482cb00c41f241638062462a0afc1850001034601880d082bb0fa40004065806201920adc03105b9055e01887f682ab00c40db415199ca00020a4c03107b9051e018913c816b02d4000413f8062336209ec03112a104e6018896a826f00c44c5413380621762081c031020504c68c88000825f00c4374411f8062207208ec03129c9046ea748000822f00c4a734115a7160002088c0312055043e018925282134f940004105a8260002080c695000103f6a07800081ef11a400040f5806245aa078cf79000103b6912800081d342c400040e5a07e0002071d03b0001037e263800081bb131400040db8e0a000206cc6ff0001035e38f800081a71bec00040cf8dc20002065c6df0001031e36e800081871c7400040bf8c3a000205dc03115fd02e601889dc816f00c458a40b180622c3a055c03115f5029601881ae814300c44a7409d8062255a04dc0311659026630a8000812b00c455d409380620a1a048c61b0001023e3818000811700c45254089806224a2043c031157902160188b38810300c4595407f80622cd203ec031165d01ee0188b2280f31c04000405580aa016c02c8e9b03e63b8203bc00100623ffc0db841f0d4101c601895b480ab01c402a8031002a01dcada8ef080ef000401880150c2a187437f83dd23164a3466c82c10206002c72b871b02ae539a02ac00100621874381807103d600547598edd07ba462c3b880551bde048c6a34075800242c460f407183de0004018801503f607d47708e9b0e061be430e861501ea3b7401781231bdd01b62f8806980024e2c07640638642183a01fc321007d010e83a8042803b00741604043808601640c48ee103e23a6a015c2c1057e4fd488c82110b0e09bc015400d800200c4001861b0c3a185416082bf27ea0f7414391190422161c13785e90019014e0008ebf002a014c0014061806243c202dc031002a56d202cc0591e3607e40fb8d2120ea062202cc1ed03d607a46bb90751ea9010e00085e50e063b7478b81eb03d2010c83a8f5080a741d44268f3b015a07dc0f48f7300a63bf202ac0011d7e07d40f581f91e763bf47b986152519011600080451c9633dc05680e31cc207dc0f48e871cae014e30a81e480a300c400a829705c224fa023c031002a4fd4ada83f31bf237bc02381e903d602b405580af1c0653246674047909a37bc0f58cce808b213467b4043800235dc3818d7280770d1c000401f8062000400a8ad1161e00ec5f68191003e116c0d7898504e6041cada80f31bba52bc0f68dda807700c4000801515a2007c22d8b0f059201344c29413031a041c3dc803b053a1e343cb907705d23014131861d216900ee0188001009a504c3dc84c7161e0b3c16095b501e637748698cad02ea32447cf80e11bea4044138861d180900ce000871f009a131c320401f803e140c280803917ad007e00f8bf500022f5c0c28002803f00c45878033003e2fb45eb898500721c2402040398002130c38f821d048e158200fc0330062193c58781910592053493e85fd10561c2435b81a50f2a10ac3fd8b97003e4a1a019c00117ae3014a07800280630ae4000402f92ae09c44d94029977e0754565402580024a3c401879d0e3e49f423b8178803b04e43c5400b8002000c26380150e3e138c2b54005a1b22ef2001c04d000200a400e80250dbe4e2c0018bcd2b2e002c00281eb1dae0a5476740058002002c36f8029004a4e2c5e69597245200746b38d5b000a35da005c003005248a400e81ed03e634241418001004a4e2c36f9229179a565c6834003800200949c586df005248a400e8003001656d401780311a3a0a0c5e695971a3500c600e8003001656d4144828d1e1100be6938f0f051e3c6a014c001004a000c00595b5245201349c58012803b00040128003001656d402692290dbe4e2c014801d006600bcb228031034e2c3a017c001009a00bc238924d0dbe439c9fa8003001609bc47d91b5057e17641b240378b0e172c350403380020134017924d004a4e2c9148003001656d49fa8b5f00250076000804d005e493401486df21ce00949c592290006002cada93f508ce591466c81c504de12c4018803d003a06dc1b24031ab2e248414281b311ee356a017c0010052013436f90e7004a4e2c914800b000656d49fa88f1005e3364143821104de1b0a017c0252452002c00195b508cd00a60008025009a4e2c001800b227a053c0d7402580021c0c001800b030600049fa804d0dfe) (ReplayFast.packedGroup 6 0x1984064801d02e501be001806b017e0eda036c0bf01fa017c099901080d7000c02f806b1a920054aef804510b901ae00182cf00be005402d83f31a46334414b806b04e234ec049811d223215ec6bf406b802a2baa009c013000501a66ad808f1aad007600e807680c7007403a405f803a05c202bc01d0e35014600e951e809b00749b24049803a0402021c01d1fc900f600e80e8806b03f460b401d818603640004019831a089a009c03d01220002005c0b50006002404783a520ba2134005880c800300cc02d8001002a00640aa8149008a024c009800301ea0afc0818231110a0314005899d114e18d4212827b019603740b0805700d5004e049859f240641d4360811300250066000801508ce017c4268111003a08ec0b28018803b0004233884d0086417425e8015022202bc056803520d2000c00e80f50016030413d899d179a15242a5942300920e8c031869680933d7c7928e2f00a23a42019c01507e5008606f80a48033207c79f40058162127405b40018032008400280150006016c1f98001022a037c0198c1718a62b842f8804c8003016c00c8001009230fc03480808093480c08b804880d3001400080210032016c03485f1002a0654138806d24060344570833b18b101b602d80a51cce41d4009406980fa310c62981952406012605280c52c89006601080050002193c02485430a06016c034807d17f600640378157014a54545df406980b601242a18005000201a407d809700da00640ab8ff108cd01b60588689017501a600a85430bfa045c0528e5d003201660ea8086809300140108001002a012408a8c4315b601ec19d80a1188d012600a83f300b6000c2fe804901be054403680b700d22b4c138833b00b2022460e406d8bfa01345728ad1159612743d8404d820e38b46ff849d0d1901266218adb1a8a3042010c001000a000c0828503002a016c08d83f3026e0084016864f0bfa01245f68c11188e127421c8707238209fc09e8097175d012600080050006041408d8015026e016c1f98021005a17f402a8019016e021c03f81071bce045c04b80b11b0602ea016c50315c2305c61f808117ea041c24e931f23ad00660ca84e920ea5912002c001010a006416782bf041a00b408f805b20ba001425e402d80320b3c15f805b010a119c0819645000b002c0024019802a0fcc02d802d08ce0524022813f020603d400c85bf001601e42f7812e805b016c00a802d02222132016c001057e00b4106811f20ba1c8200cccef1cda07e47244005832a312a000c0190126000400a8003000a037c08a8058800b0124049800127ea016c00a80051cce04bc07d80f9009a031c04188fb0ec21ab42ef831304dd013602480930002005402d80051cce3bdc233839f2452065401880710129001602a817920ba0882000c049000a31740248001002a024c14285eb00b60fcc072804d012a026c0838021016d013628180931896065455b8c67014e01546434001822a0124002804d00020a6c04f80da8093001400180150126012408a80df020a006402c829b00da027e0838093002a537c6f5800b20ba07e466340599eb6537c70381210246399c82e8d3e80930014024805880e33d6c06e817f271a02da02cc0930116020400c80708093024c0018005003201640248bf480b3140c00a8049187e2a9c57084af032a194c16380a300b2037460b40498a0600542fe8c9f00823adc0e58a9d139606542748047829e051a002c00301260054002815f008e02c405b849d0032021c083804923ae1f543ad8127013e2f3408b409f819a037c03e85f11eb50126058815f09f2140c28480d702d2033406f80ab013e17c4716404781c2001404980150032057c02d80f301ca4e240238bd70092012c5088467179a41740054049a23a29d2023c65300b6057c07980e5020e2b4424e804715ca17c464f8f5b0096037c5e689ce808f127402a81050a062b6c023804881cb37d470381ed1bd503860af8093002a1c541638a8100324e24544849d23ae016c07987d51bea381c3ad81f30251028e0838439093a470464e817f1901001600a800301460384167805b01260014052812f097900169fa8005168a1cca070c0a300b60384049801f097a2f3409740e1812608a4016905d1c92397c0fb8e6c814700545758115009a045406f809300b603cc06d81070146127460240db822a3082051ce2d1c0a07c46fd4037800602fc02d80c302ce028c2ee85810afe00da03bc30900ed02a6088916c81433e74044d119042a34040b1405580aa026400140558002029402a8153002a007c1604063818e15a202ac06300a9019669e8d8080c701e438d405580aa031c06d80d701ca02940ab81590475016664d8c9d27a1015602c80b1018e036c06b811b00aa03940bc8b7d002a019404280c701b6035c00f810f014a022403180a0811309ac038c1cb0bfa3ada032c17916fa007c08780a500c6022202cc0c701b6035c08d80e50a06062c02c8a81058e42143ca8bf5180a19140e585fd2375016606380db0006035c052805501ca05e45be8015003e140c0c58059058e007c08780a5127a018e038817d095e038406440598236039402c80630d9a006408c406383ce12bc55b864f0d1601947ad40598d9a039413482eb0f2a018c3de93a90ca602a49038c5c80ab039406380db01ae))) (q (ReplayFast.packedGroup 6 0x342f5856f002e003c058808501fa03dc05b854d0175005e00189b3130a03f407b85ad131d003e006800f000617ac2b7801101ee005c029805917d9005e00180fd0cf230442a68bae80230424625400f8bd615bc0ca9397001e301455b809726aa2f22007c003002a02fc07e80f7001e2f5c3dc8ad1020e016c0798dfe801f000c07e80bf0a8600ec02883ab028a06b40148f24801b004c0018007002a2b944d48bfb18a600440078c6701fa003407b8c19177e10e408386db2aca1f2c3eb846b0cf2017401d400f802201f44d48271001e005c0118795289e042462140238026314c2fe801117f645ec0218bbe802f004c0078c530bfa004403e8bfb002a0b1c55680d1012e318c5df857126a9003e0098c530bfa004403e8bfb135200540078125093a310c60c851700460b1c55680d1012e005c6318a57177d008e09882470e1213f40a640118026000c5fd807d18a626a400a8ae5027228ac285818d044e306401e80fd0bca319c327804124fa1c2435c91fd0f2a00e43e691bb0142310c22981cb2b610036001849501fa01640068c18801f000c24a805f135212bc5fd400d8006125402f8bfb092e310a003c003001a03b402d80030022125402f80071352001c0388033000e01a40068015005e251414b8d16800f00040048023001a00cc0038543002212540188ce9021e029400f93f5058204d40078161009d008e001800d000e150c00a8011092a017caef811100c2008c0188ce88047000c0118011092a017c00a95df059e01d2011c003002a0444003854300c204cc008849500be577c00680bf01fa0c2c66f854700c90036001801500221254006806d008900360018011092a017c00a928d0582008c00080571ac202d40bd800c8047000c0098033000e0054008849500be02fc07e801f134a26a42f58e171286125c4a0401f8a8609cc2578bd6800f000c008849500c6001c00a8027003e043c052803300460d549fa80fb007d009e0018063002a004424a80fd007a032c013802b02c201bc022800c80df001c4ce8027005601ca013c0030022125402f806301fa001c4ce8015017a05240f280330731001e0318011092a01bc013800700e600ac299856280e7004424a805b0731001e031806f004e001c0398cc700b6039a039c177005700543b84027800603f401c81090292005402280c10581001e001801301fa032c008849500be03fc00382cf004e024c039856302c200aa039c00301fa0054081813e804f00440038027059e0b04077814f00e600e2013c12100b633a2003c0030022048407f80fd002a125402f8007004e01dcaef808319d101de00180fd004e01e468281e900b63462013c003002a004424a805f012601140a4811d251a16fc8358d4f1a324a040ea820f0af5001e0018011024203fc07e8015092a017c02d807700f2009c0a880a1000e33a40a38175029e0302041c015015101e600a8011092a34c4054806680ef0054022813f020616fa037c00300c603f422d80150022125402f812d0fb61d4402d83f300d201bc03ac9a900e300541bf8d19008a00bc68b406f8006004c24480fd007a179422d8011092a017c4d2816f1352042c086856f052203ac0ea86d918ea1afc3bb802f040101a600180150022125402f847f1989018e008801d0022125402c80b500010166001805f017e018c1e4401d97da304424e899c8023000c009806f003a037c06e8011002a00b2008c00300de0074047800101be037400880b1016e01ec00a808700b2045c01d851f23a9016600a8087020e02c4113812b01721d5c3e6956501ee02ea008c059002a000c037801d00a6065406e8bd70036037c5688107038603cc660801f00210166001801300de007406f80dd01a601c46088195002a2b4c02c8b9b0652306c0348cf10bd6015460c405980060074047800101e2196c076826300de037c06e8c11032a1b2c281829300b2306402a80b318e630740218649096e2842038c003003a037c281806f002a023c000807100ea0ca4ab2816b0f9a1fbc03b8adb139e06548ae803a80ef000c009806f003a0374069810701e6306c665407595962ebc0ca8227038600ec4fc40718006007406f850300de0054047800101e2196c03b81cb00f219242c7807100ea05ac02c809080f3000c00e808f000203c432d80ed04c6037c281806f002a1b2c03c80830bd601640218c79096e273a03cc003003a023c00080ed04c6005403780df0a06015403880890e0e12dc07b89ce80ef000c00e808f000203b413180df0a0601bc00a86cb00ee01e40418055016602245b484b70123010c4e740898006007406f80890086045a044c00300de041c00e80dd01e63302041c01518862b940ca81c3044a015a03cc5eb251245ca03bc003003a023c00080f10cb603b413180df00de005438986570c9201c403a85eb00b2080c56d87770f32513a03ac015155a03546314071802a02cc5738c47032a089c07b8a2e80df0054001801d011e0004037865b01e101be0098003003a023c0008945013a037c4ce80dd131e261421c89a500b226a405989af0e0e19242b8806b12ea10d44dc82c90076249a035c98500ae010c1128141124d016600e808f0b4e17ac0ea8d8529ba349a00ec05b0006007402f807d1a46007400a8058803b000c02f806b017e03f407180cf00de) (q (ReplayFast.packedGroup 5 0x20443e7956524122ebc07b8a20800f00240088006801f000c00680050012026400080b300be12540248007001e263c4d7864900d625d4008cd8303f20232007c003000a026402a819500b65912006c003000a005404c8001020a017c24a8049130a2f5c00d8ad117da06540e1803a8013001400a800300260414024802d13490016009800d002a001457089a500122894007801d0006004c01a80810cf200ec61f81950385003e0098009144a269400a8ae10102000462e808f04e20cec62c80d107e6024c02380668013000c009801515c207544d28bf501020634113803518ba09c419d8c5900b602845538093191a012a002c003001a00542b785eb0012006c002800f013a02140438017017202fc07e80b726aa089c05d815d022d003e0018005001200342f58015002226cc4a280bf003a0754028800e8023000c002800d0012006c00a959d03c6004457589cf017e03f4164818d15a601349044011800617ac2b781d5002228cc05f801d001f003c79080df022d004600d818d044e003c6108011095e312c0a8801f00710046000808f00364d5472c8bc902a20292007c003017e007479080211cb90016004800d002a001c341864f0002023c0028271001e024c0088019139e324c51b40198022006c3658015192a272c013850b096e048c1f98c80802300544a28c951279003e0068009000a09c4327868300361b2c00a959d03c6003c4a2892703aa0cec28582c9135e44641678045191a3f9a007c2710c9e006c3658015001e008c3d88151003600444fc80191595008e3418001011e00542818117014a396464481d50082273a007c2710d060004047864f00361b2c00a8007024a12bc24e800f0022029456d81d507e605b2008c15113f22e6c164881b007204ec3ca400f803617ac2b785090652099c400843b059204f401c8a10800b006c2f5856f002a0274ace81e3001e12bc002807b02a200e415380ba801f005404381d50d060004047801b0f6202ec0a88117014a3962004c00d002a001c00780230022002405880870286022c04b87b1017500263418001011e09c40048093193a009c0e582c7029600942814027802a28dc0ea805b1de5002634185eb002a025c0048ad1159645ec4108b8f0af608d2004c013012e1a0c0008009011e075419d8b8f18022f1402d832918363c0a011c015013a251464a833b127a03444d74011824a004400a80b115a24e5c19d8a8101a23002008c015095e042403d8adb272e0cec54e80d1188d003e007801d180a26cc2578010803f0a9c5e4401d8006125407e8059003a007c4c28497131d005e001809d010a03f4002400f8006) (ReplayFast.packedGroup 2 0x60014000801507e6002a001c005000641d407640058006001404c8001016601240828015001202c404e8087016e01fc03d80070176010c08b8227017100260018013002a00240028099000202cc02f849500920414006800f133a304462380370cb619c40ad8205252a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36558 : (runProg 6 (evenMask 217) (s36558,get4 s36558 0) p36558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h93 h94 h104 h106 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s36558 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5015 u106 106),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1975 u118 118),(R (R (R Z5785 u63 63) u106 106) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u20 Z2681 20),Z7239,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z268,Z4237,Z268,Z268⟩,⟨Z1224,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1224,Z1224⟩,⟨Z2226,Z6191,Z2226,Z2226⟩,⟨(R Z2877 u127 127),Z7475,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z496,(R (R Z4706 u63 63) u127 127),Z496,Z496⟩,⟨(R u1 Z1666 1),(R Z5608 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2358 62),(R Z6793 u82 82),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u92 Z3116 92),Z7603,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4865 u76 76) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R (R Z5701 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u121 Z2548 121),Z6881,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z7802,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5041 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2714 u84 84),Z7276,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z298,Z4434,Z298,Z298⟩,⟨(R Z1366 u28 28),Z5299,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2248,Z6529,Z2248,Z2248⟩,⟨(R (R Z2925 u104 104) u118 118),(R Z7499 u82 82),(R (R Z2925 u104 104) u118 118),(R (R Z2925 u104 104) u118 118)⟩⟩,⟨⟨Z553,(R Z4745 u76 76),Z553,Z553⟩,⟨Z1720,Z5635,Z1720,Z1720⟩,⟨Z2403,(R Z6813 u104 104),Z2403,Z2403⟩,⟨(R u126 Z3303 126),Z7628,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z794,(R Z4891 u76 76),Z794,Z794⟩,⟨Z1852,Z5728,Z1852,Z1852⟩,⟨(R (R Z2610 u82 82) u122 122),Z6944,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3632,Z7829,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z5241,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5844,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7390 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4530,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5449,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2273,Z6749,Z2273,Z2273⟩,⟨(R u121 Z2955 121),(R Z7535 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,(R (R Z4803 u76 76) u106 106),Z647,Z647⟩,⟨(R Z1760 u106 106),Z5656,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2453 u127 127),Z6838,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3378,Z7704,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5747,Z1893,Z1893⟩,⟨Z2645,Z6990,Z2645,Z2645⟩,Z3677⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4022 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),Z5260,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z5863,Z2198,Z2198⟩,⟨Z2829,(R Z7439 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),Z4614,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1614,(R (R Z5498 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2325,Z6773,Z2325,Z2325⟩,⟨(R u121 Z3048 121),(R (R Z7559 u82 82) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,(R Z4843 u76 76),Z705,Z705⟩,⟨Z1808,(R (R Z5679 u63 63) u127 127),Z1808,Z1808⟩,⟨(R Z2501 u104 104),(R Z6864 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3452,Z7732,Z3452,Z3452⟩⟩,⟨⟨(R Z966 u84 84),(R Z4992 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,(R Z5766 u106 106),Z1925,Z1925⟩,⟨Z2664,Z7193,Z2664,Z2664⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5019 u106 106),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5794,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2686 20),Z7257,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z286,(R (R Z4249 u63 63) u127 127),Z286,Z286⟩,⟨(R Z1231 u84 84),(R (R Z5284 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2236,Z6335,Z2236,Z2236⟩,⟨Z2888,(R Z7482 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z514,(R (R Z4719 u63 63) u127 127),Z514,Z514⟩,⟨(R u65 Z1689 65),(R Z5613 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2365 62),(R Z6799 u82 82),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7613 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z754,(R Z4870 u76 76),Z754,Z754⟩,⟨Z1832,(R (R Z5706 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2560,Z6904,Z2560,Z2560⟩,⟨Z3534,(R Z7810 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5049,Z1098,Z1098⟩,⟨Z2042,(R (R Z5822 u63 63) u127 127),Z2042,Z2042⟩,⟨(R Z2718 u84 84),(R Z7285 u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4474 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1375 92),Z5304,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2252,Z6615,Z2252,Z2252⟩,⟨(R (R Z2930 u104 104) u118 118),(R Z7508 u82 82),(R (R Z2930 u104 104) u118 118),(R (R Z2930 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4771 u76 76),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1729,Z5641,Z1729,Z1729⟩,⟨(R Z2427 u63 63),Z6817,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R Z3315 u127 127),Z7632,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z804,(R (R (R Z4897 u63 63) u76 76) u127 127),Z804,Z804⟩,⟨Z1859,Z5734,Z1859,Z1859⟩,⟨Z2619,(R Z6955 u82 82),Z2619,Z2619⟩,⟨Z3644,(R Z7834 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z5245,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2777 62),(R Z7402 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4554 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1516 62),Z5462,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2289 u106 106),Z6755,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7540 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4828 u76 76) u106 106),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨Z2463,Z6852,Z2463,Z2463⟩,⟨Z3385,(R Z7713 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z868 20),Z4935,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1902,(R (R Z5751 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2649,Z7007,Z2649,Z2649⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1193 20),Z5264,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2210,(R (R Z5868 u63 63) u127 127),Z2210,Z2210⟩,⟨Z2852,Z7443,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4646 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5506,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2334,(R Z6779 u82 82),Z2334,Z2334⟩,⟨(R Z3069 u127 127),(R Z7564 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1816,Z5688,Z1816,Z1816⟩,⟨(R Z2505 u104 104),Z6868,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3469,Z7774,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z971 20),Z4997,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1937,(R Z5771 u106 106),Z1937,Z1937⟩,⟨Z2668,(R Z7202 u82 82),Z2668,Z2668⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1054 93),(R (R Z5028 u63 63) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1993 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2697,Z7263,Z2697,Z2697⟩⟩,⟨⟨Z290,(R Z4330 u106 106),Z290,Z290⟩,⟨(R u57 Z1251 57),Z5290,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2240,(R Z6431 u104 104),Z2240,Z2240⟩,⟨(R Z2899 u64 64),Z7486,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z535,(R (R Z4731 u63 63) u127 127),Z535,Z535⟩,⟨(R u65 Z1698 65),Z5618,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),(R Z6803 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u62 Z3191 62),Z7617,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z774,(R Z4881 u76 76),Z774,Z774⟩,⟨Z1836,(R Z5713 u106 106),Z1836,Z1836⟩,⟨Z2581,Z6915,Z2581,Z2581⟩,⟨Z3611,Z7821,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5054,Z1105,Z1105⟩,⟨Z2052,Z5832,Z2052,Z2052⟩,⟨Z2741,Z7292,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z324 71),Z4494,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1393 u89 89),Z5308,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2256,(R Z6717 u82 82),Z2256,Z2256⟩,⟨(R u57 Z2939 57),(R Z7516 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4775 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1739,Z5647,Z1739,Z1739⟩,⟨Z2432,Z6830,Z2432,Z2432⟩,⟨Z3328,Z7652,Z3328,Z3328⟩⟩,⟨⟨(R Z809 u76 76),(R Z4901 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1866 u104 104),Z5739,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2632,Z6963,Z2632,Z2632⟩,⟨Z3653,(R Z7844 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u71 Z1161 71),Z5249,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨(R u62 Z2786 62),(R Z7409 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4582 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2293 u76 76),Z6760,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u57 Z3020 57),(R (R Z7547 u82 82) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,(R Z4834 u76 76),Z680,Z680⟩,⟨Z1791,(R Z5666 u106 106),Z1791,Z1791⟩,⟨(R Z2480 u64 64),Z6856,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3422,(R Z7723 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z917,Z4979,Z917,Z917⟩,⟨Z1911,(R Z5757 u106 106),Z1911,Z1911⟩,⟨Z2656,Z7032,Z2656,Z2656⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1200 20),(R Z5268 u106 106),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2217,(R (R Z5872 u63 63) u127 127),Z2217,Z2217⟩,⟨Z2858,(R Z7463 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4669 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u92 Z1639 92),Z5589,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2344 u125 125),Z6785,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7583 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4856 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z5693,Z1820,Z1820⟩,⟨(R u57 Z2512 57),Z6872,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7787 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z977 20),Z5005,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1950,(R Z5776 u106 106),Z1950,Z1950⟩,⟨(R u20 Z2673 20),(R Z7211 u82 82),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1064 93),(R (R Z5035 u63 63) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),(R (R Z5810 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2704,Z7271,Z2704,Z2704⟩⟩,⟨⟨Z294,(R (R Z4366 u63 63) u127 127),Z294,Z294⟩,⟨Z1360,Z5295,Z1360,Z1360⟩,⟨Z2244,(R Z6515 u104 104),Z2244,Z2244⟩,⟨Z2909,(R Z7494 u82 82),Z2909,Z2909⟩⟩,⟨⟨(R Z543 u76 76),(R Z4739 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1704 65),Z5630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),Z6809,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3202 126),(R Z7624 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z780,(R Z4886 u76 76),Z780,Z780⟩,⟨Z1844,Z5717,Z1844,Z1844⟩,⟨Z2586,Z6933,Z2586,Z2586⟩,⟨Z3617,(R Z7825 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3860,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5235,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z5837 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2761,(R Z7348 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4511 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5312 u63 63) u127 127),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2260,(R Z6726 u104 104),Z2260,Z2260⟩,⟨(R u57 Z2943 57),(R Z7521 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4781 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1751,(R (R Z5651 u63 63) u127 127),Z1751,Z1751⟩,⟨(R Z2448 u127 127),(R Z6834 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3353,Z7698,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u104 104),Z5743,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2640,Z6979,Z2640,Z2640⟩,⟨Z3670,Z7851,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3998 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1169 71),Z5254,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u10 10),(R (R Z5859 u63 63) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 Z2792 62),Z7419,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4588 u63 63) u106 106) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1590 93),Z5492,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2316,(R Z6765 u82 82),Z2316,Z2316⟩,⟨(R u57 Z3033 57),(R Z7553 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4838 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1796,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1796,Z1796⟩,⟨Z2487,Z6860,Z2487,Z2487⟩,⟨Z3437,Z7727,Z3437,Z3437⟩⟩,⟨⟨Z956,Z4988,Z956,Z956⟩,⟨Z1921,(R Z5761 u106 106),Z1921,Z1921⟩,⟨Z2660,Z7184,Z2660,Z2660⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1212,(R Z5272 u106 106),Z1212,Z1212⟩,⟨Z2222,Z6023,Z2222,Z2222⟩,⟨(R Z2873 u127 127),(R Z7469 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4688,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u92 Z1650 92),Z5601,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2348,Z6789,Z2348,Z2348⟩,⟨(R u92 Z3106 92),Z7597,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4861 u76 76) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1824,(R (R Z5697 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u121 Z2541 121),(R Z6877 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3515,(R Z7798 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z5011 u63 63) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5781 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2677,(R Z7222 u104 104),Z2677,Z2677⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5016 u106 106),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5786 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u20 Z2682 20),(R Z7243 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z269,Z4241,Z269,Z269⟩,⟨Z1228,Z5278,Z1228,Z1228⟩,⟨Z2228,Z6203,Z2228,Z2228⟩,⟨Z2878,Z7477,Z2878,Z2878⟩⟩,⟨⟨Z499,(R (R Z4707 u63 63) u127 127),Z499,Z499⟩,⟨(R u1 Z1668 1),(R Z5610 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2360 62),(R Z6795 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u92 Z3117 92),Z7608,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4866 u76 76) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,Z5703,Z1829,Z1829⟩,⟨(R u121 Z2550 121),Z6882,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,Z7806,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5043,Z1079,Z1079⟩,⟨(R Z2024 u104 104),(R (R Z5816 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2715 u84 84),Z7277,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4466 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u92 Z1372 92),Z5300,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2249,Z6603,Z2249,Z2249⟩,⟨(R Z2926 u118 118),(R Z7500 u82 82),(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z555,(R Z4748 u76 76),Z555,Z555⟩,⟨Z1723,(R (R Z5637 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2405,Z6814,Z2405,Z2405⟩,⟨(R u126 Z3304 126),Z7629,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z798,(R Z4892 u76 76),Z798,Z798⟩,⟨Z1853,Z5729,Z1853,Z1853⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z6946 u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3633,Z7830,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7391 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4549 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5452,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2274,(R Z6750 u82 82),Z2274,Z2274⟩,⟨(R u121 Z2956 121),(R Z7537 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,(R Z4804 u76 76),Z652,Z652⟩,⟨(R Z1762 u106 106),Z5657,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2454,Z6848,Z2454,Z2454⟩,⟨Z3380,(R Z7707 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),Z4932,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5748,Z1897,Z1897⟩,⟨Z2646,Z6991,Z2646,Z2646⟩,Z3689⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4030 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨Z2204,(R (R Z5865 u63 63) u127 127),Z2204,Z2204⟩,⟨Z2848,Z7440,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4618 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5500,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2328,Z6775,Z2328,Z2328⟩,⟨(R u121 Z3058 121),(R Z7561 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4844 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1813,Z5680,Z1813,Z1813⟩,⟨(R Z2502 u104 104),Z6865,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3454,Z7769,Z3454,Z3454⟩⟩,⟨⟨(R Z967 u84 84),Z4993,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1928,Z1928⟩,⟨Z2665,Z7198,Z2665,Z2665⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5020 u63 63) u106 106) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1987 7),(R (R Z5795 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2693,Z7258,Z2693,Z2693⟩⟩,⟨⟨Z287,(R (R Z4250 u63 63) u127 127),Z287,Z287⟩,⟨Z1232,Z5285,Z1232,Z1232⟩,⟨Z2237,Z6405,Z2237,Z2237⟩,⟨Z2890,Z7483,Z2890,Z2890⟩⟩,⟨⟨Z515,(R (R Z4726 u63 63) u127 127),Z515,Z515⟩,⟨(R u65 Z1692 65),(R Z5614 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),(R Z6800 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3181 62),Z7614,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z758,(R Z4873 u76 76),Z758,Z758⟩,⟨Z1833,(R (R Z5707 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2570,Z6905,Z2570,Z2570⟩,⟨Z3572,Z7812,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R (R Z5050 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2044,Z5826,Z2044,Z2044⟩,⟨Z2719,Z7287,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),Z4478,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1376 92),Z5305,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2253,Z6619,Z2253,Z2253⟩,⟨(R u57 Z2935 57),(R Z7510 u82 82),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4772 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1732,(R (R Z5642 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2428,Z6825,Z2428,Z2428⟩,⟨Z3317,Z7634,Z3317,Z3317⟩⟩,⟨⟨(R Z805 u76 76),(R Z4898 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1860,Z5735,Z1860,Z1860⟩,⟨Z2620,(R Z6957 u82 82),Z2620,Z2620⟩,⟨Z3645,Z7837,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z5851 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2780 62),(R (R Z7406 u82 82) u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4562 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1520 62),(R (R Z5463 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6756,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7541 u82 82) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z676,(R Z4829 u76 76),Z676,Z676⟩,⟨Z1773,(R (R Z5662 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2472,Z6853,Z2472,Z2472⟩,⟨Z3386,Z7714,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4936 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1903,(R (R Z5752 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2651,(R Z7011 u104 104),Z2651,Z2651⟩,Z3707⟩⟩,⟨⟨⟨Z194,(R (R (R Z4047 u63 63) u76 76) u127 127),Z194,Z194⟩,⟨(R u20 Z1195 20),Z5265,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2212,Z5869,Z2212,Z2212⟩,⟨Z2854,Z7457,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4647 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5507 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2336,Z6780,Z2336,Z2336⟩,⟨Z3071,(R Z7566 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4849 u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1817,Z5689,Z1817,Z1817⟩,⟨(R Z2506 u104 104),(R Z6869 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3471,(R Z7777 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z973 20),Z5000,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1945,(R Z5772 u106 106),Z1945,Z1945⟩,⟨(R u20 Z2670 20),(R Z7204 u82 82),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1056,Z5029,Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z5804,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2698,Z7265,Z2698,Z2698⟩⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨Z1341,(R (R Z5291 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2241,Z6463,Z2241,Z2241⟩,⟨(R Z2900 u64 64),Z7488,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z538,(R (R Z4732 u63 63) u127 127),Z538,Z538⟩,⟨(R u65 Z1700 65),Z5623,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2384 126),(R Z6804 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 Z3192 62),Z7621,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z775,(R (R (R Z4882 u63 63) u76 76) u127 127),Z775,Z775⟩,⟨Z1837,(R Z5714 u106 106),Z1837,Z1837⟩,⟨Z2582,Z6917,Z2582,Z2582⟩,⟨Z3613,Z7822,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5055 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2053,Z5833,Z2053,Z2053⟩,⟨Z2744,Z7298,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z325 71),Z4506,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5309 u63 63) u127 127),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2257,Z6718,Z2257,Z2257⟩,⟨(R u57 Z2940 57),(R (R Z7517 u82 82) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4777 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1741,Z5648,Z1741,Z1741⟩,⟨Z2434,Z6831,Z2434,Z2434⟩,⟨Z3333,Z7653,Z3333,Z3333⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1867 u104 104),Z5740,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2634,Z6969,Z2634,Z2634⟩,⟨Z3658,(R Z7845 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3879,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1163 71),Z5251,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u10 10),(R (R Z5856 u63 63) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 Z2787 62),Z7412,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1580 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6761,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u57 Z3021 57),(R Z7548 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z682,(R Z4835 u76 76),Z682,Z682⟩,⟨Z1792,(R Z5667 u106 106),Z1792,Z1792⟩,⟨Z2481,Z6857,Z2481,Z2481⟩,⟨Z3425,(R Z7724 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u20 Z924 20),(R Z4981 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1914,(R Z5758 u106 106),Z1914,Z1914⟩,⟨Z2657,Z7173,Z2657,Z2657⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4098,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1201 20),(R Z5269 u106 106),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2219,Z5971,Z2219,Z2219⟩,⟨Z2863,Z7464,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4670 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1640,Z5591,Z1640,Z1640⟩,⟨(R Z2345 u125 125),Z6786,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7584,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4857 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,Z5694,Z1821,Z1821⟩,⟨(R u57 Z2518 57),(R Z6874 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3508,(R Z7789 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u20 Z980 20),Z5006,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1955,(R Z5777 u106 106),Z1955,Z1955⟩,⟨Z2674,(R Z7213 u82 82),Z2674,Z2674⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1067 93),Z5036,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),Z5812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2706,(R Z7273 u104 104),Z2706,Z2706⟩⟩,⟨⟨Z295,(R (R Z4367 u63 63) u127 127),Z295,Z295⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨Z2245,Z6517,Z2245,Z2245⟩,⟨Z2911,(R (R Z7496 u82 82) u104 104),Z2911,Z2911⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4741 u76 76) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1706,(R (R Z5631 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2396 u106 106),Z6810,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z7625 u104 104),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z783,(R Z4887 u76 76),Z783,Z783⟩,⟨Z1846,(R (R Z5724 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2589,Z6934,Z2589,Z2589⟩,⟨Z3618,(R Z7826 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5236,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5840,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2764,Z7382,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4512 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z5440,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2261,Z6727,Z2261,Z2261⟩,⟨(R u57 Z2945 57),(R Z7531 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4782 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1754,(R (R Z5652 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2450 u127 127),Z6835,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3372,(R Z7700 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),(R Z4927 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨Z2642,Z6980,Z2642,Z2642⟩,⟨Z3671,Z7852,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z163,(R Z4002 u76 76),Z163,Z163⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨Z2825,Z7420,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1591 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2318,Z6766,Z2318,Z2318⟩,⟨(R u57 Z3034 57),(R Z7555 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4839 u76 76) u106 106),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1797,Z5673,Z1797,Z1797⟩,⟨Z2490,Z6861,Z2490,Z2490⟩,⟨Z3439,Z7728,Z3439,Z3439⟩⟩,⟨⟨Z958,Z4989,Z958,Z958⟩,⟨Z1922,(R Z5762 u106 106),Z1922,Z1922⟩,⟨Z2661,(R Z7188 u82 82),Z2661,Z2661⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4206,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,(R Z5273 u106 106),Z1217,Z1217⟩,⟨Z2223,Z6043,Z2223,Z2223⟩,⟨Z2874,Z7470,Z2874,Z2874⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4690 u63 63) u127 127),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u92 Z1651 92),Z5603,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u62 Z2351 62),Z6790,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u92 Z3107 92),Z7598,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4862 u76 76) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,Z5698,Z1825,Z1825⟩,⟨(R u121 Z2542 121),Z6878,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7799,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z989 20),(R Z5012 u106 106),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1972 u104 104),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2678,Z7223,Z2678,Z2678⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5017 u106 106),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2684 20),Z7244,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z270,Z4242,Z270,Z270⟩,⟨(R Z1229 u84 84),Z5282,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2230,Z6305,Z2230,Z2230⟩,⟨Z2884,(R Z7479 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z500,Z4716,Z500,Z500⟩,⟨(R u1 Z1672 1),(R Z5611 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2362 62),(R Z6797 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3118 u122 122),Z7610,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,(R (R Z5704 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u121 Z2551 121),Z6883,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,(R Z7808 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5046 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2035,Z5820,Z2035,Z2035⟩,⟨(R Z2716 u84 84),(R Z7283 u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4467 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 Z1373 92),Z5301,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2250,Z6607,Z2250,Z2250⟩,⟨(R (R Z2927 u104 104) u118 118),(R Z7501 u82 82),(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨Z564,(R Z4749 u76 76),Z564,Z564⟩,⟨Z1724,Z5639,Z1724,Z1724⟩,⟨Z2408,Z6815,Z2408,Z2408⟩,⟨(R u126 Z3305 126),Z7630,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z799,(R (R (R Z4893 u63 63) u76 76) u127 127),Z799,Z799⟩,⟨Z1854,Z5730,Z1854,Z1854⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z6950 u82 82),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,⟨Z3635,Z7831,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5243,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5847,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2771 u125 125),(R Z7398 u82 82),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R (R Z4550 u63 63) u127 127),Z334,Z334⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5453 u63 63) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2276,Z6751,Z2276,Z2276⟩,⟨(R u121 Z2961 121),(R Z7538 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,(R (R (R Z4812 u63 63) u76 76) u127 127),Z654,Z654⟩,⟨(R Z1763 u106 106),Z5658,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2459,Z6849,Z2459,Z2459⟩,⟨Z3382,Z7708,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),Z4933,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R (R Z5749 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2647,Z7001,Z2647,Z2647⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4038 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1187 20),Z5262,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2207,Z5866,Z2207,Z2207⟩,⟨(R Z2850 u63 63),Z7441,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4619 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5502 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2330,Z6776,Z2330,Z2330⟩,⟨(R u121 Z3059 121),(R Z7562 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4846 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨Z2503,Z6866,Z2503,Z2503⟩,⟨Z3456,(R Z7771 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z968 u84 84),Z4995,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,(R Z5768 u106 106),Z1931,Z1931⟩,⟨Z2666,Z7199,Z2666,Z2666⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1051 93),Z5026,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),Z5796,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2694,(R Z7260 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z288,(R (R Z4251 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1233 u84 84),Z5288,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2238,Z6407,Z2238,Z2238⟩,⟨Z2891,Z7484,Z2891,Z2891⟩⟩,⟨⟨Z518,(R (R Z4727 u63 63) u127 127),Z518,Z518⟩,⟨(R u65 Z1694 65),(R Z5615 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),(R (R Z6801 u82 82) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z3182 62),Z7615,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z770,(R Z4874 u76 76),Z770,Z770⟩,⟨Z1834,(R Z5710 u106 106),Z1834,Z1834⟩,⟨Z2576,Z6908,Z2576,Z2576⟩,⟨Z3575,Z7813,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5051,Z1101,Z1101⟩,⟨Z2047,(R (R Z5827 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2735,Z7288,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4486,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1377 92),(R (R Z5306 u63 63) u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2254,(R Z6675 u104 104),Z2254,Z2254⟩,⟨(R u57 Z2936 57),(R Z7513 u82 82),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4773 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1734,Z5644,Z1734,Z1734⟩,⟨Z2429,Z6826,Z2429,Z2429⟩,⟨Z3319,Z7639,Z3319,Z3319⟩⟩,⟨⟨(R Z806 u76 76),(R Z4899 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1864,Z5736,Z1864,Z1864⟩,⟨Z2623,Z6960,Z2623,Z2623⟩,⟨Z3647,Z7842,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5247,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z2781 62),(R Z7407 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4566 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1521 u26 26) u29 29),(R Z5467 u106 106),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6757,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7542 u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4831 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1787,(R Z5663 u106 106),Z1787,Z1787⟩,⟨(R Z2475 u64 64),Z6854,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3388,Z7719,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z880 20),Z4964,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1905,(R Z5754 u106 106),Z1905,Z1905⟩,⟨Z2652,Z7014,Z2652,Z2652⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4074,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,Z5266,Z1197,Z1197⟩,⟨Z2213,(R (R Z5870 u63 63) u127 127),Z2213,Z2213⟩,⟨Z2855,Z7459,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4648 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u92 Z1637 92),(R (R Z5508 u63 63) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2339,Z6782,Z2339,Z2339⟩,⟨(R Z3092 u64 64),Z7579,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4852 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨Z2507,Z6870,Z2507,Z2507⟩,⟨Z3500,Z7778,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5001 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1948,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1948,Z1948⟩,⟨Z2671,(R Z7206 u82 82),Z2671,Z2671⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1058 93),Z5033,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1997 7),Z5805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2700,(R Z7267 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z292,Z4342,Z292,Z292⟩,⟨Z1353,Z5292,Z1353,Z1353⟩,⟨Z2242,Z6507,Z2242,Z2242⟩,⟨(R Z2902 u64 64),(R Z7490 u82 82),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4734 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),(R Z6805 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 Z3193 62),Z7622,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z777,(R Z4883 u76 76),Z777,Z777⟩,⟨Z1838,(R Z5715 u106 106),Z1838,Z1838⟩,⟨Z2584,Z6920,Z2584,Z2584⟩,⟨Z3615,(R Z7823 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3858,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5056 u63 63) u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2054,(R (R Z5834 u63 63) u127 127),Z2054,Z2054⟩,⟨Z2757,Z7301,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4509 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5310,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2258,Z6723,Z2258,Z2258⟩,⟨(R u57 Z2941 57),(R Z7518 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4778 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1744,(R (R Z5649 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2438,Z6832,Z2438,Z2438⟩,⟨Z3335,(R Z7655 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z811,(R (R (R Z4903 u63 63) u76 76) u127 127),Z811,Z811⟩,⟨Z1868,Z5741,Z1868,Z1868⟩,⟨Z2635,Z6973,Z2635,Z2635⟩,⟨Z3663,Z7849,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3881,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1165 71),Z5252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u10 10),Z5857,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 Z2789 62),Z7414,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1581 93),(R (R Z5487 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2295,Z6762,Z2295,Z2295⟩,⟨(R u57 Z3022 57),(R Z7549 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4836 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1793,(R Z5668 u106 106),Z1793,Z1793⟩,⟨Z2484,(R Z6858 u104 104),Z2484,Z2484⟩,⟨Z3427,(R Z7725 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z926 20),Z4985,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1919,(R Z5759 u106 106),Z1919,Z1919⟩,⟨Z2658,Z7179,Z2658,Z2658⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1202,(R Z5270 u106 106),Z1202,Z1202⟩,⟨Z2220,Z5979,Z2220,Z2220⟩,⟨Z2864,Z7466,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4671 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1641,Z5596,Z1641,Z1641⟩,⟨(R Z2346 u125 125),Z6787,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u92 Z3104 92),Z7585,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z5695,Z1822,Z1822⟩,⟨(R u121 Z2535 121),(R Z6875 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3509,Z7792,Z3509,Z3509⟩⟩,⟨⟨(R u20 Z982 20),Z5009,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1957,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1957,Z1957⟩,⟨(R u20 Z2675 20),Z7216,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5039,Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R (R Z5813 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2709,Z7274,Z2709,Z2709⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨(R Z1362 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2246,Z6519,Z2246,Z2246⟩,⟨Z2913,(R Z7497 u82 82),Z2913,Z2913⟩⟩,⟨⟨Z545,(R Z4742 u76 76),Z545,Z545⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,⟨(R u126 Z3301 126),(R Z7626 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z787,(R (R (R Z4888 u63 63) u76 76) u127 127),Z787,Z787⟩,⟨Z1847,Z5725,Z1847,Z1847⟩,⟨(R (R Z2607 u118 118) u122 122),Z6937,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3619,Z7827,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3862,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1132 7),(R Z5237 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z5841,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7383 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4514 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2262,Z6729,Z2262,Z2262⟩,⟨(R u57 Z2947 57),(R Z7532 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1757,(R Z5653 u106 106),Z1757,Z1757⟩,⟨(R Z2451 u127 127),Z6836,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3373,Z7701,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z825 1),Z4929,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1874,Z5745,Z1874,Z1874⟩,⟨Z2643,Z6983,Z2643,Z2643⟩,Z3672⟩⟩,⟨⟨⟨Z180,(R (R Z4010 u76 76) u106 106),Z180,Z180⟩,⟨(R u71 Z1172 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R (R Z5861 u63 63) u127 127),Z2194,Z2194⟩,⟨Z2826,Z7421,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4594,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1604 u127 127),Z5494,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2320,Z6768,Z2320,Z2320⟩,⟨(R u121 Z3046 121),(R (R Z7557 u82 82) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4840 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1799,Z5676,Z1799,Z1799⟩,⟨Z2493,Z6862,Z2493,Z2493⟩,⟨Z3445,Z7729,Z3445,Z3445⟩⟩,⟨⟨Z961,(R (R Z4990 u63 63) u127 127),Z961,Z961⟩,⟨Z1923,(R Z5764 u106 106),Z1923,Z1923⟩,⟨Z2662,Z7189,Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨Z247,(R Z4214 u106 106),Z247,Z247⟩,⟨Z1222,(R Z5274 u106 106),Z1222,Z1222⟩,⟨Z2224,Z6071,Z2224,Z2224⟩,⟨(R Z2875 u127 127),Z7472,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R (R u74 Z488 74) u76 76) u106 106),(R (R Z4691 u63 63) u127 127),(R (R (R u74 Z488 74) u76 76) u106 106),(R (R (R u74 Z488 74) u76 76) u106 106)⟩,⟨(R Z1656 u94 94),Z5606,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2354 62),Z6791,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3114,(R Z7600 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4863 u76 76) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,Z5699,Z1826,Z1826⟩,⟨(R u121 Z2544 121),Z6879,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,Z7800,Z3521,Z3521⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5013 u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5783 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u20 Z2679 20),Z7224,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u29 29),(R Z5018 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1984 7),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u20 Z2685 20),Z7246,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z285,Z4246,Z285,Z285⟩,⟨(R Z1230 u84 84),Z5283,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2232,Z6307,Z2232,Z2232⟩,⟨Z2885,(R Z7481 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z503,(R (R Z4718 u63 63) u127 127),Z503,Z503⟩,⟨(R u1 Z1674 1),(R Z5612 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2364 62),(R Z6798 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7612,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4869 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5705,Z1831,Z1831⟩,⟨Z2556,Z6902,Z2556,Z2556⟩,⟨Z3531,(R Z7809 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1088,Z5048,Z1088,Z1088⟩,⟨Z2041,Z5821,Z2041,Z2041⟩,⟨(R Z2717 u84 84),(R Z7284 u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4470,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1374 92),(R (R Z5302 u63 63) u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2251,(R Z6611 u104 104),Z2251,Z2251⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z7503 u82 82),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1726,Z5640,Z1726,Z1726⟩,⟨(R Z2426 u63 63),Z6816,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R u126 Z3306 126),Z7631,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z800,(R Z4895 u76 76),Z800,Z800⟩,⟨Z1858,(R (R Z5731 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2613,(R Z6951 u82 82),Z2613,Z2613⟩,⟨Z3642,Z7832,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5244,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R (R Z5849 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2774 62),(R Z7400 u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4551 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1515 62),Z5460,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2285,Z6753,Z2285,Z2285⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7539 u82 82),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z655,(R Z4826 u76 76),Z655,Z655⟩,⟨(R Z1764 u106 106),Z5659,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2461,(R Z6851 u104 104),Z2461,Z2461⟩,⟨Z3384,Z7710,Z3384,Z3384⟩⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4934,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1900,Z5750,Z1900,Z1900⟩,⟨Z2648,Z7005,Z2648,Z2648⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4042 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1189 20),Z5263,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2209,(R (R Z5867 u63 63) u127 127),Z2209,Z2209⟩,⟨(R Z2851 u63 63),Z7442,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4645 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1630 u64 64),(R (R Z5505 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2332,Z6777,Z2332,Z2332⟩,⟨(R u121 Z3060 121),(R Z7563 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4847 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1815,(R (R Z5686 u63 63) u127 127),Z1815,Z1815⟩,⟨(R Z2504 u104 104),Z6867,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,Z7772,Z3458,Z3458⟩⟩,⟨⟨Z969,Z4996,Z969,Z969⟩,⟨Z1936,(R Z5769 u106 106),Z1936,Z1936⟩,⟨Z2667,Z7200,Z2667,Z2667⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,Z5027,Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z5800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2695,Z7261,Z2695,Z2695⟩⟩,⟨⟨Z289,Z4318,Z289,Z289⟩,⟨(R Z1234 u84 84),Z5289,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2239,Z6419,Z2239,Z2239⟩,⟨Z2897,Z7485,Z2897,Z2897⟩⟩,⟨⟨Z519,(R (R Z4730 u63 63) u127 127),Z519,Z519⟩,⟨(R u65 Z1695 65),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),(R Z6802 u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z3183 62),Z7616,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z771,(R (R (R Z4875 u63 63) u76 76) u127 127),Z771,Z771⟩,⟨Z1835,(R Z5711 u106 106),Z1835,Z1835⟩,⟨Z2579,Z6913,Z2579,Z2579⟩,⟨Z3603,Z7817,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R (R Z5053 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2048,(R (R Z5831 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2740,Z7290,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z322 71),Z4490,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z5307,Z1384,Z1384⟩,⟨Z2255,Z6714,Z2255,Z2255⟩,⟨(R u57 Z2938 57),(R Z7515 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z599,(R (R Z4774 u76 76) u106 106),Z599,Z599⟩,⟨Z1735,(R (R Z5646 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2431,Z6827,Z2431,Z2431⟩,⟨Z3321,Z7641,Z3321,Z3321⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4900 u63 63) u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1865 u104 104),(R (R Z5737 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2625,Z6962,Z2625,Z2625⟩,⟨Z3651,(R Z7843 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5248 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u106 106),Z5854,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u62 Z2783 62),(R Z7408 u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4570 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z5471 u106 106),Z1553,Z1553⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6759 u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3018,(R Z7544 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z679 74),(R Z4832 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1788,(R Z5665 u106 106),Z1788,Z1788⟩,⟨(R Z2477 u64 64),Z6855,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3390,Z7722,Z3390,Z3390⟩⟩,⟨⟨Z883,(R (R Z4965 u63 63) u127 127),Z883,Z883⟩,⟨Z1908,(R Z5755 u106 106),Z1908,Z1908⟩,⟨Z2655,(R Z7029 u104 104),Z2655,Z2655⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4078,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1199 20),(R (R Z5267 u63 63) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2216,(R (R Z5871 u63 63) u127 127),Z2216,Z2216⟩,⟨Z2857,Z7461,Z2857,Z2857⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4654,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u92 Z1638 92),(R Z5588 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2342 u125 125),Z6784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7581,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4853 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R (R Z5692 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u57 Z2509 57),Z6871,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7780,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z976 20),(R Z5002 u106 106),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1949,(R Z5775 u106 106),Z1949,Z1949⟩,⟨Z2672,(R (R Z7210 u82 82) u104 104),Z2672,Z2672⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1060 93),Z5034,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),(R (R Z5806 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2703,Z7270,Z2703,Z2703⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2243,Z6511,Z2243,Z2243⟩,⟨(R Z2904 u64 64),(R Z7492 u82 82),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4738 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1703 65),Z5625,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),Z6807,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7623 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z778,(R Z4884 u76 76),Z778,Z778⟩,⟨Z1842,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1842,Z1842⟩,⟨Z2585,Z6926,Z2585,Z2585⟩,⟨Z3616,(R Z7824 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5221 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2083,(R (R Z5836 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2758,(R Z7338 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4510 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 Z1427 92),(R (R Z5311 u63 63) u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2259,Z6725,Z2259,Z2259⟩,⟨(R u57 Z2942 57),(R Z7520 u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z632,(R Z4780 u76 76),Z632,Z632⟩,⟨Z1750,Z5650,Z1750,Z1750⟩,⟨Z2440,Z6833,Z2440,Z2440⟩,⟨Z3337,Z7697,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1869 u104 104),(R (R Z5742 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2637,Z6978,Z2637,Z2637⟩,⟨Z3665,Z7850,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3990 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1167 71),Z5253,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u10 10),Z5858,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 Z2790 62),(R Z7418 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1582 93),Z5491,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,⟨(R u57 Z3032 57),(R Z7550 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z685 74),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1794,(R Z5670 u106 106),Z1794,Z1794⟩,⟨Z2486,Z6859,Z2486,Z2486⟩,⟨Z3433,(R Z7726 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z943,Z4986,Z943,Z943⟩,⟨Z1920,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1920,Z1920⟩,⟨Z2659,Z7182,Z2659,Z2659⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4114,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z5271 u106 106),Z1210,Z1210⟩,⟨Z2221,Z6021,Z2221,Z2221⟩,⟨(R Z2872 u127 127),Z7467,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1649 92),(R (R Z5597 u63 63) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2347 u125 125),(R Z6788 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3105,Z7586,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4859 u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,Z5696,Z1823,Z1823⟩,⟨(R u121 Z2538 121),(R Z6876 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,Z7796,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z983 20),Z5010,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1968,(R Z5780 u106 106),Z1968,Z1968⟩,⟨(R u20 Z2676 20),Z7218,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2713,Z7275,Z2713,Z2713⟩⟩,⟨⟨Z297,(R Z4430 u106 106),Z297,Z297⟩,⟨(R Z1364 u28 28),Z5298,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,Z6527,Z2247,Z2247⟩,⟨Z2922,(R Z7498 u82 82),Z2922,Z2922⟩⟩,⟨⟨Z551,(R Z4744 u76 76),Z551,Z551⟩,⟨Z1718,Z5634,Z1718,Z1718⟩,⟨Z2402,Z6812,Z2402,Z2402⟩,⟨(R u126 Z3302 126),Z7627,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z788,(R Z4889 u76 76),Z788,Z788⟩,⟨Z1848,Z5726,Z1848,Z1848⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z6942,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨Z3620,Z7828,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u7 Z1137 7),Z5240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R (R Z5842 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7385,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4522,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5443,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2267,Z6748,Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R (R Z7534 u82 82) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4800 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1759 u106 106),Z5654,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2452 u127 127),Z6837,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3375,Z7703,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),Z4930,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R (R Z5746 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2644,Z6988,Z2644,Z2644⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4014 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5258 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R (R Z5862 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2828,Z7435,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),Z4602,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨Z2323,Z6772,Z2323,Z2323⟩,⟨(R u121 Z3047 121),(R (R Z7558 u82 82) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4842 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1805,Z5678,Z1805,Z1805⟩,⟨Z2499,Z6863,Z2499,Z2499⟩,⟨Z3451,Z7730,Z3451,Z3451⟩⟩,⟨⟨(R Z964 u84 84),Z4991,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z5765 u106 106),Z1924,Z1924⟩,⟨Z2663,Z7191,Z2663,Z2663⟩,Z3735⟩⟩,⟨⟨⟨Z267,Z4218,Z267,Z267⟩,⟨Z1223,(R Z5275 u106 106),Z1223,Z1223⟩,⟨Z2225,Z6183,Z2225,Z2225⟩,⟨(R Z2876 u127 127),Z7473,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z493,(R (R Z4692 u63 63) u127 127),Z493,Z493⟩,⟨(R u1 Z1663 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2356 62),Z6792,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u92 Z3115 92),Z7601,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4864 u76 76) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5700,Z1827,Z1827⟩,⟨(R u121 Z2547 121),Z6880,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7801,Z3524,Z3524⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5014 u106 106),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5784 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2680,Z7225,Z2680,Z2680⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36558 ok36558)
